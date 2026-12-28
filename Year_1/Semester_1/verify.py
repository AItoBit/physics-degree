"""Run with lake env python verify.py. Add --built after lake build to check compiled modules together."""
from pathlib import Path
import argparse, re, subprocess, sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def names(src):
    return re.findall(r"^(?:lemma|theorem)\s+([^\s:(]+)", src, re.M)

def inspect_source(file):
    src = file.read_text(encoding="utf-8")
    ns = file.parent.name + "." + file.stem
    code = re.sub(r"/-!.*?-/", "", src, flags=re.S)
    ids = names(code)
    if not ids or len(ids) != len(set(ids)) or f"namespace {ns}" not in src:
        raise ValueError(f"{ns}: empty or duplicate result list, or invalid namespace")
    bad = re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b", code)
    if bad:
        raise ValueError(f"{ns}: disallowed term {bad.group()}")
    items = re.findall(r"/-!\s*\*\*(?:Lemma|Theorem|Exercise|Example|Workshop)\.\*\*", src)
    if len(items) != len(ids):
        raise ValueError(f"{ns}: {len(items)} written items for {len(ids)} results")
    return ns, ids, src

def verify(files, built=False):
    if not built and len(files) != 1:
        raise ValueError("Check a single source at a time unless importing compiled modules.")
    if built:
        # Lake hashes normalized Lean text. Line-ending changes can make unchanged
        # sources newer than the corresponding compiled files.
        targets = [f"+{file.parent.name}.{file.stem}" for file in files]
        subprocess.run(["lake", "build", *targets], cwd=ROOT, check=True)
    declarations = {}
    text = ""
    for file in files:
        ns, ids, src = inspect_source(file)
        declarations[ns] = ids
        if built:
            obj = ROOT / ".lake/build/lib/lean" / file.parent.name / (file.stem + ".olean")
            if not obj.is_file():
                raise ValueError(f"{ns}: run lake build before using --built")
            text += f"import {ns}\n"
        else:
            text = src
    checks = "".join(f"\n#print axioms {ns}.{i}\n" for ns, ids in declarations.items() for i in ids)
    with TemporaryDirectory() as td:
        tmp = Path(td) / "Audit.lean"
        tmp.write_text(text + checks, encoding="utf-8")
        proc = subprocess.run(["lean", "-j1", str(tmp)], capture_output=True, encoding="utf-8", cwd=ROOT)
    out = proc.stdout + proc.stderr
    if proc.returncode:
        print(out, flush=True)
        raise ValueError("Lean rejected the audit.")
    for ns, ids in declarations.items():
        used = set()
        for i in ids:
            pattern = re.escape(f"'{ns}.{i}'") + r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
            m = re.search(pattern, out)
            if not m:
                raise ValueError(f"No axiom report for {ns}.{i}\n{out[-500:]}")
            found = {s.strip() for s in (m[1] or "").split(",") if s.strip()}
            if found - STANDARD:
                raise ValueError(f"{ns}.{i}: unexpected axioms {found - STANDARD}")
            used |= found
        print(f"{ns} | {len(ids)} results | {', '.join(sorted(used)) or 'no axioms'}", flush=True)
    return sum(map(len, declarations.values()))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("books", nargs="*")
    parser.add_argument("--built", action="store_true", help="Import the compiled books after lake build.")
    args = parser.parse_args()
    chosen = set(args.books)
    files = sorted(ROOT.glob("0*/*/*.lean"))
    if chosen:
        files = [p for p in files if p.stem in chosen]
        if {p.stem for p in files} != chosen:
            sys.exit("Unknown book name")
    if not files:
        sys.exit("No books found")
    total = verify(files, True) if args.built else sum(verify([f]) for f in files)
    print(f"Checked {total} named results in {len(files)} books.")
