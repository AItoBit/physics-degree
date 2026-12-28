"""Run with lake env python verify.py. Pass book names to check a subset."""
from pathlib import Path
import argparse, re, subprocess, sys
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}

def names(src):
    return re.findall(r"^(?:lemma|theorem)\s+([^\s:(]+)", src, re.M)

def verify(file):
    src = file.read_text(encoding="utf-8")
    ns = file.parent.name + "." + file.stem
    ids = names(re.sub(r"/-!.*?-/", "", src, flags=re.S))
    if not ids or len(ids) != len(set(ids)) or f"namespace {ns}" not in src:
        raise ValueError(f"{ns}: empty or duplicate result list, or invalid namespace")
    code = re.sub(r"/-!.*?-/", "", src, flags=re.S)
    bad = re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern)\b", code)
    if bad:
        raise ValueError(f"{ns}: disallowed term {bad.group()}")
    items = re.findall(r"/-!\s*\*\*(?:Lemma|Theorem|Exercise|Example|Workshop)\.\*\*", src)
    if len(items) != len(ids):
        raise ValueError(f"{ns}: {len(items)} written items for {len(ids)} results")
    checks = "".join(f"\n#print axioms {ns}.{i}\n" for i in ids)
    with TemporaryDirectory() as td:
        tmp = Path(td)/"Audit.lean"
        tmp.write_text(src + checks,encoding="utf-8")
        proc = subprocess.run(["lean","-j2",str(tmp)],capture_output=True,encoding="utf-8",cwd=ROOT)
    out = proc.stdout + proc.stderr
    if proc.returncode:
        print(out,flush=True)
        raise ValueError(f"{ns}: Lean rejected the book")
    used = set()
    for i in ids:
        pattern = re.escape(f"'{ns}.{i}'") + r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        m = re.search(pattern,out)
        if not m:
            raise ValueError(f"No axiom report for {ns}.{i}\n{out[-500:]}")
        found = {s.strip() for s in (m[1] or "").split(",") if s.strip()}
        if found - STANDARD:
            raise ValueError(f"{ns}.{i}: unexpected axioms {found - STANDARD}")
        used |= found
    print(f"{ns} | {len(ids)} results | {', '.join(sorted(used)) or 'no axioms'}",flush=True)
    return len(ids)

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("books", nargs="*")
    chosen = set(parser.parse_args().books)
    files = sorted(ROOT.glob("0*/*/*.lean"))
    if chosen:
        files = [p for p in files if p.stem in chosen]
        if {p.stem for p in files} != chosen:
            sys.exit("Unknown book name")
    if not files:
        sys.exit("No books found")
    total = sum(verify(f) for f in files)
    print(f"Checked {total} named results in {len(files)} books.")
