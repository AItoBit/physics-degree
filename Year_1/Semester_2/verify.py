"""Inspect the public declarations exported by every book after lake build."""
import json
import re
import subprocess
import sys
from pathlib import Path
import tomllib

ROOT = Path(__file__).resolve().parent
FOUNDATIONS = {"propext", "Classical.choice", "Quot.sound"}


def books():
    config = tomllib.loads((ROOT / "lakefile.toml").read_text("utf8"))
    for lib in config["lean_lib"]:
        if "srcDir" in lib:
            name = lib["name"]
            yield name, ROOT / lib["srcDir"] / (name + ".lean")


def declarations(path):
    text = path.read_text(encoding="utf-8-sig")
    code = re.sub(r"/-.*?-/", "", text, flags=re.S)
    if re.search(r"\b(sorry|admit|axiom|unsafe|native_decide|implemented_by)\b", code):
        raise ValueError(f"Review unchecked token in {path}")
    names = re.findall(r"^(?:theorem|lemma|def|abbrev)\s+([\w']+)", code, re.M)
    if not names or len(names) != len(set(names)):
        raise ValueError(f"Empty or duplicate declaration index for {path}")
    return [path.stem + "." + n for n in names]


def main():
    files = dict(books())
    if len(files) != 11:
        raise ValueError("Expected eleven independently importable books")
    targets = [n for f in files.values() for n in declarations(f)]
    if sys.argv[1:] == ["--html"]:
        html_dir = ROOT / ".lake" / "build" / "literate-html"
        missing = []
        for book, path in files.items():
            page = (html_dir / book / "index.html").read_text(encoding="utf8")
            # An expected name in the search index alone is insufficient.
            anchors = set(re.findall(r'\bid="([^"]+)"', page))
            for target in declarations(path):
                if target.replace(".", "___") not in anchors:
                    missing.append(target)
        if missing:
            sys.exit("Missing Verso targets " + ", ".join(missing))
        print(f"Found all {len(targets)} Lean declarations in the rendered volumes.")
        return
    source = "".join(f"import {name}\n" for name in files)
    source += "".join(f"#check @{n}\n#print axioms {n}\n" for n in targets)
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=source,
                          capture_output=True, text=True, encoding="utf8", cwd=ROOT)
    logs = proc.stdout + "\n" + proc.stderr
    dest = ROOT / ".lake" / "build"
    dest.mkdir(parents=True, exist_ok=True)
    (dest / "verification.log").write_text(logs, encoding="utf8")
    if proc.returncode:
        sys.exit(logs)
    evidence = {}
    for name in targets:
        match = re.search("^'" + re.escape(name) +
            r"' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])", logs, re.M)
        if match is None:
            sys.exit("Missing axiom report for " + name)
        deps = {x.strip() for x in (match[1] or "").split(",") if x.strip()}
        if not deps <= FOUNDATIONS:
            sys.exit(f"Unexpected axiom in {name} {sorted(deps - FOUNDATIONS)}")
        evidence[name] = sorted(deps)
    (dest / "axioms.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf8")
    for name, f in files.items():
        print(f"{name}   {len(declarations(f))} checked declarations")
    print(f"{len(targets)} declarations across {len(files)} volumes passed.")


if __name__ == "__main__":
    main()
