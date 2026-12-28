"""Check the generated Verso edition and bundle it for local reading."""
from pathlib import Path
from zipfile import ZipFile, ZipInfo, ZIP_DEFLATED
from urllib.parse import unquote
import re
from catalog import ROOT, BOOKS, parse

site = ROOT / ".lake/build/literate-html"
verso = ROOT / ".lake/packages/verso"
destination = ROOT / "Verso.zip"

def check():
    seen = 0
    chapters = 0
    for key in BOOKS:
        file, parts = parse(key)
        group = file.parent.name
        page = site / group / key / "index.html"
        text = page.read_text(encoding="utf8")
        headings = re.findall(r'<h2[^>]*>([0-9]+)\.', text)
        if list(map(int, headings)) != list(range(1, len(parts) + 1)):
            raise ValueError(f"Chapter order in {key}: {headings}")
        if f'id="mod-doc-{group}___{key}-' not in text or 'src="study.js"' not in text:
            raise ValueError(f"Missing guide hooks in {key}")
        for part in parts:
            chapters += 1
            for item in part["items"]:
                name = item["name"]
                if f'data-binding="const-{group}.{key}.{name}"' not in text:
                    raise ValueError(f"Missing declaration {key}.{name}")
                seen += 1
        for loc in ("index.html", "SemesterOne/Verification/index.html", group+"/index.html"):
            if f'href="{group}/{key}/"' not in (site/loc).read_text(encoding="utf8"):
                raise ValueError(f"Missing link to {key} from {loc}")
    for html in site.rglob("index.html"):
        text = html.read_text(encoding="utf8")
        for url in re.findall(r'<(?:a|script|link|img)\b[^>]*?\s(?:href|src)="([^"]+)"', text):
            path = unquote(url.partition("#")[0].partition("?")[0])
            if not path or ":" in path or path.startswith("//"):
                continue
            target = site / path
            if target.is_dir():
                target = target / "index.html"
            if not target.exists():
                raise ValueError(f"Missing local link {url} in {html}")
    print(f"{len(BOOKS)} volumes, {chapters} chapters and {seen} named results in HTML")

def notices():
    info = verso / "src/verso-manual/VersoManual/LicenseInfo/Licenses.lean"
    licenses = info.read_text(encoding="utf8")
    chunks = ["Verso · Lean FRO LLC", (verso / "LICENSE").read_text(encoding="utf8")]
    for entry in licenses.split("public def ")[1:]:
        name = re.search(r'dependency := "([^"]+)"', entry)
        if name:
            chunks.append(name[1])
            chunks.extend(re.findall('r#"(.*?)"#', entry, re.S))
    return "\n\n".join(chunks).encode("utf8")

def put(archive, name, contents):
    info = ZipInfo(name)
    info.compress_type = ZIP_DEFLATED
    info.external_attr = 0o100644 << 16
    archive.writestr(info, contents, compresslevel=9)

if __name__ == "__main__":
    check()
    with ZipFile(destination, "w") as archive:
        put(archive, "START.txt", (
            "Extract all files. From this folder run\n\n"
            "    python -m http.server 8000 --bind 127.0.0.1\n\n"
            "Open http://127.0.0.1:8000/ in a browser. Press Ctrl+C to stop the server.\n"
            "All eleven volumes share one search index. Use the menu to change books.\n"
        ).encode("utf8"))
        put(archive, "NOTICES.txt", notices())
        for file in sorted(site.rglob("*")):
            if file.is_file():
                put(archive, file.relative_to(site).as_posix(), file.read_bytes())
    with ZipFile(destination) as archive:
        if archive.testzip() is not None:
            raise ValueError("Damaged archive")
        print(f"{len(archive.namelist())} files, {destination.stat().st_size} bytes")

