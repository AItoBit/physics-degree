"""Publish Verso readers and navigation under the GitHub course hierarchy."""
import argparse
from collections import defaultdict
from html import escape, unescape
from pathlib import Path
from urllib.parse import unquote, urljoin, urlsplit
import hashlib
import posixpath
import re
import shutil
import subprocess
import tarfile
import zipfile

ROOT = Path(__file__).resolve().parents[1]
SITE = Path("_site")
ARCHIVE = ROOT / "Pages/books.tar.xz"
DIGEST = "b55cd6ba28845df4b563c2ac934b5bf20f78608528a58c02d405a13ffe660346"
GITHUB = "https://github.com/AItoBit/physics-degree/tree/main/"
COURSE = re.compile(r"Year_\d+/Semester_\d+/\d\d_[^/]+")


def index(path):
    return SITE / path / "index.html"


def write(path, html):
    target = index(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(html, encoding="utf-8")


def link(label, target):
    return f'<a href="{escape(target, quote=True)}">{escape(label)}</a>'


def relative(directory, target):
    path, separator, fragment = target.partition("#")
    return posixpath.relpath(path or ".", directory or ".") + "/" + separator + fragment


def landing(directory, title, rows, intro=""):
    nav = link("Physics Degree", relative(directory, ""))
    parent = str(Path(directory).parent)
    if parent != ".":
        nav += " / " + link(parent.split("/")[-1].replace("_", " "), relative(directory, parent))
    items = "".join(f"<li>{link(label, href)}</li>" for label, href in rows)
    write(directory, f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{escape(title)} · Physics Degree</title>
<style>
body{{max-width:48rem;margin:3rem auto;padding:0 1rem;font:1.2rem/1.65 Georgia,serif;color:#18343a;background:#f9faf7}}
a{{color:#146363}} li{{margin:.5rem 0}} nav{{font:1rem system-ui}}
</style>
<main><nav>{nav}</nav><h1>{escape(title)}</h1>{intro}<ul>{items}</ul></main></html>
""")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--export-pdf", action="store_true")
    parser.add_argument("--chromium", help="Use an installed Chromium executable")
    options = parser.parse_args()
    editions = []
    for semester, old in [(1, ""), (2, "Year_1/Semester_2")]:
        with zipfile.ZipFile(ROOT / f"Year_1/Semester_{semester}/Verso.zip") as archive:
            archive.extractall(SITE / old)
    if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
        raise ValueError("Check the Verso archive digest.")
    with tarfile.open(ARCHIVE) as archive:
        for item in archive.getmembers():
            if not item.isfile() or (item.name != ".nojekyll" and
                    not item.name.startswith(("year-2/", "year-3/", "year-4/"))):
                raise ValueError(item.name)
        archive.extractall(SITE, filter="data")

    source = (ROOT / "Pages/index.html").read_text(encoding="utf-8")
    paths = subprocess.check_output(
        ["git", "ls-tree", "-dr", "--name-only", "HEAD"], cwd=ROOT, text=True
    ).splitlines()
    folders = [p for p in paths if COURSE.fullmatch(p)]
    subfolders = set(paths)
    published = {"year-3/Fieldbook/": "Year_3/Fieldbook/"}
    course_pages = {}
    reader_parents = {"Year_3/Fieldbook/": "Year_3"}
    semesters = defaultdict(list)
    units = []
    books = 1

    def pdf_links(directory):
        rows = []
        for pdf in sorted((ROOT / directory).glob("*.pdf")):
            target = SITE / directory / pdf.name
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(pdf, target)
            rows.append((pdf.stem + " (PDF)", pdf.name))
        return rows

    def arrange(match):
        nonlocal books
        block = match[0]
        course = re.search(re.escape(GITHUB) + r'(Year_[^"]+)', block)[1]
        title = re.search(r'<span class="num">\d+</span> (.*?)<span class="ext"', block)[1]
        title = unescape(title)
        semester = course.rsplit("/", 1)[0]
        semesters[semester].append((Path(course).name[:2] + " · " + title, course))
        rows = []

        def arrange_reader(item):
            nonlocal books
            kind, old, label = item.groups()
            if kind == "entry":
                books += 1
                numbered = [
                    p for p in sorted(subfolders)
                    if p.startswith(course + "/") and p.count("/") == 3
                    and re.match(r"\d\d_", Path(p).name)
                ]
                offset = len(rows)
                destination = (numbered[offset] if numbered else course + "/" + old.strip("/").split("/")[-1]) + "/"
                published[old] = destination
                reader_parents[destination] = course
                if semester in {"Year_1/Semester_2", "Year_2/Semester_1"} or old in {"year-2/StatisticalMechanics/", "_readers/astrophysics/AstrophysicsFoundations/"}:
                    filename = old.strip("/").split("/")[-1] + ".pdf"
                    editions.append((destination, destination + filename, unescape(label)))
            else:
                old, fragment = old.split("#", 1)
                destination = published[old] + "#" + fragment
                units.append((old, fragment))
            rows.append((unescape(label), relative(course, destination)))
            return item[0].replace(f'href="{item[2]}"', f'href="{destination}"', 1)

        block = re.sub(r'<a class="(entry|unit)" href="([^"]+)"[^>]*>.*?<span class="t">(.*?)</span>',
                       arrange_reader, block, flags=re.S)
        if options.export_pdf:
            rows.extend((title + " (PDF)", posixpath.relpath(target, course))
                        for reader, target, title in editions if reader_parents[reader] == course)
        pending = re.search(r'data-pending="(\d+)"', block)
        intro = f"<p>Standalone books pending: {pending[1]}.</p>" if pending else ""
        course_pages[course] = (title, [("GitHub course folder", GITHUB + course), *rows, *pdf_links(course)], intro)
        return block.replace("</h4>", f'</h4><p class="course-page">{link("Course materials", course + "/")}</p>', 1)

    catalogue = re.sub(r'<div(?: data-pending="\d+")? class="course".*?</div>', arrange, source, flags=re.S)
    if list(course_pages) != folders or books != 54 or len(units) != 11:
        raise ValueError("Catalogue does not match the Git course folders, books or experiments.")

    reader_indexes = {
        "SemesterOne/": "Year_1/Semester_1/Verso/",
        "Year_1/Semester_2/index.html": "Year_1/Semester_2/Verso/",
        "year-2/": "Year_2/Verso/",
        "year-3/": "Year_3/Verso/",
        "year-4/semester-1/": "Year_4/Semester_1/Verso/",
        "year-4/semester-2/": "Year_4/Semester_2/Verso/",
    }
    published.update(reader_indexes)
    for old, fragment in units:
        if f'id="{unquote(fragment)}"' not in index(old).read_text(encoding="utf-8"):
            raise ValueError(f"Missing experiment {old}#{fragment}")

    def reader_links(html, base):
        def replace(match):
            value = unescape(match[1])
            url = urlsplit(value)
            if url.scheme or url.netloc or not url.path:
                return match[0]
            resolved = urlsplit(urljoin("/" + base, value)).path.lstrip("/")
            route = published.get(resolved) or published.get(resolved.removesuffix("index.html"))
            if route is None:
                return match[0]
            suffix = ("?" + url.query if url.query else "") + ("#" + url.fragment if url.fragment else "")
            return f'href="{escape(relative(base, route) + suffix, quote=True)}"'

        return re.sub(r'(?<![\w-])href="([^"]+)"', replace, html)

    originals = {}
    for old in published:
        path = SITE / old if old.endswith(".html") else index(old)
        originals[old] = path.read_text(encoding="utf-8")

    for old, destination in published.items():
        original_dir = old.rsplit("/", 1)[0] + "/"
        html = originals[old]
        base_tag = re.search(r'<base href="([^"]+)"\s*/?>', html)
        base = urljoin("/" + original_dir, base_tag[1] if base_tag else "./").lstrip("/")
        adjusted = relative(destination, base)
        html = reader_links(html, base)
        tag = f'<base href="{adjusted}">'
        if base_tag:
            html = re.sub(r'<base href="[^"]+"\s*/?>', lambda _: tag, html, count=1)
        else:
            html = re.sub(r'<head(?:\s[^>]*)?>', lambda m: m[0] + tag, html, count=1, flags=re.I)
        parent = reader_parents.get(destination, str(Path(destination).parent))
        return_link = link("Course catalogue", relative(base, parent))
        sidebar = '<div class="sidebar-content">'
        if sidebar in html:
            html = html.replace(sidebar, sidebar + return_link, 1)
        else:
            html = re.sub(r'<body(?:\s[^>]*)?>', lambda m: m[0] + f"<nav>{return_link}</nav>",
                          html, count=1, flags=re.I)
        write(destination, html)

    for semester, courses in semesters.items():
        year, label = semester.split("/")
        rows = [(title, relative(semester, course)) for title, course in courses]
        if semester + "/Verso/" in reader_indexes.values():
            rows.append(("Verso semester reader", "Verso/"))
        landing(semester, f"{year.replace('_', ' ')} · {label.replace('_', ' ')}", rows + pdf_links(semester))
    for y in range(1, 5):
        year = f"Year_{y}"
        rows = [(f"Semester {s}", f"Semester_{s}/") for s in (1, 2)]
        if year + "/Verso/" in reader_indexes.values():
            rows.append(("Verso year reader", "Verso/"))
        if y == 3:
            rows.append(("Physics in Eleven Experiments", "Fieldbook/"))
        landing(year, f"Year {y}", rows)
    for course, (title, rows, intro) in course_pages.items():
        landing(course, title, rows, intro)
    for old, target in reader_indexes.items():
        if old == "Year_1/Semester_2/index.html":
            catalogue = catalogue.replace('href="Year_1/Semester_2/" aria-label="Open', f'href="{target}" aria-label="Open')
        else:
            catalogue = catalogue.replace(f'href="{old}"', f'href="{target}"')
    catalogue = catalogue.replace('href="year-3/Fieldbook/', 'href="Year_3/Fieldbook/')
    for semester in semesters:
        y, s = semester.split("/")
        anchor = f"year-{y[-1]}-semester-{s[-1]}"
        catalogue = catalogue.replace(
            f'id="{anchor}"><h3 class="bandhead">Semester {s[-1]}',
            f'id="{anchor}"><h3 class="bandhead">{link("Semester " + s[-1], semester + "/")}',
        )
    write("", catalogue)
    if options.export_pdf:
        if len(editions) != 19:
            raise ValueError(f"Expected 19 Verso print editions, found {len(editions)}.")
        from export_pdf import export_books

        export_books(SITE, editions, options.chromium)
    print(f"Published {len(folders)} courses, {books} books and {len(units)} experiment links.")


if __name__ == "__main__":
    main()
