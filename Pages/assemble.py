"""Add the catalogue and remaining Verso editions to the first-year site."""
from pathlib import Path
from html.parser import HTMLParser
from urllib.parse import unquote, urlsplit
import hashlib
import re
import subprocess
import tarfile

SOURCE = Path(__file__).resolve().parent
SITE = Path("_site")
ARCHIVE = SOURCE / "books.tar.xz"
DIGEST = "b55cd6ba28845df4b563c2ac934b5bf20f78608528a58c02d405a13ffe660346"

if hashlib.sha256(ARCHIVE.read_bytes()).hexdigest() != DIGEST:
    raise ValueError("The compressed Verso edition has changed. Check the release digest.")

# The deployment workflow has already checked both first-year editions.
# Retain their published URLs and their separate search indexes.
for page in SITE.rglob("index.html"):
    text = page.read_text(encoding="utf-8")
    marker = '<div class="sidebar-content">'
    home = "../../" if page.is_relative_to(SITE / "Year_1" / "Semester_2") else "./"
    link = (f'<a href="{home}" class="library-home" style="display:block;font:600 14px/1.45 '
            'system-ui,sans-serif;padding:10px 9px;margin:2px 0 14px;color:#146363;'
            'background:#e6f3ef;border-radius:5px;text-decoration:none">← All physics books</a>')
    if marker in text:
        page.write_text(text.replace(marker, marker + link, 1), encoding="utf-8")

with tarfile.open(ARCHIVE, "r:xz") as tar:
    for item in tar.getmembers():
        if not item.isfile() or (item.name != ".nojekyll" and
                not item.name.startswith(("year-2/", "year-3/", "year-4/"))):
            raise ValueError(item.name)
    tar.extractall(SITE, filter="data")

class Catalogue(HTMLParser):
    def __init__(self):
        super().__init__()
        self.books = set()
        self.units = set()
        self.courses = []

    def handle_starttag(self, tag, attrs):
        if tag != "a":
            return
        attrs = dict(attrs)
        href = attrs.get("href", "")
        folder = "https://github.com/AItoBit/physics-degree/tree/main/"
        if href.startswith(folder):
            self.courses.append(href.removeprefix(folder))
        url = urlsplit(href)
        if url.scheme or not url.path:
            return
        target = SITE / unquote(url.path)
        if target.is_dir():
            target = target / "index.html"
        if not target.is_file() or target.stat().st_size < 512:
            raise ValueError(f"Missing reader for {href}")
        if url.fragment and f'id="{unquote(url.fragment)}"' not in target.read_text(encoding="utf-8"):
            raise ValueError(f"Missing chapter for {href}")
        if attrs.get("class") == "entry":
            self.books.add(href)
        elif attrs.get("class") == "unit":
            self.units.add(href)

catalogue = (SOURCE / "index.html").read_text(encoding="utf-8")
parser = Catalogue()
parser.feed(catalogue)
if len(parser.books) != 53 or len(parser.units) != 11:
    raise ValueError((len(parser.books), len(parser.units)))

# The Pages job checks out only the readers and the catalogue. Read directory
# names from the Git tree so that empty course folders are included as well.
if (SOURCE.parent / ".git").exists():
    paths = subprocess.check_output(
        ["git", "ls-tree", "-dr", "--name-only", "HEAD"],
        cwd=SOURCE.parent, encoding="utf-8"
    ).splitlines()
    courses = [p for p in paths if re.fullmatch(r"Year_\d+/Semester_\d+/\d\d_[^/]+", p)]
    if parser.courses != courses:
        raise ValueError("Check the order and paths of the course folders in Pages/index.html")
    print(f"Checked all {len(courses)} course folders in repository order.")
(SITE / "index.html").write_text(catalogue, encoding="utf-8")
print("Checked 53 book paths and 11 fieldbook sections.")
