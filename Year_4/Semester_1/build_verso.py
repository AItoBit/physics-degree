"""Elaborate every book independently and build an offline Verso reader."""
from pathlib import Path
import re, os, json, hashlib, subprocess, shutil, zipfile
from html import escape
import xml.etree.ElementTree as ET
os.chdir(Path(__file__).resolve().parent)
def read(p):
    return Path(p).read_text(encoding='utf8')
def write(p, s):
    Path(p).write_text(s, encoding='utf8', newline='\n')
library = json.loads(read('library.json'))
records = json.loads(read('checks/coverage.json'))['modules']
modules = [Path(x['source']) for x in library]
if [p.stem for p in modules] != [x['module'] for x in records]:
    raise ValueError('Refresh the verification report first.')
for p, rec in zip(modules, records):
    if hashlib.sha256(read(p).encode()).hexdigest() != rec['sha256']:
        raise ValueError('Rerun verify.py for '+str(p))
modules = [Path('YearFour.lean')] + modules + [Path('Verification.lean')]
dst = Path('.lake/build/literate')
dst.mkdir(exist_ok=True, parents=True)
os.environ['LEAN_NUM_THREADS'] = '1'
os.environ['LEAN_SRC_PATH'] = os.pathsep.join(dict.fromkeys(str(p.parent.resolve()) for p in modules))
lines = []
for src in modules:
    m = src.stem
    out, setup = dst/(m+'.json'), dst/(m+'.setup.json')
    write(setup, json.dumps(dict(plugins=[], package='PhysicsYearFour', options={},
                                  name=m, isModule=False, importArts={}, dynlibs=[])))
    digest = hashlib.sha256(read(src).encode()).hexdigest()
    stamp = dst/(m+'.sha256')
    if not (out.is_file() and stamp.is_file() and read(stamp) == digest):
        print('Rendering', m, flush=True)
        subprocess.run(['verso-literate', m, str(out), '--setup', str(setup)], check=True)
        json.loads(read(out))
        write(stamp, digest)
    lines.append(m+'\t'+out.as_posix()+'\t'+src.parent.as_posix())
write(dst/'map.txt', '\n'.join(lines)+'\n')
subprocess.run(['verso-literate-html', 'Verso', str(dst/'map.txt'), 'literate.toml'], check=True)
tags = '|'.join(m.stem for m in modules)
figures = Path('Verso/figures')
figures.mkdir(exist_ok=True)
for src in modules:
    if src.parent == Path('.'):
        continue
    pic = Path('figures')/(src.stem+'.svg')
    shutil.copyfile(pic, figures/pic.name)
for p in Path('Verso').rglob('*.html'):
    s = re.sub(r'href="((?:\.\./|\./)*(?:'+tags+r')/)(#[^"]+)?"', r'href="\1index.html\2"', read(p))
    s = re.sub(r'href="((?:\.\./)+|\./)(#[^"]+)?"', r'href="\1index.html\2"', s)
    svg = figures/(p.parent.name+'.svg')
    if svg.exists() and 'class="opening-diagram"' not in s:
        caption = escape(ET.parse(svg).findtext('{http://www.w3.org/2000/svg}title'))
        graph = (f'<figure class="opening-diagram"><img src="figures/{svg.name}" alt=""/>'
                 f'<figcaption>{caption}</figcaption></figure>')
        s, count = re.subn(r'<h3\b[^>]*>Exercise 1\b', lambda m: graph+m[0], s, count=1)
        if count != 1:
            raise ValueError(p)
    write(p, s)
with zipfile.ZipFile('Verso-Reader.zip', 'w', zipfile.ZIP_DEFLATED, compresslevel=9) as z:
    for p in sorted(Path('Verso').rglob('*')):
        if p.is_file():
            z.write(p)
print('Verso reader ready. Open Verso/index.html.')
