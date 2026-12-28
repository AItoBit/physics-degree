"""Run inside 'lake env' with Python 3.11 or later. No third-party packages."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys
import tomllib

ROOT = Path(__file__).resolve().parent
LIBS = tomllib.loads((ROOT / 'lakefile.toml').read_text('utf-8'))['lean_lib']
BOOKS = {b['name']: ROOT / b['srcDir'] / (b['name']+'.lean') for b in LIBS}
ALLOWED = {'propext', 'Classical.choice', 'Quot.sound'}
PROHIBITED = r'\b(sorry|admit|axiom|unsafe|native_decide|sorryAx|implemented_by|extern|opaque)\b'

def read_source(name):
    source = BOOKS[name].read_text('utf-8')
    code = re.sub(r'/-!.*?-/', lambda m: '\n'*m[0].count('\n'),source, flags=re.S)
    bad = re.search(PROHIBITED, code)
    if bad:
        raise ValueError(f'{name} contains {bad[0]}')
    if not re.search(r'^namespace '+name+'$', code, re.M):
        raise ValueError(f'Unexpected namespace in {name}')
    items = {}
    for m in re.finditer(r"^(?:lemma|theorem) +([\w']+)",code,re.M):
        n = m[1]
        if n in items:
            raise ValueError(f'Duplicate {name}.{n}')
        items[n] = code.count('\n',0,m.start())+1
    if not items:
        raise ValueError(f'No named results in {name}')
    return source,items

def verify(name):
    source,items = read_source(name)
    queries = ''.join(f'\n#check {name}.{n}\n#print axioms {name}.{n}\n' for n in items)
    run = subprocess.run(['lean','-j1','--stdin'],cwd=ROOT,input=source+queries,
                         encoding='utf-8',capture_output=True)
    out = run.stdout+run.stderr
    if run.returncode or 'warning:' in out:
        print(out.split(f'{name}.{next(iter(items))} ')[0][:6000],flush=True)
        raise RuntimeError(f'{name} raised diagnostics or failed with code {run.returncode}')
    rows = []
    for n,line in items.items():
        pat = re.escape(f"'{name}.{n}'")+r" (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])"
        report = re.search(pat,out)
        if not report:
            raise ValueError(f'Missing axiom report for {name}.{n}\n{out[-450:]}')
        deps = {s.strip() for s in (report[1] or '').split(',') if s.strip()}
        if deps - ALLOWED:
            raise ValueError(f'{name}.{n} uses {deps - ALLOWED}')
        rows.append([n,line,sorted(deps)])
    print(f'{name}  {len(items)} results checked',flush=True)
    return dict(digest=hashlib.sha256(source.encode('utf-8')).hexdigest(),results=rows)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('names',nargs='*',help='Library names. Defaults to all seven.')
    parser.add_argument('--record',action='store_true',help='Refresh per-book audit evidence')
    args=parser.parse_args()
    names=args.names or list(BOOKS)
    if set(names)-BOOKS.keys():
        sys.exit('Unknown target. Choose from '+', '.join(BOOKS))
    version=subprocess.check_output(['lean','--version'],encoding='utf8').strip()
    print(version,flush=True)
    if 'version 4.36.0,' not in version:
        sys.exit('Use the version pinned in lean-toolchain.')
    for name in names:
        result=verify(name)
        dest=BOOKS[name].with_name('verification.json')
        serialized=json.dumps(result,ensure_ascii=False,separators=(',',':')).replace('],["','],\n["')+'\n'
        if args.record:
            dest.write_text(serialized,encoding='utf8')
        elif dest.read_text('utf8')!=serialized:
            sys.exit(f'Stale verification evidence in {dest}')
    print('All requested volumes passed.')

if __name__=='__main__':
    main()
