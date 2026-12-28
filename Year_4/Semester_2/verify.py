"""Run Lean on the full semester and audit the axioms of every named result."""
from pathlib import Path
import re, subprocess, hashlib, json, os
os.chdir(Path(__file__).resolve().parent)
catalog = json.loads(Path('library.json').read_text(encoding='utf8'))
out = Path('checks')
out.mkdir(exist_ok=True)
tmp = Path('.lake/checks')
tmp.mkdir(parents=True, exist_ok=True)
names, records, combined = [], [], ['import Std\n']
index = ['# Exercise index', '', 'Each link opens the question, hint and solution. The declarations in the last column follow the solution in the source. Consult the chapter scope for the part of the reasoning they cover.', '']
allowed = {'propext', 'Classical.choice', 'Quot.sound'}
def write(p, s):
    p.write_text(s, encoding='utf8', newline='\n')
for item in catalog:
    f = Path(item['source'])
    s = f.read_text(encoding='utf8')
    if not s.startswith('import Std\n'):
        raise ValueError(f)
    code = re.sub(r'/-.*?-/|--[^\n]*', '', s, flags=re.S)
    if re.search(r'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern|opaque)\b', code):
        raise ValueError(f)
    stack, results = [], []
    for line in code.splitlines():
        m = re.match(r'^\s*(namespace|end|theorem|lemma)\s+([^\s(:{]+)', line)
        if not m:
            continue
        kind, name = m.groups()
        if kind == 'namespace':
            stack.append(name)
        elif kind == 'end':
            if stack.pop() != name:
                raise ValueError(line)
        else:
            results.append('.'.join(stack + [name]))
    ns = lambda pattern: len(re.findall(pattern, s, re.M))
    chapters, exercises = ns(r'^# '), ns(r'^## Exercise \d+')
    if (stack or not results or chapters != ns(r'^## Scope') or
            exercises != ns(r'^\*\*Hint') or exercises != ns(r'^\*\*Solution')):
        raise ValueError((f, chapters, exercises, len(results)))
    names.extend(results)
    index += ['## '+item['title'], '', '| Exercise | Chapter | Lean results |', '| --- | --- | --- |']
    blocks = list(re.finditer(r'(?ms)^## Exercise .*?(?=^## (?:Exercise|Scope))', s))
    if len(blocks) != exercises:
        raise ValueError(f)
    for match in blocks:
        start = match.start()
        block = match[0]
        if block.count('**Hint') != 1 or block.count('**Solution') != 1:
            raise ValueError((f, block.splitlines()[0]))
        prefix = s[:start]
        scope = re.findall(r'(?m)^namespace (.+)', prefix)[-1]
        chapter = re.findall(r'(?m)^# (.+)', prefix)[-1]
        title = block.splitlines()[0][3:].replace('|', '&#124;')
        line_no = prefix.count('\n')+1
        refs = []
        for m in re.finditer(r'(?m)^(?:theorem|lemma)\s+([^\s(:{]+)', block):
            name = m[1]
            if scope+'.'+name in results:
                line = line_no+block[:m.start()].count('\n')
                refs.append(f'[`{name}`](../{f.as_posix()}#L{line})')
        if not refs:
            raise ValueError((f,title))
        index.append(f'| [{title}](../{f.as_posix()}#L{line_no}) | {chapter} | '+', '.join(refs)+' |')
    index.append('')
    combined.append('\n-- '+f.as_posix()+'\n'+s.split('\n', 1)[1]+'\n')
    records.append(dict(module=f.stem, sha256=hashlib.sha256(s.encode()).hexdigest(),
                        chapters=chapters, exercises=exercises, theorems=results))
if len(names) != len(set(names)):
    raise ValueError("Duplicate result name")
combined.append('\n'+'\n'.join('#print axioms '+n for n in names)+'\n')
target = tmp/'Semester.lean'
write(target, ''.join(combined))
version = subprocess.check_output(['lean', '--version'], encoding='utf8').strip()
if 'version 4.36.0' not in version:
    raise ValueError(version)
proc = subprocess.run(['lean', str(target)], stdout=subprocess.PIPE,
                      stderr=subprocess.STDOUT, encoding='utf8', env=dict(os.environ, LEAN_NUM_THREADS='1'))
if proc.returncode or 'warning:' in proc.stdout:
    print(proc.stdout[:2600])
    raise SystemExit(1)
diagnostics = re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", proc.stdout, re.S)
if set(names) != {n for n, _ in diagnostics}:
    raise ValueError(set(names).symmetric_difference(n for n, _ in diagnostics))
used = {x.strip() for _, ax in diagnostics for x in ax.split(',') if x.strip()}
if not used <= allowed:
    raise ValueError(used)
write(out/'lean.log', version+'\n'+proc.stdout)
write(out/'exercises.md', '\n'.join(index).rstrip()+'\n')
report = dict(version=version, modules=records, proofs=len(names), foundations=sorted(used),
              chapters=sum(r['chapters'] for r in records), exercises=sum(r['exercises'] for r in records))
write(out/'coverage.json', json.dumps(report, ensure_ascii=False, indent=2)+'\n')
print(version, report['chapters'], 'chapters,', report['exercises'], 'exercises,', len(names), 'results')
