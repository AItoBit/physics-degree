"""Derive navigation and result links from the print edition's sources."""
import json,re
from collections import defaultdict
from catalog import ROOT,BOOKS,parse
groups=defaultdict(list)
subjects=dict(AnalysisI='Analysis I',GeneralPhysicsI='General Physics I',Programming='Programming',GeneralChemistry='General Chemistry',LinearAlgebraI='Linear Algebra I')
config="""landing_page = "SemesterOne"
docstrings_as_text = true
show_imports = false
hide_commands = ["namespace", "end", "open", "set_option"]
extra_css = ["web/edition.css"]
extra_js = ["web/study.js"]

[metadata]
title = "Physics Degree"
description = "Eleven independent books with worked problems and Lean proofs."

[order_children]
"SemesterOne" = ["SemesterOne.Verso", "SemesterOne.Verification"]
"""
metadata={}
for k in sorted(BOOKS,key=lambda k:BOOKS[k][0]):
    f,ch=parse(k)
    v,title,sub,color,fig,cap,routes=BOOKS[k]
    count=sum(len(a['items']) for a in ch)
    ex=sum(i['kind'] in ('Workshop','Exercise') for a in ch for i in a['items'])
    groups[f.parent.name].append(k)
    metadata[k]=dict(volume=v,title=title,subtitle=sub,color=color,figure=fig,caption=cap,routes=routes,results=count,exercises=ex,chapters=len(ch))
    assert len(ch)==len(set(c['title'] for c in ch)) and max(x for _,r,_ in routes for x in r)<=len(ch)
def put(p,t):
    p.parent.mkdir(exist_ok=True)
    t=t.rstrip()+'\n'
    if not p.exists() or p.read_text(encoding='utf8')!=t:
        p.write_bytes(t.encode('utf8'))
def page(p,t,lines):
    put(p,'import Std\n\n/-!\n# '+t+'\n\n'+'\n'.join(lines)+'\n-/')
root=['Choose a subject or start with a reading route. Each chapter has an explanatory argument, a Lean proof, a solved problem and a note on its assumptions.','']
guide=['The numbers in each path are chapters. On a book page, use the links above the text to follow a path.','']
ver=['Each result has a written argument and a named Lean declaration. An empirical law or a program model specifies the assumptions under which its conclusions hold.','']
for group,keys in groups.items():
    config+=json.dumps(group)+' = '+json.dumps([group+'.'+k for k in keys])+'\n'
config+='\n[modules."SemesterOne"]\ntitle = "First semester"\n\n[modules."SemesterOne.Verso"]\ntitle = "Reading routes"\n\n[modules."SemesterOne.Verification"]\ntitle = "Verification"\n'
total,tasks,chapters=[sum(r[name] for r in metadata.values()) for name in ('results','exercises','chapters')]
index=['# Physics degree · First semester','',f'Eleven English books across five subjects. The {chapters} chapters include {tasks} solved problems and {total} named results in Lean 4.','', 'Each PDF has linked contents, a figure, three reading routes and a verification index. The Lean source doubles as the Verso edition.','']
index+=['[Start here · From a measurement to a proof](Reading.md) introduces the notation and works through a complete argument.','','[Download the Verso edition](Verso.zip) for the searchable web version of all eleven books. Extract the archive and follow START.txt.','']
matrix=['# Verification','', f'The index links to {total} named proofs, including the {tasks} solved problems. Coverage refers to this edition. Physical observations, empirical laws and the semantics of external programming languages are outside the Lean kernel.','', 'Use the [semester guide](README.md#rebuild-and-check) to check the pinned sources.','']
for group,keys in groups.items():
    path=parse(keys[0])[0].parents[1]
    subject=subjects[group]
    root+=['## '+subject,'']
    config+='\n[modules."'+group+'"]\ntitle = "'+subject+'"\n'
    intro=['Choose a book. Each volume has independent chapter numbering.','']
    local=['# '+subject,'','Select a PDF to read or a source to inspect the proofs. The [semester guide](../README.md#rebuild-and-check) explains how to render the Verso edition.','']
    rows=['| Book | PDF | Lean and Verso | Chapters | Results | Solved problems |','|:--|:--|:--|--:|--:|--:|']
    for k in keys:
        f,ch=parse(k)
        d=metadata[k];title=d['title'];sub=d['subtitle'];n=d['results'];e=d['exercises']
        config+='\n[modules."'+group+'.'+k+'"]\ntitle = "'+title+'"\n'
        rows.append(f'| {title} | [Read]({k}.pdf) | [{k}.lean]({group}/{k}.lean) | {len(ch)} | {n} | {e} |')
        root.append(f' * [{title}]({group}/{k}/) · {sub}')
        intro.append(f' * [{title}]({group}/{k}/) · {sub}')
        guide+=['## '+title,'']
        for label,route,how in d['routes']:
            guide+=[f'**{label}** · '+ ' → '.join(str(x) for x in route)+'. '+how,'']
        ver+=[f'## {title}','',f'[{n} named results]({group}/{k}/) across {len(ch)} chapters, including {e} solved problems.','']
        matrix+=['## '+title,'','| Chapter | Named declarations |','|---|---|']
        src=f.read_text(encoding='utf8')
        for j,c in enumerate(ch,1):
            links=[]
            for item in c['items']:
                name=item['name']
                m=re.search(r'^(?:lemma|theorem) '+re.escape(name)+r'(?=[\s:(])',src,re.M)
                lineno=src.count('\n',0,m.start())+1
                links.append(f'[{name}]({f.relative_to(ROOT).as_posix()}#L{lineno})')
            matrix+=[f'| {j}. {c["title"]} | '+ ' · '.join(links)+' |']
        matrix+=['']
    root+=['']
    index+=['## ['+subject+']('+path.name+'/)','']+[r.replace('](',']('+path.name+'/') for r in rows]+['']
    local+=rows+['','[Result index](../Verification.md)']
    if group=='Programming':
        local+=['','### Run the examples','','From this directory with a C17 compiler, a C++17 compiler and Python 3.10 or newer, run','','    cc -std=c17 -Wall -Wextra -pedantic measurements.c -o measurements','    ./measurements','    c++ -std=c++17 -Wall -Wextra -pedantic instrument.cpp -o instrument','    ./instrument','    python observatory.py','','Keep assertions enabled. C uses a temporary stream for its file example. The tests check concrete runs. The theorems prove properties of the companion Lean models.']
    put(path/'README.md','\n'.join(local))
    page(path/(group+'.lean'),subject,intro)
ver+=['## How to check the proofs','','Run the build and the axiom audit from the semester directory. The audit accepts only propositional extensionality, quotient soundness and classical choice as foundational dependencies. The result index in each PDF maps the short declaration names to pages.']
root+=['## Study tools','',' * [Reading routes](SemesterOne/Verso/)',' * [Verification](SemesterOne/Verification/)']
page(ROOT/'SemesterOne.lean','First semester',root)
page(ROOT/'SemesterOne/Verso.lean','Reading routes',guide)
page(ROOT/'SemesterOne/Verification.lean','Verification',ver)
put(ROOT/'literate.toml',config)
put(ROOT/'Verification.md','\n'.join(matrix))
index+=['## Rebuild and check','','Use the Lean version specified in lean-toolchain. From this directory with Lake and Python 3, run','','    lake exe cache get','    lake build','    lake env python verify.py --built','    lake query :literateHtml','    python -m http.server 8000 --directory .lake/build/literate-html','','The compiled audit imports all eleven volumes and checks the axiom dependencies of each named result. Run **lake env python verify.py** without the flag to recheck each source independently.','','Open [the local edition](http://localhost:8000/). For a single book, try **lake build Programming.C** and **lake env python verify.py C**. Each book can be read on its own. The common project pins Mathlib and Verso for all five courses.','','[Verification index](Verification.md) · [Programming examples](03_Programming/README.md)','','The proof check covers the precise propositions in these volumes. A physical law introduced as an assumption remains an assumption. For C, C++ and Python the models describe selected values, transitions and invariants. The executable examples have separate tests.','','## Regenerate the editions','','Run python tools/navigation.py to rebuild the guides. To typeset the PDFs, install ReportLab and point BOOK_FONTS to a directory with Source Serif 4 and Source Sans 3 in Regular and Semibold, and JuliaMono Regular, as static TrueType files. Run python tools/print_books.py. Run python tools/study.py with PyMuPDF installed to refresh the figures in Verso. Rebuild the site with lake query :literateHtml and run python tools/package_site.py to check the book links, chapters and declaration names and create Verso.zip.']
put(ROOT/'README.md','\n'.join(index))
put(ROOT/'web/books.json',json.dumps(metadata,ensure_ascii=False,indent=2))
print('chapters, results, problems',chapters,total,tasks)

