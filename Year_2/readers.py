import json,re,html,math
from pathlib import Path
from html import escape as esc
from verify import ROOT, BOOKS, read_source
import hashlib

TITLES=['Direct Current','Alternating Current','Classical Mechanics','Complex Analysis','Differential Equations','Thermodynamics and Chemical Change','Statistical Mechanics']
ROUTES=[
 ('Meter loading','1 2 3 4 6 7 8','Energy and storage','1 2 8 9 11 12 13'),
 ('Signal processing','1 2 3 4 5 7 8','Power delivery','1 2 5 9 10 11 12 14'),
 ('Conservation and motion','1 2 3 4 5 12 13','Modes and matter','1 3 6 7 8 9 10'),
 ('Geometry of maps','1 2 3 4 8 11','Recovering a function','1 4 5 6 7 9 10 13'),
 ('Dynamical systems','1 2 3 4 5 6 7','Modes and boundary data','1 2 5 7 8 9 10'),
 ('Engine design','1 2 3 4 5 7 8','Chemistry and cells','1 3 4 5 9 10 11 12 13 14 15'),
 ('Ensembles','1 2 3 4 5 6','Fluctuations and dynamics','1 2 4 5 7 8 9 10 11 12 13')
]
def graph(i):
 s=[]
 def path(d,c='#14565b',w=3,dash=''):
  s.append(f'<path d="{d}" stroke="{c}" stroke-width="{w}" fill="none" stroke-linejoin="round" stroke-linecap="round" stroke-dasharray="{dash or "none"}"/>')
 def label(x,y,t,c='#123c4a',sz=18):
  s.append(f'<text x="{x}" y="{y}" text-anchor="middle" fill="{c}" font-family="Arial,sans-serif" font-size="{sz}">{esc(t)}</text>')
 def dot(x,y,r=6,c='#c14c29'):
  s.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{c}"/>')
 cor='#ba4528'
 if i==0:
  cap='A source with internal resistance r drives two parallel loads. Both branches see the same terminal voltage. Trace a loop through each one.'
  path('M94 111V53H190L199 41L216 65L233 41L250 65L267 41L276 53H576V100M576 160V210H94V137M369 53V100M369 160V210M352 100H386V160H352ZM559 100H593V160H559Z')
  path('M56 111H132M74 136H114',cor,5)
  for y in [53,210]:dot(369,y)
  for x,y,t in [(57,150,'−'),(57,97,'+'),(88,180,'E'),(234,28,'r'),(327,137,'R₁'),(535,137,'R₂'),(478,39,'V')]:label(x,y,t)
 elif i==1:
  cap='Series impedance in the inductive case. The horizontal leg is resistance. The signed vertical leg is the net reactance. Reflect it below the axis for a capacitive load.'
  path('M108 202H486V42Z');path('M108 202L486 42',cor,5)
  path('M459 202V175H486M186 202Q186 185 180 172')
  label(299,230,'R');label(572,126,'Xₗ − X꜀');label(264,113,'|Z|',cor);label(208,185,'φ')
 elif i==2:
  cap='Two masses on a line. The centre of mass divides their separation in the inverse mass ratio. The distances shown are 2d and d.'
  path('M85 121H607M105 142V195M405 132V195M555 155V195M105 181H555')
  dot(105,121,19,'#14565b');dot(555,121,27,'#14565b');dot(405,121,8)
  for x,y,t in [(105,78,'m'),(555,70,'2m'),(405,92,'centre of mass'),(255,208,'2d'),(480,208,'d')]:label(x,y,t)
 elif i==3:
  cap='A circle about c encloses a sample point a. The pole at a lies strictly inside the path. Moving it onto the contour breaks the usual Cauchy formula.'
  path('M50 153H635M189 225V24','#9baba8',1.5)
  path('M407 125A98 98 0 1 1 211 125A98 98 0 1 1 407 125M297 16L280 32L303 40')
  path('M309 125H407',cor,2,'6 5');dot(309,125);dot(351,80)
  label(298,111,'c');label(367,71,'a');label(361,116,'R');label(556,59,'|z − c| = R');label(598,181,'Re z');label(142,38,'Im z')
 elif i==4:
  cap='Decay with y′ = −y and y(0) = 1. The exact curve is continuous. Euler values at intervals of one half follow the broken line and fall below the curve.'
  path('M85 19V209H626','#829a9c',2)
  path('M'+' L'.join(f'{85+5*j} {209-174*math.exp(-j*.03):.2f}' for j in range(101)))
  path('M'+' L'.join(f'{85+500*j/6:.2f} {209-174*0.5**j:.2f}' for j in range(7)),cor,2,'6 4')
  for j in range(7):dot(85+500*j/6,209-174*0.5**j,4.5)
  for j in range(4):label(85+500*j/3,233,str(j))
  label(62,40,'1');label(635,232,'t');label(440,51,'exp(−t)');label(441,80,'Euler  ·  h = ½',cor)
 elif i==5:
  cap='A binary tie line at fixed temperature. With endpoints 0.1 and 0.7, a sample at 0.5 lies two thirds of the way to the rich endpoint. Use the opposite arm to find the lean fraction.'
  path('M67 128H617M67 120V136M617 120V136')
  path('M122 100V80H342V100',cor,3);path('M342 100V80H452V100')
  for a,l in [(67,'0'),(122,'0.1'),(342,'0.5'),(452,'0.7'),(617,'1')]:label(a,165,l)
  dot(122,128,7,'#14565b');dot(342,128,9);dot(452,128,7,'#14565b')
  label(232,63,'0.4',cor);label(397,63,'0.2');label(342,213,'mole fraction of the second species')
 else:
  cap='Two levels separated by a positive energy gap. In the canonical model their weight ratio is exp(−βΔ). The common normalization cancels in that ratio.'
  path('M92 186H301M92 58H301M66 58V186M59 68L66 58L73 68M59 176L66 186L73 176')
  path('M390 58H471',cor,16);path('M390 186H610','#14565b',16)
  label(36,129,'Δ');label(200,45,'excited');label(200,171,'ground');label(532,63,'exp(−βΔ)');label(632,193,'1');label(499,222,'relative weights')
 return '<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 690 255" role="img" aria-label="'+esc(cap)+'"><rect width="690" height="255" rx="12" fill="#edf3ee"/>'+''.join(s)+'</svg>',cap
style="""*{box-sizing:border-box}body{margin:0;background:#faf9f4;color:#152e40;font:18px/1.65 Georgia,Cambria,serif}header{background:#122f3b;padding:20px 6%;display:flex;align-items:center;justify-content:space-between;gap:18px;flex-wrap:wrap}a{color:#006763;text-underline-offset:4px}header a,header small{color:#def6ea}small,summary,nav,button,figcaption,footer,strong,aside,input,label{font:600 .9rem/1.52 system-ui,sans-serif}small{color:#b14425;letter-spacing:.14em;text-transform:uppercase}main{width:min(850px,90%);margin:3rem auto}h1,h2{font-weight:normal;letter-spacing:-.04em;line-height:1.08;text-wrap:balance}h1{font-size:clamp(2.7rem,7vw,4.6rem);margin:.35em 0}h2{font-size:clamp(2rem,5vw,3rem);margin:.3em 0 .75em}strong{color:#055d57;font-size:1rem}section{border-top:2px solid #217366;margin:3em 0;padding-top:2em;scroll-margin-top:1rem}figure{margin:2.4em 0}svg{display:block;width:100%}figcaption{font-weight:400;color:#435965;margin:.9em auto;max-width:72ch}nav{background:#ecf1ec;border-radius:7px;padding:1.4em}nav a{display:block;padding:.35em}aside{margin:1rem 0;color:#365261}aside a{display:inline-block;padding:.15em .5em;margin:2px;border-radius:4px;background:#e2ece4;text-decoration:none}details{margin:1em 0 1.4em;background:white;border:1px solid #d2dfd8;border-radius:6px}summary{padding:12px 17px;cursor:pointer;overflow-wrap:anywhere;color:#12504b}details p{padding:0 1em}pre{overflow:auto;background:#132d3b;color:#f6f6eb;border-radius:5px;padding:20px;font:14px/1.58 Consolas,monospace;tab-size:2}details pre{margin:0}code{overflow-wrap:anywhere;font-size:.9em}button,input{border:1px solid #a4bfb9;background:white;color:#144c45;padding:.5em;border-radius:5px;max-width:100%}button{cursor:pointer}footer{border-top:1px solid #ced9d5;padding:16px 0;display:flex;justify-content:space-between;gap:12px}article{border-top:1px solid #c2d3ce;padding-top:1.2rem;margin-top:1.5rem}article a{font:600 .86rem system-ui,sans-serif}.index a{display:inline-block;margin:4px 10px 4px 0;overflow-wrap:anywhere;font:14px/1.45 Consolas,monospace}.scope{padding:14px 19px;border-left:4px solid #bf5423;background:#f8efe3}p{overflow-wrap:break-word}a:focus-visible,summary:focus-visible{outline:3px solid #b54021}@media print{section{break-before:page}header,button,input,footer{display:none}details,figure{break-inside:avoid}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:none;color:black;font-size:10pt}main{width:100%}}"""
def html(title,body,tag):
 return '<!doctype html><html lang="en"><head><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1"><title>'+title+'</title><style>'+style+'</style></head><body><header><small>Physics degree &nbsp; / &nbsp; Year 2</small>'+tag+'</header><main>'+body+'</main></body></html>'
def prose(s):
 s=esc(s.strip())
 s=re.sub(r'\*\*(.*?)\*\*',r'<strong>\1</strong>',s,flags=re.S)
 s=re.sub(r'`(.*?)`',r'<code>\1</code>',s)
 return ''.join(('<p class="scope">' if a.startswith('<strong>Scope') else '<p>')+a+'</p>' for a in re.split(r'\n\s*\n',s) if a.strip())
def route(i):
 a,b,c,d=ROUTES[i]
 return [(a,b.split()),(c,d.split())]
def write(p,s):p.write_text(s.rstrip()+'\n',encoding='utf8')
def chapter_text(t):
 parts=re.split(r'(/-!.*?-/)',t,flags=re.S)
 body=''
 for x in parts:
  if x.startswith('/-!'):
   s=x[3:-2].strip()
   a=re.split(r'(?=\*\*(?:Hint|Solution)\.\*\*)',s)
   body+=prose(a[0])
   for h in a[1:]:
    title='Hint' if h.startswith('**Hint') else 'Worked solution'
    body+='<details><summary>'+title+'</summary>'+prose(h.split('**',2)[-1])+'</details>'
  else:
   code=re.sub(r'^end \w+\s*$','',x,flags=re.M).strip()
   if not code:continue
   match=re.search(r"^(?:theorem|lemma) +([\w']+)",code,re.M)
   pre='<pre>'+esc(code)+'</pre>'
   if match:body+='<details class="lean" id="proof-'+match[1]+'"><summary>Lean 4 &nbsp; · &nbsp; '+match[1]+'</summary>'+pre+'</details>'
   else:body+=pre
 return body
def main():
 root='# Physics Degree · Year 2\n\nChoose an independent book. Open the HTML files locally to read offline. Use the Lean sources for the interactive Verso edition and the exact formal statements.\n\n'
 shelf='<small>Two semesters &nbsp; · &nbsp; Seven volumes</small><h1>Physics in Lean 4</h1><p>Start with a physical question. Read the argument, try a problem, then open the solution or inspect the Lean declaration. Each volume has its own routes, subject index and proof record.</p>'
 extras={}
 for i,(name,file) in enumerate(BOOKS.items()):
  src,items=read_source(name)
  path=file.parent
  title=TITLES[i]
  evidence=path/'verification.json'
  audit=json.loads(evidence.read_text('utf8')) if evidence.exists() else None
  if audit and audit['digest']!=hashlib.sha256(src.encode()).hexdigest():audit=None
  href=path.relative_to(ROOT).as_posix()
  heads=list(re.finditer(r'^## (\d+)\. (.+)$',src,re.M))
  assert [int(h[1]) for h in heads]==list(range(1,len(heads)+1)),name
  intro=src[src.index('/-!'):heads[0].start()]
  intro=re.sub(r'^# .*$', '', intro, flags=re.M)
  svg,cap=graph(i)
  write(path/'figure.svg',svg)
  extras[name]=[svg,cap,route(i),title,audit['results'] if audit else []]
  count=f'{len(heads)} chapters · {len(items)} named results'
  shelf+=f'<article><small>0{i+1} &nbsp; / &nbsp; {count}</small><h2><a href="{href}/index.html">{title}</a></h2><p>{cap}</p></article>'
  root+=f'{i+1}. [{title}]({href}/) · {count}\n'
  md=f'# {title}\n\n{count} · [Lean source]({name}.lean) · [Offline reader](index.html) · [Verification](Verification.md)\n\n![{cap}](figure.svg)\n\n{cap}\n\n## Reading routes\n\n'
  doc=f'<small>Volume 0{i+1} &nbsp; / &nbsp; {count}</small><h1>{title}</h1>'+chapter_text(intro+'\n-/')+f'<figure>{svg}<figcaption>{cap}</figcaption></figure>'
  for desc,seq in route(i):
   assert max(map(int,seq))<=len(heads),name
   doc+='<aside>'+desc+' &nbsp; '+''.join(f'<a href="#c{x}">{x}</a>' for x in seq)+'</aside>'
   md+=f'- **{desc}** · '+ ' → '.join(seq)+'\n'
  md+='\n## Chapter index\n\n'
  doc+='<nav id="contents"><small>Contents</small>'
  for h in heads:
   line=src.count('\n',0,h.start())+1
   md+=f'{h[1]}. [{h[2]}]({name}.lean#L{line})\n'
   doc+=f'<a href="#c{h[1]}">{esc(h[0][3:])}</a>'
  doc+='<a href="#index">Index of results</a><a href="#verification">Verification</a></nav><p><button id="toggle">Expand all solutions and proofs</button></p>'
  for j,h in enumerate(heads):
   end=heads[j+1].start() if j+1<len(heads) else len(src)
   content=src[h.end():end]
   if j+1<len(heads): content=content.rstrip()+'\n-/'
   content='/-!'+content
   body=chapter_text(content)
   doc+=f'<section id="c{j+1}"><small>Chapter {j+1:02d}</small><h2>{esc(h[2])}</h2>'+body+'<footer><a href="#contents">Contents</a><a href="'+(f'#c{j+2}' if j+1<len(heads) else '#index')+'">Continue →</a></footer></section>'
  doc+='<section class="index" id="index"><h2>Index of results</h2><input placeholder="Filter by declaration" aria-label="Filter by declaration" id="query"><p>'
  for n in sorted(items):
   assert 'id="proof-'+n+'"' in doc, (name,n)
   doc+=f'<a href="#proof-{n}">{n}</a> '
  state='Lean 4.36.0 checked every named result below. The audit allows only propext, Classical.choice and Quot.sound. The per-declaration record identifies the subset used.' if audit else 'Verification in progress. Run the command below for a fresh result.'
  verify=f'# {title} · Verification\n\n{state}\n\nFrom the Year_2 directory run `lake env python verify.py {name}`. This checks the entire source, queries every declaration and compares the resulting audit with the saved evidence. The physical assumptions and choice of model require a separate scientific assessment.\n\n'
  if audit:
   verify+='| Declaration | Line | Foundational dependencies |\n|---|---:|---|\n'+''.join(f'| [{n}]({name}.lean#L{l}) | {l} | {", ".join(d) or "none"} |\n' for n,l,d in audit['results'])
  write(path/'Verification.md',verify)
  doc+='</p></section><section id="verification"><h2>Verification</h2><p>'+state+'</p><p>Physical assumptions are explicit inputs. Lean checks the stated consequences within each model. Open the record for declaration names, line numbers and foundational dependencies.</p><pre>lake env python verify.py '+name+'</pre><a href="Verification.md">Verification record</a> · <a href="'+name+'.lean">Lean source</a> · <a href="#contents">Contents</a></section>'
  doc+='''<script>
const details=document.querySelectorAll("details"),btn=document.querySelector("#toggle");
function show(v){details.forEach(x=>x.open=v);btn.textContent=(v?"Collapse":"Expand")+" all solutions and proofs"}
btn.onclick=()=>show(!Array.from(details).every(x=>x.open));
document.querySelector("#query").oninput=e=>document.querySelectorAll(".index a").forEach(a=>a.style.display=a.textContent.toLowerCase().includes(e.target.value.toLowerCase())?"":"none");
function jump(){const x=document.getElementById(decodeURIComponent(location.hash.slice(1))); if(x&&x.tagName==="DETAILS")x.open=true}
window.addEventListener("hashchange",jump);jump();
window.addEventListener("beforeprint",()=>show(true));
</script>'''
  write(path/'index.html',html(title,doc,'<a href="../../../index.html">All volumes</a>'))
  write(path/'README.md',md+f'\nRead the scope note before each set of results. For an independent build run `lake build {name}` in [Year 2](../../../). For the Verso edition run `lake build :literateHtml` and select this title.\n')
  print(name,count,'audit',bool(audit),flush=True)
 write(ROOT/'index.html',html('Physics in Lean 4',shelf,'<a href="README.md">Build instructions</a>'))
 write(ROOT/'README.md',root+instructions)
 write(ROOT/'navigation.js','const yearTwoFigures = '+json.dumps(extras,ensure_ascii=False)+';\n'+navigation)
instructions="""
## Read and reproduce

Each source file is a standalone Lean module. Its module comments supply the English text for Verso Literate. No volume imports another. For offline reading open [the bookshelf](index.html) after downloading the directory. The per-book reader includes the figures, chapter links and collapsible worked solutions. The Lean editor and the Verso site provide the formal view.

Run the following in this directory with Elan and Python 3.11 or later. The pinned toolchain is Lean 4.36.0. Mathlib and Verso are pinned in the manifest. The first compilation needs network access for these dependencies.

```sh
lake exe cache get
lake build
lake env python verify.py
lake build :literateHtml
python -m http.server 8000 --directory .lake/build/literate-html
```

Open [the local site](http://localhost:8000/). On a memory-constrained machine build and verify individual libraries in sequence, for example with `lake build Thermodynamics` and `lake env python verify.py Thermodynamics`.

## What the evidence covers

The verification program re-elaborates the source, rejects warnings and unfinished proofs, then runs `#check` and `#print axioms` for each named result. A report includes the normalized source digest, declaration names, line numbers and the actual subset of Lean's standard foundational principles used by each proof. Inspect the verification page inside each book. Physical model assumptions, empirical validity, figure accuracy and agreement between prose and formulas require human review.

After changing a volume, run `lake env python verify.py --record` followed by `python readers.py` to regenerate the reports, offline books and site navigation. Review the evidence changes alongside the source.
"""
navigation="""
document.addEventListener('DOMContentLoaded', () => {
 for(const a of document.querySelectorAll('.module-toc a')){
   const name=a.textContent.trim();
   if(Object.hasOwn(yearTwoFigures,name)){
     const [, , ,title,names]=yearTwoFigures[name];
     a.textContent=title;
     const n=document.createElement('small');
     n.textContent=names.length+' results';a.after(n);
   }
 }
 const book=location.pathname.split('/').find(p=>Object.hasOwn(yearTwoFigures,p));
 const heads=[...document.querySelectorAll('h2,h3')].filter(h=>/^\\d+\\./.test(h.textContent.trim()));
 if(!book||!heads.length)return;
 const [diagram,caption,routes,title,names]=yearTwoFigures[book];
 const panel=document.createElement('div');
 panel.className='year-guide';
 panel.innerHTML=diagram;
 const text=document.createElement('p');
 text.textContent=caption;panel.append(text);
 const here=location.href.split('#')[0];
 heads.forEach((h,i)=>{if(!h.id)h.id='lesson-'+(i+1)});
 for(const [label,chapters] of routes){
   const line=document.createElement('p');line.textContent=label+'  ';
   for(const c of chapters){
     if(!heads[c-1])continue;
     const a=document.createElement('a');a.textContent=c;a.href=here+'#'+heads[c-1].id;
     a.title=heads[c-1].textContent;line.append(a);
   }
   panel.append(line)
 }
 const contents=document.createElement('details');
 const summary=document.createElement('summary');summary.textContent='All chapters';contents.append(summary);
 for(const h of heads){
   const a=document.createElement('a');a.href=here+'#'+h.id;a.textContent=h.textContent;contents.append(a);
 }
 panel.append(contents);
 if(names.length){
   const evidence=document.createElement('details');
   const top=document.createElement('summary');top.textContent='Verification · '+names.length+' named results';evidence.append(top);
   const how=document.createElement('p');how.textContent='From Year_2, run lake env python verify.py '+book+'. Each line identifies the Lean declaration, source line and foundational principles used. Model assumptions are stated in the text.';evidence.append(how);
   for(const [n,number,deps] of names){
     const r=document.createElement('div');r.textContent=number+' · '+n+' · '+(deps.join(', ')||'no axioms');evidence.append(r)
   }
   panel.append(evidence)
 }
 heads[0].before(panel);
});
"""
if __name__=='__main__':
 main()

