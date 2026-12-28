"""Rebuild printable books with Chromium and pypdf. Set CHROME for a custom browser path."""
import html, json, re, os, shutil, sys, subprocess
from pathlib import Path
from pypdf import PdfReader

os.chdir(Path(__file__).resolve().parent)
rootdir = Path('.lake/print').resolve()
rootdir.mkdir(exist_ok=True, parents=True)
esc = html.escape
def read(p):
    return p.read_text(encoding='utf8')
def write(p, s):
    p.write_text(s, encoding='utf8', newline='\n')
def figure(k):
    s = read(Path('figures', k+'.svg'))
    caption = re.search('<title>(.*?)</title>', s)[1]
    return '<figure>'+s+'<figcaption>'+caption+'</figcaption></figure>'

def page(n,head,label,body,cls='',anchor=''):
 parts.append(f'<section class="{cls}" id="{anchor or "pg"+str(n)}"><header><b>{head}</b><span>{label}</span></header><div class="content">{body}</div><footer><span>PHYSICS &nbsp; / &nbsp; YEAR FOUR</span><span>{n:02}</span></footer></section>')
def inline(t):
 s=esc(t.replace('\n',' '))
 s=re.sub(r'\x60([^\x60]+)\x60',r'<code>\1</code>',s)
 return re.sub(r'\*\*(.*?)\*\*',r'<b>\1</b>',s)
def prose(t):
 out=[]
 for chunk in re.split(r'(\x60\x60\x60latex.*?\x60\x60\x60)',t,flags=re.S):
    if chunk.startswith('\x60\x60\x60'):
        out.append('<pre class="latex">'+esc(chunk.split('\n',1)[1][:-3].strip())+'</pre>')
    else:
        for para in re.split(r'\n\s*\n',chunk.strip()):
            if para.startswith('## '):out.append('<h2>'+inline(para[3:])+'</h2>')
            elif para.startswith('# '):out.append('<h1>'+inline(para[2:])+'</h1>')
            elif para:out.append('<p>'+inline(para)+'</p>')
 return ''.join(out)
head="""<!doctype html><html lang="en"><meta charset="utf-8"><title>Physics</title><style>
@page{size:A4;margin:0}*{box-sizing:border-box}body{margin:0;color:#152f38;font-family:Cambria,Georgia,'Segoe UI Symbol',serif;print-color-adjust:exact;-webkit-print-color-adjust:exact}
section{width:210mm;height:296.7mm;position:relative;padding:23mm 19mm 19mm;break-after:page}section:last-child{break-after:auto}
header,footer,.eyebrow{font:700 9pt 'Segoe UI',sans-serif;letter-spacing:.08em;text-transform:uppercase;color:#176662}header,footer{position:absolute;left:19mm;right:19mm;display:flex;justify-content:space-between}
header{top:11.5mm;border-bottom:1.2pt solid #1c6765;padding-bottom:2.4mm}footer{bottom:10mm;border-top:.55pt solid #97b2af;padding-top:2mm}footer span:last-child{color:#985823}
h1{font:normal 2em/1.08 Georgia,serif;letter-spacing:-.035em;margin:0 0 .52em}h2{font:650 1.1em/1.14 'Segoe UI',sans-serif;margin:1em 0 .34em;color:#156560}
p{line-height:1.34;margin:0 0 .61em}p b{color:#0e5857}code,pre{font-family:Consolas,'Segoe UI Symbol',monospace}code{font-size:.92em;color:#123c4e}pre{white-space:pre-wrap;overflow-wrap:anywhere;line-height:1.22;margin:0;color:#213844}pre b{color:#006369}pre.latex{font-size:.87em;background:#ecf3f1;padding:10px;line-height:1.12}
.toc{display:grid;grid-template-columns:2.3em auto 2.2em;align-items:center;border-bottom:.5pt solid #d1dfdb;color:inherit;text-decoration:none;padding:.29em 0}.toc b{font:600 .86em 'Segoe UI';color:#98612c}.toc b:last-child{text-align:right}
.example h2:first-child{margin-top:0}.cover{padding-top:20mm}.cover h1{font-size:4.6em;margin-top:9mm}.cover h2{font:normal 1.78em Georgia}.cover p.muted{color:#4e646d;width:86%}.front{background:#f6f5ef}figure{margin:8mm 0 0;padding:12px 18px;background:#eef4f1}figure svg{width:100%;max-height:44mm}figcaption{font:normal .8em/1.36 'Segoe UI';color:#23464b;margin-top:5px}
</style>"""
tail="""<script>
function resize(){for(const a of document.querySelectorAll('.content')){
const p=a.parentNode,b=p.querySelector('footer');let f=p.classList.contains('source')?11.15:12.4;
do{a.style.fontSize=f+'pt';f-=.1}while((a.getBoundingClientRect().bottom>b.getBoundingClientRect().top-12||a.scrollWidth>a.clientWidth+2)&&f>6)
}}
resize();document.fonts.ready.then(resize);window.onbeforeprint=resize
</script></html>"""
def fmt(s):
    s=s.strip()
    return re.sub(r'\b(theorem|import|namespace|end|def|by|lemma|abbrev|structure|where|inductive)\b',r'<b>\1</b>',esc(s))
def lean(s):
    return re.sub(r'\n{3,}','\n\n',re.sub(r'(?m)^(?:end|namespace) YearFour\..*','',re.sub(r'/-!.*?-/','',s,flags=re.S))).strip()
def paint(D,x,index,sem):
    global parts
    parts=[]
    f=D/x['source']
    out=f.with_suffix('.pdf')
    k=f.stem
    s=read(f)
    title=x['title']
    printed=[]
    matches=list(re.finditer(r'(?m)^# (.+)$',s))
    def show(n,body,name,cls='',anchor=''):
        page(n,esc(title),name,body,cls,anchor)
    for j,m in enumerate(matches,1):
        frag='/-!\n'+s[m.start():(matches[j].start() if j<len(matches) else len(s))]
        if frag.count('/-!')>frag.count('-/'):frag+='-/'
        txt='\n\n'.join(w.strip() for w in re.findall(r'/-!(.*?)-/',frag,re.S)).strip()
        # Separate the problem set from the development while preserving code order.
        h=re.search(r'(?m)^## Exercise ',txt)
        assert h,(k,j)
        start=h.start()
        if k=='Typesetting' and j==1:start=txt.index('## Budgeting the line')
        p1,p2=txt[:start],txt[start:]
        subtitle=re.sub(r'^\d+ · ','',m[1])
        p1=p1.replace(m[1],subtitle,1)
        c=lean(frag)
        if j==1 and k!='Primer':
            c='import Std\n\nnamespace YearFour.'+k+'\n\n'+c+'\n\nend YearFour.'+k
        names=re.findall(r'(?m)^## Exercise (\d+)(?:\. | — | · )(.+)',p2)
        assert names,(k,j)
        printed.append((subtitle,p1,p2,c,names))
    toc=[];problems=[];n=3
    for j,(st,p1,p2,c,ex) in enumerate(printed,1):
        toc.append(f'<a class="toc" href="#c{j}"><b>{j:02}</b><span>{inline(st)}</span><b>{n}</b></a>')
        workshop=st.startswith('Workshop')
        for ix,(num,txt) in enumerate(ex):
            tag=f'e{j}_{ix}' if workshop else f'e{j}'
            problems.append(f'<a class="toc" href="#{tag}"><b>{int(num):02}</b><span>{inline(txt)}</span><b>{n+1+(ix if workshop else 0)}</b></a>')
        n+=len(ex)+1 if workshop else (3 if j==1 and k!='Primer' else 2)
    start=x.get('starting_point','Numbers carry meaning through the model. We start by choosing their domain and end with an argument that works for any number of steps.')
    illustration = '' if k=='Primer' else figure(k)
    show(1,f'''<div class="kicker">PHYSICS &ensp;/&ensp; {'VOLUME '+str(index).zfill(2) if index else 'SHARED PRIMER'}</div>
        <h1>{esc(title)}</h1><p class="intro">{esc(x['question'])}</p>
        <h2>Starting point</h2><p>{esc(start)}</p>
        <h2>Contents</h2>{''.join(toc)}''',f'YEAR FOUR &nbsp; / &nbsp; SEMESTER {sem}','front')
    show(2,'<h1>Problem guide</h1><p>Begin with a prediction. Make the units explicit and test a limiting case. Use the hint if you get stuck, then compare the solution with your own reasoning.</p>'+''.join(problems)+illustration+'''<h2>Reading a proof</h2><p><code>Nat</code> counts, <code>Int</code> permits negative integers and <code>Rat</code> denotes exact fractions. Read <code>∀</code> as “for every” and <code>∧</code> as “and”. The statement after the final colon follows from the preceding assumptions. Lean checks the proof that follows <code>:=</code>. Each scope note distinguishes those mathematical claims from modelling assumptions and physical interpretation.</p>''','PRACTICE &nbsp; / &nbsp; LEAN 4')
    n=3
    for j,(st,p1,p2,c,ex) in enumerate(printed,1):
        def box(c):
            if not c:return ''
            return '<div class="lean"><div class="lang">LEAN 4 &ensp; / &ensp; '+k+'.lean</div><pre>'+fmt(c)+'</pre></div>'
        if st.startswith('Workshop'):
            frag='/-!\n'+s[matches[j-1].start():]
            ptrs=list(re.finditer(r'(?m)^## Exercise ',frag))
            scope=frag.index('## Scope')
            first=lean(frag[:ptrs[0].start()]+'-/')
            ctxt='<h2>Workshop problems</h2>'+''.join(problems[-len(ex):])
            intro=prose(p1)+box(first)+ctxt+prose(p2[p2.index('## Scope'):])
            show(n,intro,f'CHAPTER {j:02} &nbsp; / &nbsp; WORKSHOP','lesson',f'c{j}')
            n+=1
            assert len(ex)==len(ptrs)
            for ix,pt in enumerate(ptrs):
                seg='/-!\n'+frag[pt.start():(ptrs[ix+1].start() if ix+1<len(ex) else scope)]+'-/'
                pr='\n\n'.join(v.strip() for v in re.findall(r'/-!(.*?)-/',seg,re.S))
                show(n,prose(pr)+box(lean(seg)),f'WORKSHOP &nbsp; / &nbsp; {ix+1} OF {len(ex)}','example',f'e{j}_{ix}')
                n+=1
            continue
        separate=(j==1 and k!='Primer')
        if not separate:
            # Place formal theory with its argument and the rest with its solution.
            xfrag='/-!\n'+s[matches[j-1].start():(matches[j].start() if j<len(matches) else len(s))]
            a=xfrag.index('## Exercise ')
            code1=lean(xfrag[:a]+'-/')
            assert c.startswith(code1),(k,j,c[:100],code1[:100])
            code2=c[len(code1):].strip()
            # Split at the most balanced declaration boundary.
            if not code1 or not code2:
                cut=re.search('(?m)^(?:theorem|lemma) ',c[1:])
                if cut:code1,code2=c[:cut.start()+1].strip(),c[cut.start()+1:].strip()
        show(n,prose(p1)+('' if separate else box(code1)),f'CHAPTER {j:02} &nbsp; / &nbsp; ARGUMENT','lesson',f'c{j}')
        show(n+1,prose(p2)+('' if separate else box(code2)),f'CHAPTER {j:02} &nbsp; / &nbsp; PRACTICE','example',f'e{j}')
        if separate:
            show(n+2,'<pre>'+fmt(c)+'</pre>',f'LEAN 4 &nbsp; / &nbsp; {k}.lean','source')
        n+=3 if separate else 2
    style="""<style>
    .front{background:#f5f5ed}.front .kicker,.lang{font:700 .72em 'Segoe UI';color:#995526;letter-spacing:.12em;margin:1.5em 0 1em}
    .front h1{font-size:2.85em;line-height:1.06;margin:.46em 0 .38em;color:#103640}
    .front h2{margin-top:1.35em}.intro{font-size:1.22em;color:#18625e}.front .toc{padding:.39em 0}
    .lean{margin-top:1.5em;background:#edf4f1;border-top:1pt solid #508982;padding:.85em 1em}
    .lean .lang{margin:0 0 .72em;font-size:.66em}.lean pre{font-size:.86em;line-height:1.33}
    pre{tab-size:2}.example h2{margin-top:.86em}figure{margin-top:1.25em}code,pre{font-family:Consolas,'Cambria Math','Segoe UI Symbol',monospace}p{line-height:1.39}h1{color:#133841}
    </style>"""
    path=rootdir/(k+'.html')
    write(path,re.sub(r'<title>.+?</title>','<title>'+esc(title)+'</title>',head)+style+''.join(parts)+tail.replace('11.15:12.4','11.3:13.35'))
    if '--html' in sys.argv:return
    chrome = (os.environ.get('CHROME') or shutil.which('chromium') or
              shutil.which('google-chrome') or shutil.which('chrome') or
              'C:/Program Files/Google/Chrome/Application/chrome.exe')
    temp=rootdir/('preview'+str(sem))
    r=subprocess.run([chrome,'--headless','--disable-gpu','--disable-extensions','--no-first-run','--no-default-browser-check','--disable-background-networking','--no-pdf-header-footer','--virtual-time-budget=1200','--user-data-dir='+str(temp),'--print-to-pdf='+str(out.resolve()),path.as_uri()],creationflags=getattr(subprocess,'CREATE_NO_WINDOW',0),stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=90)
    if r.returncode:raise ValueError(r.stdout[-500:])
    pdf=PdfReader(out)
    assert len(pdf.pages)==n-1,(out,n,len(pdf.pages))
    print(k,n-1,out.stat().st_size,flush=True)

if __name__ == '__main__':
    requested = {v for v in sys.argv[1:] if v != '--html'}
    for j, x in enumerate(json.loads(read(Path('library.json')))):
        if requested and Path(x['source']).stem not in requested:
            continue
        paint(Path('.'), x, j + (11 if j else 0), 2)
