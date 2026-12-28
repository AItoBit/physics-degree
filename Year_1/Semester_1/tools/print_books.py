"""Generate the print edition from the literate Lean modules with ReportLab."""
import os,sys,math,re,html,textwrap
from pathlib import Path
from reportlab.pdfgen import canvas
from reportlab.pdfbase import pdfmetrics as metrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib import colors
from reportlab.lib.styles import ParagraphStyle
from reportlab.platypus import Paragraph
from catalog import ROOT,BOOKS,parse

F=Path(os.environ['BOOK_FONTS'])
for face,file in zip('Body Strong Label Bold Mono'.split(),['SourceSerif4-Regular','SourceSerif4-Semibold','SourceSans3-Regular','SourceSans3-Semibold','JuliaMono-Regular']):
    metrics.registerFont(TTFont(face,str(F/(file+'.ttf'))))
W,H=612,848
M=48
B=W-2*M
ink='#14293B'
grey='#465B69'
warm='#F7F5F0'
paper='#FFFFFF'
mist='#EDF2F4'
gold='#EFAD59'
missing=set()
def rich(s,font):
    q=''
    for x in s:
        if ord(x) in metrics.getFont(font).face.charWidths: q+=html.escape(x)
        elif ord(x) in metrics.getFont('Mono').face.charWidths:q+='<font name="Mono">'+html.escape(x)+'</font>'
        else: missing.add(x);q+='?'
    return q
def text(x,y,s,size=11,font='Label',fill=ink,align='left',limit=None):
    s=str(s)
    if limit:size=min(size,limit*size/max(metrics.stringWidth(s,font,size),.1))
    c.setFillColor(colors.HexColor(fill));c.setFont(font,size)
    getattr(c,{'left':'drawString','right':'drawRightString','center':'drawCentredString'}[align])(x,y,s)
def line(x,y,u,v,col=grey,w=.7):
    c.setLineWidth(w);c.setStrokeColor(colors.HexColor(col));c.line(x,y,u,v)
def box(x,y,w,h,col):
    c.setFillColor(colors.HexColor(col));c.rect(x,y,w,h,fill=1,stroke=0)
def para(s,y,size=11.6,font='Body',col=ink,x=M,width=B,draw=True,lead=1.33):
    p=Paragraph(rich(' '.join(s.split()),font),ParagraphStyle('p',fontName=font,fontSize=size,leading=size*lead,textColor=colors.HexColor(col),splitLongWords=True,spaceAfter=0))
    h=p.wrap(width,H)[1]
    if draw:p.drawOn(c,x,y-h)
    return y-h
def link(dest,x,y,w,h):
    c.linkRect('',dest,(x,y,x+w,y+h),relative=0,thickness=0)
def head(label,dest):
    c.bookmarkPage(dest)
    text(M,H-34,title,11,'Bold',accent);text(W-M,H-34,label.upper(),9,'Bold',grey,'right',B*.58)
    line(M,H-44,W-M,H-44,'#CBD6D8')
def foot(scope=None):
    if scope:
        text(M,79,'SCOPE',8.7,'Bold',accent)
        y=para(scope,88,9.4,'Label',grey,M+43,B-43)
        assert y>=41,(key,scope,y)
    line(M,36,W-M,36,'#CBD6D8')
    text(M,19,'CONTENTS',8.8,'Bold',grey);link('toc',M,12,64,20)
    text(M+82,19,'VERIFICATION',8.8,'Bold',grey);link('verify',M+82,12,76,20)
    text(W-M,18,str(c.getPageNumber()).zfill(2),11,'Bold',accent,'right')
    c.showPage()
def cover():
    c.bookmarkPage('cover')
    box(0,0,W,H,warm)
    box(0,H-18,W,18,accent)
    text(M,775,'PHYSICS DEGREE     /     YEAR 1     +     SEMESTER 1',11,'Bold',accent)
    text(W-M,775,'VOL.  '+vol,11,'Bold',accent,'right')
    line(M,756,W-M,756,accent,1.1)
    text(M,645,title,48,'Strong',ink,limit=B)
    text(M,604,subtitle,22,'Label',grey,limit=B)
    c.saveState()
    clip=c.beginPath();clip.rect(0,167,W,366);c.clipPath(clip,stroke=0)
    box(0,167,W,366,accent)
    for j in range(40):
        p=c.beginPath()
        for i in range(-1,165):
            u=i/160;v=j/39;angle=float(vol)*.6
            y=350+(v-.5)*270+92*math.sin(5.2*u+2.3*v+angle)+30*math.cos(10*u-3*v+.5*angle)
            (p.moveTo if i==-1 else p.lineTo)(u*W,y)
        c.setStrokeColor(colors.HexColor(gold if j in (8,9,30) else '#D9F1EE'))
        c.setLineWidth(1.9 if j in (8,9,30) else .5)
        c.drawPath(p)
    c.restoreState()
    text(M,109,'ENGLISH EDITION     /     LEAN 4',11,'Bold',accent)
    text(M,72,f'{len(chapters)} chapters     ·     {count} formal results     ·     {exercises} solved problems',16,'Body',ink)
    c.showPage()

def diagram():
    base=444
    box(M,base,B,238,warm)
    x0=M+48;y0=base+34;w=B-78;h=170
    ranges={
     'Differential':(0,2.5,0,6.25,'x','height'),
     'Integral':(0,1,0,1,'time','rate'),
     'RealAnalysis':(0,7,0,1.125,'index','sum'),
     'Laws':(0,3,0,9,'time (s)','position (m)'),
     'Mechanics':(-6,6,-6,6,'angular frequency × position','velocity'),
     'Models':(-3,3,-9,0,'velocity','energy rate'),
     'Cpp':(252,256,0,255,'input','output'),
     'Python':(0,8,0,480,'minutes','seconds'),
     'C':(0,3,0,6,'time (s)','speed (m/s)'),
     'Chemistry':(0,10,0,4,'available A','extent'),
     'LinearAlgebra':(-1,4,-2,4,'x','y')}
    a,b,d,e,xlab,ylab=ranges[key]
    if key=='Mechanics':w=h;x0=(W-w)/2
    X=lambda v: x0+(v-a)*w/(b-a)
    Y=lambda v: y0+(v-d)*h/(e-d)
    def point(x,y,label='',dx=6,dy=5):
        c.setFillColor(colors.HexColor(accent));c.circle(X(x),Y(y),3.7,fill=1,stroke=0)
        if label:text(X(x)+dx,Y(y)+dy,label,10.4,'Bold',ink)
    def plot(fn,start=a,end=b,color=None):
        p=c.beginPath()
        for j in range(151):
            x=start+j*(end-start)/150
            (p.lineTo if j else p.moveTo)(X(x),Y(fn(x)))
        c.setStrokeColor(colors.HexColor(color or accent));c.setLineWidth(1.9);c.drawPath(p)
    if key=='RealAnalysis':box(x0,Y(.875),w,h/4,'#DCE9DF')
    if key=='Integral':
        for j in range(4):
            box(X(j/4),y0,w/4,Y(j/4)-y0,'#C8DAE8')
            line(X(j/4),Y(j/4),X((j+1)/4),Y(j/4),grey)
            line(X(j/4),y0,X(j/4),Y(j/4),grey)
            text(X(j/4),y0-14,f'{j/4:g}',9,'Label',grey,'center')
    for i in range(5):
        y=d+(e-d)*i/4
        line(x0,Y(y),x0+w,Y(y),'#C3CED0',.35)
    line(x0,Y(0),x0+w,Y(0),grey)
    line(X(max(a,0)),y0,X(max(a,0)),y0+h,grey)
    text(x0,y0+h+13,ylab,10,'Bold',grey)
    text(x0+w-(27 if key=='C' else 0),y0-20,xlab,10,'Bold',grey,'right')
    if key=='Differential':
        plot(lambda x:x*x);plot(lambda x:2*x-1,.5,2.5,grey);plot(lambda x:3*x-2,1,2,gold)
        point(1,1,'(1, 1)',-30,12);point(2,4,'(2, 4)',-28,12)
        text(X(2.04),Y(2.9),'tangent',10,'Bold',grey)
    if key=='Integral':plot(lambda x:x);point(1,1,'(1, 1)',-42,7)
    if key=='RealAnalysis':
        line(x0,Y(1),x0+w,Y(1),accent,1)
        for j in range(8):point(j,1-2**-j,str(j),-3,-16)
        text(x0-14,Y(1)-3,'1',10)
    if key=='Laws':
        plot(lambda x:x*x)
        for j in range(4):point(j,j*j,f'({j}, {j*j})',-32 if j else 5,8)
    if key=='Mechanics':
        c.setStrokeColor(colors.HexColor(accent));c.setLineWidth(1.8);c.circle(X(0),Y(0),5*w/12)
        line(X(3),Y(-4),X(3),Y(4),gold,1.4)
        point(3,4,'(3, 4)');point(3,-4,'(3, -4)',6,-12)
    if key=='Models':
        plot(lambda x:-x*x)
        for j in (-2,0,2):point(j,-j*j,f'({j}, {-j*j})')
    if key=='Cpp':
        for j in range(252,257):
            y=(j+1)%256
            if j>252:line(X(j-1),Y(j%256),X(j),Y(y),accent,1.3)
            point(j,y,f'{j} to {y}',-45 if j==256 else 3,-16 if j<255 else (12 if j==255 else 26))
    if key=='Python':
        for j in range(9):point(j,60*j,'(7, 420)' if j==7 else '',-45,9)
        text(x0-18,y0,'0',10)
    if key=='C':
        for j in range(3):
            line(X(j+1),y0,X(j+1),Y(2*(j+1)),grey)
            text(X(j+.5),Y(j+.5),str(2*j+1)+' m',11,'Bold',ink,'center')
            text(X(j),y0-14,str(j),10)
        plot(lambda x:2*x)
        text(X(3),y0-12,'3',10,'Label',grey,'center')
        for j in range(4):
            point(j,2*j)
            text(x0-8,Y(2*j)-3,str(2*j),9,'Label',grey,'right')
    if key=='Chemistry':
        plot(lambda x:min(x/2,3));point(6,3,'(6, 3)',-16,8)
        text(X(2.1),Y(1.7),'A limits',11,'Bold',grey);text(X(7.2),Y(2.6),'B limits',11,'Bold',grey)
    if key=='LinearAlgebra':
        plot(lambda x:3-x);plot(lambda x:x-1,color='#BD682D')
        point(2,1,'(2, 1)',-12,15)
        text(X(-.6),Y(2.85),'x + y = 3',10,'Bold',accent)
        text(X(2.96),Y(2.65),'x - y = 1',10,'Bold','#A44B1D')

def guides():
    head('Study guide','guide')
    c.addOutlineEntry('Reading routes','guide',0)
    text(M,H-98,fig,26,'Strong',ink,limit=B)
    diagram()
    y=para(caption,425,12.2)-24
    text(M,y,'Reading routes',18,'Strong',ink);y-=15
    for name,route,how in routes:
        text(M,y-13,name,12,'Bold',accent)
        z=W-M
        for num in reversed(route):
            text(z,y-13,f'{num:02}',10,'Bold',accent,'right')
            link('ch'+str(num),z-17,y-18,21,16);z-=23
        y=para(how,y-19,10.7,'Label',grey)-13
    assert y>39,(key,y)
    foot()
def contents(pages):
    head('Contents','toc')
    c.addOutlineEntry('Contents','toc',0)
    text(M,H-102,'Contents',32,'Strong')
    def row(y,n,label,dest,page):
        text(M,y,n,10,'Bold',accent)
        text(M+38,y,label,13,'Body',ink,limit=B-74)
        text(W-M,y,page,11,'Bold',accent,'right')
        link(dest,M,y-6,B,19)
    height=min(32,566/(len(chapters)+1))
    y=H-147
    row(y,'','Reading routes and figure','guide',3)
    for j,ch in enumerate(chapters,1):
        y-=height
        row(y,f'{j:02}',ch['title'],'ch'+str(j),pages[j-1])
    row(y-height,'','Verification and result index','verify',pages[-1])
    para('Select a title to open the chapter. Try each problem before uncovering the solution. The short name beside each result locates its proof in the Lean source.',101,10.6,'Label',grey)
    foot()
def codebox(code,y,draw,k,label='LEAN 4'):
    if not code:return y
    lines=code.splitlines()
    fs=min(9.25*k,(B-27)/(max(len(l) for l in lines)*.6))
    if fs<7.5:
        lines=[t for l in lines for t in textwrap.wrap(l,104,replace_whitespace=False,subsequent_indent='    ',break_long_words=False) or ['']]
        fs=min(8.15,(B-27)/(max(len(l) for l in lines)*.6))
    height=fs*1.37*len(lines)+33
    if draw:
        box(M,y-height,B,height,mist)
        box(M,y-height,2,height,accent)
        text(M+12,y-13,label,8.1,'Bold',accent)
        for j,l in enumerate(lines):
            text(M+12,y-26-j*fs*1.37,l,fs,'Mono',ink,limit=B-24)
            missing.update(q for q in l if ord(q) not in metrics.getFont('Mono').face.charWidths)
    return y-height-12
def part(obj,y,k,draw):
    if 'intro' in obj:
        for i,p in enumerate(re.split(r'(\x60\x60\x60[\s\S]*?\x60\x60\x60)',obj['intro'])):
            if i%2:
                lang,body=p[3:-3].split('\n',1)
                y=codebox(body.rstrip(),y,draw,k,{'cpp':'C++17','python':'PYTHON 3','c':'C17'}.get(lang,'PROGRAM'))
            else:
                for t in re.split(r'\n\s*\n',p.strip()):
                    if t:y=para(t,y,12*k,draw=draw)-10
        return codebox(obj['code'],y,draw,k,'LEAN MODEL')-3
    if draw:
        line(M,y,W-M,y,'#C3CED0')
        text(M,y-18,obj['kind'].upper()+'   '+obj['id'],10.3,'Bold',accent)
        text(W-M,y-18,obj['name'],8.8,'Mono',grey,'right',B-135)
    y-=26
    for p in re.split(r'\n\s*\n',obj['text']):
        match=re.match(r'\*\*(.*?)\*\*\s*([\s\S]*)',p)
        if match:
            label,p=match.groups()
            if draw:text(M,y-10,label,10.5*k,'Bold',accent)
            y=para(p,y,11.45*k,x=M+53,width=B-53,draw=draw)-8
        else:y=para(p,y,11.8*k,'Strong',draw=draw)-8
    return codebox(obj['code'],y,draw,k)-3
def pagePlan(ch):
    from itertools import combinations
    parts=[ch]+ch['items']
    for np in (2,3,4):
        for k in (1.04,1,.96,.92,.88):
            plans=[]
            for breaks in combinations(range(1,len(parts)),np-1):
                edges=[0,*breaks,len(parts)];areas=[];plan=[]
                for i in range(np):
                    seq=parts[edges[i]:edges[i+1]]
                    y=729 if i==0 else 771
                    for p in seq:y=part(p,y,k,False)
                    areas.append(y);plan.append(seq)
                if min(areas)>85: plans.append((sum(y**2 for y in areas),plan))
            if plans:return min(plans,key=lambda t:t[0])[1],k
    raise ValueError('Overflow '+ch['title'])
def bodyPage(ch,j,i,seq,k):
    dest='ch'+str(j)+('-'+str(i) if i else '')
    head(f'{j:02}   /   '+ch['title'],dest)
    if not i:
        c.addOutlineEntry(f'{j:02}   '+ch['title'],dest,0)
        text(M,752,f'{j:02}',21,'Bold',accent)
        text(M+41,752,ch['title'],25,'Strong',ink,limit=B-42)
        y=729
    else:
        text(M,786,'CONTINUED     /     '+ch['title'].upper(),9,'Bold',accent,limit=B)
        y=771
    for obj in seq:
        if 'id' in obj:
            c.bookmarkHorizontalAbsolute(obj['name'],y+45)
            obj['page']=c.getPageNumber()
        y=part(obj,y,k,True)
    assert y>85
    foot(ch['scope'])
def index():
    items=[i for ch in chapters for i in ch['items']]
    # Keep each chapter together and balance the last two or three index pages.
    # Reserve space for the verification instructions on the first page.
    from itertools import combinations
    cuts=[sum(len(ch['items']) for ch in chapters[:i]) for i in range(1,len(chapters))]
    def segments(c):
        edges=(0,)+c+(count,)
        return list(zip(edges,edges[1:]))
    def cost(c):
        sizes=[b-a for a,b in segments(c)]
        return max(sizes)>29, sum((n-count/len(sizes))**2 for n in sizes), sizes[0]
    split=min(combinations(cuts,(count-1)//29),key=cost)
    assert not cost(split)[0]
    for start,stop in segments(split):
        head('Result index', 'verify' if not start else 'verify'+str(start))
        if not start:c.addOutlineEntry('Verification and result index','verify',0)
        text(M,754,'Verification' if not start else 'Result index',26,'Strong')
        if not start:
            t=f'{count} named results in {file.parent.name}.{key}. The source pairs each statement with an English argument and a Lean proof. To check it, run the following commands from the semester directory.'
            y=para(t,739,10.8)
            text(M,y-12,'lake build '+file.parent.name+'.'+key,9.2,'Mono',accent)
            text(M,y-27,'lake env python verify.py '+key,9.2,'Mono',accent)
            t='Lean checks deductions from the stated hypotheses. The audit rejects unfinished proofs and dependencies outside the standard axioms. It does not validate experimental assumptions or certify a translation from another language.'
            y=para(t,y-37,9.7,'Label',grey)-15
        else:y=711
        for x,t in [(M,'ID'),(M+54,'KIND'),(M+146,'DECLARATION'),(W-M-22,'PAGE')]:text(x,y,t,8.8,'Bold',accent)
        y-=7
        step=min(21.5,(y-53)/(stop-start))
        for obj in items[start:stop]:
            line(M,y,W-M,y,'#D5DDE3',.42)
            y-=step;yy=y+step*.29
            text(M,yy,obj['id'],9.7,'Label',grey)
            text(M+54,yy,obj['kind'],10,'Label',ink)
            text(M+146,yy,obj['name'],8.8,'Mono',ink,limit=B-182)
            text(W-M,yy,obj['page'],10,'Bold',accent,'right')
            link(obj['name'],M,y,B,step)
        foot()
def render(name):
    global key,vol,title,subtitle,accent,fig,caption,routes,c,file,chapters,count,exercises
    key=name
    vol,title,subtitle,color,fig,caption,routes=BOOKS[key]
    accent='#'+color
    file,chapters=parse(key)
    dst=file.parents[1]/(key+'.pdf')
    c=canvas.Canvas(str(dst),pagesize=(W,H),pageCompression=1,invariant=1)
    c.setTitle(title+' | '+subtitle);c.setAuthor('Physics Degree')
    c.setSubject('Year 1, Semester 1 • English edition with Lean 4')
    count=sum(len(ch['items']) for ch in chapters)
    exercises=sum(obj['kind'] in ['Exercise','Workshop'] for ch in chapters for obj in ch['items'])
    plans=[];pages=[4]
    for j,ch in enumerate(chapters,1):
        for r,obj in enumerate(ch['items'],1):obj['id']=f'{j:02}.{r}'
        seq,k=pagePlan(ch);plans.append((seq,k));pages.append(pages[-1]+len(seq))
    cover();contents(pages);guides()
    for j,(ch,(plan,k)) in enumerate(zip(chapters,plans),1):
        for i,seq in enumerate(plan):bodyPage(ch,j,i,seq,k)
    index()
    print(key,count,'results',exercises,'problems',c.getPageNumber()-1,'pages',flush=True)
    c.save()
if __name__ == '__main__':
    for name in sys.argv[1:] or BOOKS:render(name)
    if missing:raise ValueError(f'Unmapped characters {missing}')
