"""Verified six-prime blocks, drawn to a common scale."""
from pathlib import Path
import json
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).parent
rows = json.loads((root.parent/'tests/examples.json').read_text())['blocks']
c = Canvas(str(root/'boundary.pdf'),pagesize=(462,171),invariant=True)
c.setAuthor('signozian')
c.setTitle('Four blocks of six consecutive primes')
ink,gray,grid,teal,rust=map(HexColor,('#14273B','#516478','#D9E3E8','#006862','#AB4D1E'))


def label(x,y,text,color=gray,size=9,bold=False,center=False):
    c.setFillColor(color)
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    (c.drawCentredString if center else c.drawString)(x,y,text)


def line(x,y,a,b,color,size):
    c.setStrokeColor(color)
    c.setLineWidth(size)
    c.line(x,y,a,b)


def X(i):
    return 54+7.68*i


label(5,157,'Word',ink,10,True)
label(53,157,'Positions relative to the first prime in each block',ink,10,True)
for j in range(0,51,10):
    line(X(j),31,X(j),137,grid,.65)
    label(X(j),140,str(j),center=True)
for h,seq in rows.items():
    y=122-27*int(h)
    label(5,y-4,format(int(h),'02b'),ink,11,True)
    line(X(0),y,X(51),y,grid,.6)
    xx=[X(p-seq[0]) for p in seq]
    line(xx[0],y,xx[3],y,teal,1.7)
    line(xx[3],y,xx[5],y,rust,1.7)
    for j,x in enumerate(xx):
        c.setFillColor(teal if j<3 else (ink if j==3 else rust))
        c.circle(x,y,3.3,fill=1,stroke=0)
    for j in (3,4):
        label((xx[j]+xx[j+1])/2,y+5,str(seq[j+1]-seq[j]),rust,8,True,True)
line(54,13,74,13,teal,2.4)
label(80,10,'Three gaps encoding the word',teal)
line(252,13,272,13,rust,2.4)
label(278,10,'Two gaps divisible by eight',rust)
c.save()
