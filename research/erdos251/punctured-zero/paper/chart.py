"""Vector illustrations for the missing-label test and the integer scan."""
from pathlib import Path
import csv
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

root = Path(__file__).resolve().parent
ink, gray, teal, red, light, wash = map(HexColor, (
    '#14273B', '#506376', '#006862', '#AE481E', '#CCDCDD', '#EDF6F4'))


def canvas(stem, title, height):
    a=Canvas(str(root/(stem+'.pdf')), pagesize=(460,height),invariant=True)
    a.setTitle(title)
    a.setAuthor('signozian')
    return a


def label(x,y,s,col=gray,size=9,bold=False,align='left'):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    c.setFillColor(col)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,y,s)


def line(x,y,a,b,col,width=.65):
    c.setStrokeColor(col)
    c.setLineWidth(width)
    c.line(x,y,a,b)


def dot(x,y,col,r=3):
    c.setFillColor(col)
    c.circle(x,y,r,stroke=0,fill=1)


def ends(x,y,X,col):
    line(x,y,X,y,col,1.15)
    for u in [x,X]:
        line(u,y-3,u,y+3,col,1.15)


c=canvas('block','Replacing four labels by one',151)
label(8,135,'THE SAME ENTRANCE AND EXIT VALUES',teal,9,True)
xs=[25,62,168,206,244,282,366,408,444]
for y,title in ((100,'Original labels'),(39,'One replacement')):
    line(12,y,450,y,light,1.25)
    for x in [25,62,366,408,444]:
        dot(x,y,ink,3.5)
    label(445,y+13,title,gray,9,False,'right')
for i,x in enumerate(xs[2:6]):
    dot(x,100,teal,4)
    line(x,89,x,74,light,.6)
    label(x,110,'p(i'+('+'+str(i) if i else '')+')',teal,9,True,'center')
dot(117,39,red,5)
label(117,19,'z',red,11,True,'center')
ends(168,72,282,teal)
line(225,72,118,47,teal)
label(115,89,'open gap',gray,9,False,'center')
label(62,110,'p(i-1)',ink,9,False,'center')
ends(62,69,166,gray)
label(278,17,'the order is preserved when p(i-1) < z < p(i)',gray,9,False,'center')
c.showPage()
c.save()

c=canvas('orders','Successful decreases in a synthetic example',183)
with (root.parent/'tests'/'witnesses.csv').open() as f:
    hits={(int(r['odd_denominator']),int(r['length_decrease'])): int(r['finite_hits'])
          for r in csv.DictReader(f)}
label(5,167,'ODD PART',gray,8,True)
label(85,167,'LENGTH DECREASE',gray,8,True)
for j in range(1,25):
    label(71+15.6*j,151,str(j),gray,7.5,False,'center')
for row,d in enumerate((1,3,5,7,9,11,13,17,31,61)):
    y=138-14*row
    label(48,y-2,str(d),ink,8.2,True,'right')
    for j in range(1,25):
        dot(71+15.6*j,y,teal if hits[d,j] else light,3.6 if hits[d,j] else 1.5)
c.showPage()
c.save()

c=canvas('scan','True prime and composite centers',191)
with (root.parent/'tests'/'windows.csv').open() as f:
    data=[r for r in csv.DictReader(f) if int(r['max_omissions'])==0]
import math
def xx(a):return 57+(a-8)*27.5
def yy(t):return 24+31*math.log10(1+t)
label(8,178,'CENTERS PASSING AT MULTIPLIER ONE',teal,9,True)
for i,col,title in [(240,teal,'Prime'),(317,red,'Composite')]:
    line(i,164,i+14,164,col,1.4);dot(i+7,164,col,2.4)
    label(i+20,161,title,ink,8.5)
for t in (0,1,9,99,999,9999):
    y=yy(t)
    label(44,y-3,f'{t:,}',gray,8,False,'right')
    line(49,y,450,y,light)
for i in range(8,23,2):label(xx(i),11,str(i),gray,8,False,'center')
label(252,0.8,'Neighbors on each side',gray,8,False,'center')
for field,col in [('outside_passes',red),('prime_passes_no_drops',teal)]:
    points=[(xx(int(r['left'])), yy(int(r[field]))) for r in data]
    for a,b in zip(points,points[1:]):
        line(*a,*b,col,1.4)
    for a,b in points:
        dot(a,b,col,2.5)
c.showPage()
c.save()
