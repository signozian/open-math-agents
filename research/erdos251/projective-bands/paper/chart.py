"""Reproduce the vector figures from theorems and integer tables."""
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



def rect(x,y,w,h,col):
    c.setFillColor(col)
    c.rect(x,y,w,h,fill=1,stroke=0)


def save():
    c.showPage()
    c.save()


from math import log2

c=canvas('measurements','Uniform counts from consecutive prime prefixes',128)
rect(0,0,460,128,wash)
label(14,106,'UNIFORM FINITE COMPARISON',teal,8.5,True)
label(14,86,'Every interval of the stated length, every center, either parity',ink,11)
line(14,71,446,71,light)
for x,a,b in [(14,'16,777,153','tested lengths'),(157,'1 / 67,108,864','relative error bound'),(334,'45','new Lean modules')]:
    if x>14:line(x-14,16,x-14,58,light)
    label(x,40,a,ink,18,True)
    label(x,19,b,gray)
save()

c=canvas('geometry','Four approximations determine one relation',138)
label(1,121,'A short run of exact cross ratios',ink,11,True)
for i in range(7):
    x=27+i*67
    label(x,99,'n' if i==0 else 'n + '+str(i),ink,9,False,'center')
    line(x,30,x,92,light)
for k in range(4):
    y=81-15*k
    line(27+k*67,y,27+(k+3)*67,y,teal,1.35)
    for j in range(4):dot(27+(k+j)*67,y,red if j in (0,3) else teal,3)
label(1,10,'Each new row shares three points with the preceding row.',gray,9)
save()

c=canvas('rates','Comparison of observed upper error bounds',189)
label(1,171,'Certified reciprocal error floors, in bits',ink,11,True)
for i in [25,30,35,40,45,50]:
    y=31+4.9*(i-25)
    line(32,y,455,y,light)
    label(22,y-3,str(i),gray,8.5,False,'right')
line(32,35.9,455,35.9,red,1.0)
with (root.parent/'tests'/'arcs.csv').open() as f:
    records=list(csv.reader(f))[1:]
    arcs=[tuple(map(int,r)) for r in records]
with (root.parent/'tests'/'bases.csv').open() as f:
    records=list(csv.reader(f))[1:]
    bases=[tuple(map(int,r)) for r in records]
for j,(n,h,_,a,_) in enumerate(bases):
    if n<=2**14:
        floor=min(q**4//(16*k) for t,q,k in arcs if n//2<t<=n)
    else:
        v=1000000*bases[j-1][1]
        floor=v*v//(5*a*v+4*a*a)
    x=44+22*j
    y=31+4.9*(log2(floor)-25)
    line(x,31,x,y,teal if n<=2**14 else ink,1.5)
    dot(x,y,teal if n<=2**14 else ink,3)
    if j%2==0:label(x,15,str(j+6),gray,9,False,'center')
label(454,1,'Binary logarithm of the last index in the group',gray,8,False,'right')
label(450,158,'26-bit threshold',red,8.3,False,'right')
save()
