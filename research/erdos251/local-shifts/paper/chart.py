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

import math


c=canvas('rates','A threshold at the original prime series',158)
c.setFillColor(wash)
c.roundRect(16,28,164,103,5,fill=1,stroke=0)
label(28,112,'BELOW  ONE',teal,9,True)
label(28,88,'No small shifts',ink,13,True)
label(28,73,'at almost every start',ink,10)
label(28,43,'Unconditional',gray,9)
line(21,25,434,25,gray)
line(186,25,186,143,gray)
c.setDash(2,2)
line(351,25,351,125,light)
line(186,125,351,125,light)
c.setDash()
line(186,25,379.05,142,teal,2.4)
c.setFillColorRGB(1,1,1)
c.setStrokeColor(teal)
c.circle(186,25,3.7,fill=1,stroke=1)
dot(351,125,teal,3.5)
label(201,140,'Log count / s',gray,9,True)
label(193,118,'1',gray,9)
label(296,109,'Rate = budget / s - 1',teal,9,True,'right')
label(417,55,'If the full sum is rational',ink,10,True,'right')
label(417,41,'Shifts from 1 through s',gray,9,False,'right')
for x,v in [(21,'0'),(186,'1'),(351,'2')]:
    line(x,21,x,25,gray)
    label(x,8,v,ink,9,True,'center')
label(267,7,'Budget / s',gray,9,True,'center')
c.showPage();c.save()

c=canvas('prediction','The first deletion and its suffix',126)
label(8,110,'ORIGINAL',ink,9,True)
label(8,53,'EDITED',ink,9,True)
for y in [87,31]:
    for x in range(13):
        if y==31 and x in (4,7,9):continue
        x0=18+33*x
        fill=wash if x<4 else (teal if x<11 else light)
        c.setFillColor(fill)
        c.roundRect(x0,y-11,27,22,3,fill=1,stroke=0)
        label(x0+13.5,y-3,'?' if x==4 else str(x),ink if x<4 or x>=11 else HexColor('#FFFFFF'),9,True,'center')
for i in (4,7,9):
    x=18+33*i
    line(x+7,25,x+20,37,red,1.4)
    line(x+7,37,x+20,25,red,1.4)
label(165,110,'First omission',red,9,True,'center')
label(282,110,'Suffix',teal,9,True,'center')
label(412,110,'Guard',gray,9,True,'center')
line(361,59,167,59,teal,1.25)
line(167,59,173,63,teal,1.25)
line(167,59,173,55,teal,1.25)
label(267,63,'Read from right to left',teal,8.5,True,'center')
label(83,6,'Compulsory prefix',gray,8.5,False,'center')
label(280,6,'One suffix mask and shift predict the missing label',ink,8.5,True,'center')
c.showPage();c.save()

with (root.parent/'tests/billion.csv').open() as f:
    rows=list(csv.DictReader(f))[1:]
v=[64-math.log2(int(r['minimum_units'])-2) for r in rows]
c=canvas('remote','The closest phase in each group of ten million',155)
label(42,142,'Agreement in bits',ink,10,True)
label(438,142,'Each point covers ten million shifts',gray,8.5,False,'right')
def at(i):return 43+(i+.5)*3.93
def high(y):return 26+8.8*(y-20)
for tick in (20,24,28,32):
    y=high(tick)
    line(43,y,436,y,light)
    label(35,y-3,str(tick),gray,8.5,False,'right')
idx=v.index(max(v))
for i,y in enumerate(v):
    line(at(i),26,at(i),high(y),light,.65)
    dot(at(i),high(y),red if i==idx else teal,2.6 if i==idx else 1.5)
for i in range(0,101,20):
    x=43+i*3.93
    label(x,14,str(10*i),gray,8.5,False,'center')
line(43,26,436,26,gray)
label(239,2,'Period in millions',gray,8.5,True,'center')
label(at(idx)+10,high(v[idx])-1,'Closest at 242,619,236',red,9,True)
c.showPage();c.save()
