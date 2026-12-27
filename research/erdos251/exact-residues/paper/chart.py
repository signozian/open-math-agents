"""Reproduce the three vector figures from theorems and integer tables."""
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


def entropy(x):
    if x in [0,1]:
        return 0
    return -x*math.log2(x)-(1-x)*math.log2(1-x)


cut=0.7729078047806517
c=canvas('capacity','Binary entropy and retained symbols',182)
def x(t):return 31+406*t
def y(t):return 24+121*t
for q in (0,.25,.5,.75,1):
    line(x(0),y(q),x(1),y(q),light)
    label(24,y(q)-3,f'{q:g}',gray,8,False,'right')
    if q != .75:
        label(x(q),11,f'{q:g}',gray,8,False,'center')
label(240,0,'Fraction retained',gray,8.5,False,'center')
c.setFillColor(wash)
a=c.beginPath()
a.moveTo(x(0),y(0))
for i in range(1,801):
    t=i*cut/800
    a.lineTo(x(t),y(entropy(t)))
a.close()
c.drawPath(a,stroke=0,fill=1)
for i in range(1000):
    t=i/1000
    u=(i+1)/1000
    line(x(t),y(entropy(t)),x(u),y(entropy(u)),teal,1.6)
line(x(0),y(0),x(1),y(1),ink,1.15)
c.setDash(3,2)
line(x(cut),y(0),x(cut),y(cut),red,.9)
c.setDash()
dot(x(cut),y(cut),red,3.7)
label(x(cut),11,'0.772908',red,8.5,True,'center')
label(32,164,'BITS PER INPUT PRIME',gray,9,True)
line(220,168,235,168,teal,1.6)
label(242,165,'Binary entropy',teal,9,True)
line(338,168,353,168,ink,1.15)
label(360,165,'Output rate',ink,9,True)
label(165,100,'All odd residues',ink,10,True,'center')
label(165,87,'with exponentially many choices',gray,8.5,False,'center')
c.showPage();c.save()

c=canvas('laws','Extremal rates at full precision',175)
def xx(t):return 25+412*t
def yy(t):return 24+172*t
def peak(t):return entropy(t)-t if t<=.5 else 1-t
def floor(t):return max(0,entropy(t)-t)
for j in (0,.25,.5,.75):
    line(xx(0),yy(j),xx(1),yy(j),light)
    label(19,yy(j)-3,f'{j:g}',gray,8,False,'right')
for j in (0,.25,.5,cut,1):
    label(xx(j),11,f'{j:.6f}' if j==cut else f'{j:g}',gray,8,False,'center')
label(225,1,'Fraction retained',gray,8.5,False,'center')
for i in range(1000):
    t=i/1000;u=(i+1)/1000
    line(xx(t),yy(peak(t)),xx(u),yy(peak(u)),teal,1.6)
    if t>=.5 and u<cut:
        line(xx(t),yy(floor(t)),xx(u),yy(floor(u)),red,1.6)
line(xx(.5),yy(0),xx(.5),yy(.5),light,.8)
dot(xx(.5),yy(.5),teal,3);dot(xx(cut),yy(0),red,3)
label(201,165,'Multiplicity exponents, in bits per input',ink,9,True,'center')
label(362,106,'Maximum',teal,9,True,'center')
line(360,101,334,yy(.25)+2,teal,.7)
label(232,46,'Minimum',red,9,True,'center')
line(258,49,xx(.68)-3,yy(floor(.68)),red,.7)
label(146,131,'Coincident rates',gray,8.5,False,'center')
c.showPage();c.save()

c=canvas('coverage','Exact scan on the first 24 primes',165)
with (root.parent/'tests'/'residues.csv').open() as f:
    data=[r for r in csv.DictReader(f) if r['input_count']=='24' and r['retained']==r['bits'] and int(r['bits'])>=9]
label(14,148,'FRACTION OF ODD CLASSES ATTAINED',teal,9,True)
for j in (0,.5,1):
    line(42,25+98*j,450,25+98*j,light)
    label(35,22+98*j,f'{100*j:.0f}%',gray,8,False,'right')
for i,r in enumerate(data):
    h=int(r['occupied'])/int(r['odd_capacity'])
    x0=53+i*40
    c.setFillColor(teal if h==1 else red)
    c.rect(x0,25,24,98*h,fill=1,stroke=0)
    label(x0+12,13,r['bits'],ink,8,False,'center')
    label(x0+12,29+98*h,'100' if h==1 else f'{100*h:.1f}',gray,8,False,'center')
label(243,1,'Number of retained primes',gray,8.5,False,'center')
c.showPage();c.save()
