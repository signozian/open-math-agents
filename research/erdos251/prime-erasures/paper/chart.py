"""Vector diagrams for the deletion scales and the finite tests."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import math
import csv

root = Path(__file__).parent
ink, gray, teal, red, light = map(HexColor, ('#14273B', '#506376', '#006862', '#AE481E', '#D7E3E5'))


def canvas(stem, title, height):
    a = Canvas(str(root/(stem+'.pdf')),pagesize=(460,height),invariant=True)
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


def dot(x,y,col,r):
    c.setFillColor(col)
    c.circle(x,y,r,stroke=0,fill=1)


pale, neutral = HexColor('#E8F5F2'), HexColor('#F1F4F7')


c=canvas('binary','The entropy threshold for base two',197)
X=lambda t: 32+409*t
Y=lambda y: 30+138*y
r=.7729078047806517
c.setFillColor(pale)
c.rect(X(0),Y(0),409*r,138,stroke=0,fill=1)
for a in [0,.25,.50,.75,1]:
    line(X(0),Y(a),X(1),Y(a),light)
    label(25,Y(a)-3,'%g'%a,gray,9,align='right')
for a in [0,.2,.4,.6,.8,1]:
    label(X(a),14,'%g'%a,gray,9,align='center')
line(X(0),Y(0),X(1),Y(0),ink,.65)
line(X(0),Y(0),X(0),Y(1),ink,.65)
line(X(0),Y(0),X(1),Y(1),red,1.55)
f=lambda t: 0 if t==0 or t==1 else -t*math.log2(t)-(1-t)*math.log2(1-t)
for k in range(600):
    a=k/600
    b=(k+1)/600
    line(X(a),Y(f(a)),X(b),Y(f(b)),teal,1.65)
line(X(r),Y(0),X(r),Y(1),ink,1)
dot(X(r),Y(r),ink,3.4)
label(X(r),180,'77.29078%',ink,10,True,'center')
line(32,184,47,184,teal,2)
label(52,181,'Entropy in bits',teal,10,True)
line(151,184,166,184,red,2)
label(171,181,'Retained fraction',red,10,True)
label(216,2,'Fraction of primes retained',gray,9,True,'center')
c.save()
