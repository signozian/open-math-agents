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


def rect(x,y,w,h,col):
    c.setFillColor(col)
    c.rect(x,y,w,h,fill=1,stroke=0)

def arrow(x,y,b,col):
    line(x,y,b,y,col,1.3)
    line(b-4,y+3,b,y,col,1.3)
    line(b-4,y-3,b,y,col,1.3)

c=canvas('levels','Observed counts relative to the number of possible gap matches',124)
X=lambda v:24+415*v
label(11,108,'SHARE OF EQUAL-GAP PAIRS THAT PASS',ink,9,True)
line(X(0),46,X(1),46,ink,.8)
for z,title in [(0,'0'),(.25,'1/4'),(.5,'1/2'),(.75,'3/4'),(1,'1')]:
    line(X(z),42,X(z),50,gray,.8)
    label(X(z),27,title,ink,10,False,'center')
for x,title,col in [(.5,'Certified finite interval',teal),(1,'Rational limit',red)]:
    line(X(x),50,X(x),76,col,1)
    dot(X(x),46,col,3.2)
    label(X(x)+(8 if x<1 else 0),81,title,col,10,True,'center' if x<1 else 'right')
label(13,8,'The finite estimate has an error below one part in two billion.',gray,9)
c.save()

c=canvas('band','An interval of ranks from one distant point',137)
label(15,120,'ONE VISIT, MANY PRECEDING RANKS',ink,9,True)
label(447,120,'Schematic',gray,9,False,'right')
line(21,57,444,57,ink,.7)
rect(66,54,155,6,teal)
for x,t in [(22,'0'),(66,'n - Q'),(221,'n'),(444,'16Q')]:
    line(x,51,x,64,gray,.8)
    label(x,36,t,gray,9,False,'center')
dot(221,57,red,4)
line(221,65,221,85,red,.9)
label(228,89,'Distance of at least one third',red,9,True)
line(145,66,145,82,teal,.9)
label(142,88,'Q successive starts',teal,10,True,'center')
label(16,10,'On each of these starts, at least one sixteenth of the multipliers lose every match.',ink,9)
c.save()

c=canvas('scaleplot','Departure of the full multiplier average from one half',168)
rows=list(csv.DictReader(open(root.parent/'tests/scales.csv')))
def dep(r,name):
    D=int(r[name+'_reference'])*int(r['menu'])
    return abs(2*int(r[name+'_hits'])-D)/(2*D)
def f(r):return -math.log10(max(dep(r,'min'),dep(r,'max')))
X=lambda z:51+(z-32)*.8
Y=lambda z:35+z*.68
label(8,155,'DECIMAL ORDERS OF ACCURACY',ink,9,True)
label(448,155,'Largest absolute deviation in each complete scan',gray,9,False,'right')
for z in [0,50,100,150]:
    line(49,Y(z),442,Y(z),light,.55)
    label(39,Y(z)-3,str(z),gray,8,False,'right')
for z in [32,128,256,384,512]:
    label(X(z),20,str(z),gray,8,False,'center')
for j,row in enumerate(rows):
    x=X(int(row['scale']))
    y=Y(f(row))
    if j:line(px,py,x,y,teal,1.35)
    dot(x,y,teal,2.6)
    px,py=x,y
label(246,5,'Scale Q',ink,9,False,'center')
c.save()
c=canvas('primeplot','Counts for every prime modulus across five dyads',176)
rows=list(csv.DictReader(open(root.parent/'tests/prime.csv')))
label(9,163,'RANGE OVER PRIME MODULI',ink,9,True)
label(447,163,'Accepted count divided by gap reference',gray,9,False,'right')
X=lambda z:62+368*(z-.492)/.016
for z in [.492,.496,.500,.504,.508]:
    line(X(z),25,X(z),145,red if z==.5 else light,.6)
    label(X(z),10,f'{z:.3f}',gray,8.5,False,'center')
for k in range(12,17):
    sub=[int(row['hits'])/int(row['reference']) for row in rows if int(row['scale'])==2**k]
    l,h=map(X,(min(sub),max(sub)))
    y=132-24*(k-12)
    label(49,y-3,str(2**k),ink,9,True,'right')
    line(l,y,h,y,teal,2.4)
    dot(l,y,teal,2.6);dot(h,y,teal,2.6)
c.save()
