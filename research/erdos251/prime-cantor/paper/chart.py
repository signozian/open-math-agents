"""Vector diagrams for the counting proof and the finite tests."""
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


c = canvas('scales','The competing logarithmic orders',142)
label(3,126,'The number of allowed translations, on a logarithmic scale',ink,11,True)
label(3,100,'Lower bound from actual prime counts',teal,9,True)
label(3,39,'Upper bound under the rationality hypothesis',red,9,True)
line(18,70,435,70,gray,1)
line(18,67,18,73,gray)
line(435,66,435,74,gray)
label(437,58,'0',align='center')
label(13,58,'more negative')
line(221,70,221,87,teal)
line(221,87,420,87,teal,2)
dot(221,87,teal,3)
label(228,95,'loss of order at most a smaller power of k',teal,8.6)
line(110,53,110,70,red)
line(18,53,110,53,red,2)
dot(110,53,red,3)
label(3,23,'loss at least a positive constant times the square root of k log k',red,8.6)
label(456,4,'Schematic comparison of log probabilities as k grows',gray,8,False,'right')
c.save()

c = canvas('bands','Actual prime intervals and finite residue tests',201)
with (root.parent/'tests/bands.csv').open() as f:
    rows=list(csv.DictReader(f))
label(5,186,'Translations per million',ink,10,True)
for mark in (0,10000,20000,30000,40000,50000):
    y=38+mark*.00255
    line(44,y,454,y,light)
    label(39,y-3,f'{mark:,}',gray,8,False,'right')
for i,r in enumerate(rows):
    x=63+41*i
    label(x,23,r['j'],gray,8.5,False,'center')
    scale=1e6/int(r['translations'])
    h=scale*int(r['high'])*.00255
    cv=scale*max(int(b) for a,b in r.items() if a.startswith('cover'))*.00255
    c.setFillColor(teal)
    c.rect(x-9,38,18,h,stroke=0,fill=1)
    line(x-11,38+cv,x+11,38+cv,red,1.8)
label(249,5,'Band exponent j',ink,9,True,'center')
line(133,189,148,189,teal,5)
label(152,186,'High prime count',teal,9)
line(258,189,276,189,red,1.8)
label(280,186,'Largest of five residue covers',red,9)
c.save()
