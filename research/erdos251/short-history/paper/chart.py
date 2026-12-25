"""Rigorous envelopes in the scale table, separate from measured prime bands."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import math
import csv

root=Path(__file__).parent
with (root.parent/'tests/limits.csv').open() as f:
    rows=list(csv.DictReader(f))
c=Canvas(str(root/'boundary.pdf'),pagesize=(466,200),invariant=True)
c.setTitle('When the error bound separates from the response')
c.setAuthor('signozian')
ink,gray,teal,red,light=map(HexColor,('#14273B','#506376','#006862','#AE481E','#D7E3E5'))


def label(x,y,s,color=gray,size=9,bold=False,align='left'):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    c.setFillColor(color)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,y,s)


def line(x,y,a,b,col,width=.65):
    c.setStrokeColor(col)
    c.setLineWidth(width)
    c.line(x,y,a,b)


def X(i):
    return 31+32.5*(i-4)


def coord(n):
    return 166+1.79*n


label(31,186,'Base-10 log of normalized bounds',ink,10,True)
for n in (0,-20,-40,-60):
    line(31,coord(n),421,coord(n),light)
    label(23,coord(n)-3,str(n),align='right')
c.setDash(2,2)
line(X(10),38,X(10),167,gray)
c.setDash()
for i in range(4,17):
    label(X(i),23,str(i),align='center')
label(226,6,'Number of previous positions saved',ink,9,True,'center')
for field,col in [('lower_signal',teal),('upper_error',red)]:
    last=None
    for row in rows:
        point=(X(int(row['saving'])),coord(math.log10(float(row[field]))))
        if last:
            line(*last,*point,col,1.6)
        c.setFillColor(col)
        c.circle(*point,2.75,stroke=0,fill=1)
        last=point
label(X(13)-8,coord(-31)+8,'Signal floor',teal,9,True)
label(X(12)-3,coord(-38)-18,'Error ceiling',red,9,True,'right')
label(X(10)+7,coord(0)-13,'First separated row',gray,8)
c.save()
