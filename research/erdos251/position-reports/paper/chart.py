"""Vector diagrams for the entropy calculation and the finite tests."""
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
c = canvas('cells', 'Two code cells on three bits', 121)
label(2, 108, 'A three-bit example', ink, 10, True)
for j, words in enumerate([['000','001','010','100'], ['111','110','101','011']]):
    y = 69 - j*34
    label(1, y+7, 'Center '+words[0], teal, 10, True)
    for i, word in enumerate(words):
        x = 92+86*i
        c.setFillColor(pale if not i else neutral)
        c.roundRect(x, y, 75, 25, 3, stroke=0, fill=1)
        label(x+37, y+8, word, teal if not i else ink, 10, True, 'center')
for i, action in enumerate(['Unchanged', 'Flip bit 0', 'Flip bit 1', 'Flip bit 2']):
    label(129+86*i, 19, action, gray, 8.5, False, 'center')
c.save()

c = canvas('margins','Signs of exact finite margins',213)
with (root.parent/'tests/scores.csv').open() as f:
    data=list(csv.DictReader(f))
labels = list(dict.fromkeys(r['d'] for r in data))
label(1,199,'Exact comparison by multiplier and inspection order',ink,10,True)
label(1,178,'d',gray,9,True)
for i in range(2,13):
    label(58+38*(i-2),178,'q = '+str(i),gray,8,True,'center')
for j,d in enumerate(labels):
    y=155-18*j
    label(1,y+4,d,ink,9,True)
    for rec in (r for r in data if r['d']==d):
        x = 41+38*(int(rec['order'])-2)
        ok = int(rec['margin'])>0
        c.setFillColor(pale if ok else neutral)
        c.roundRect(x,y,34,15,1.5,stroke=0,fill=1)
        label(x+17,y+4,'+' if ok else '-',teal if ok else gray,10,True,'center')
label(40,9,'+   Strict positive margin',teal,9,True)
label(214,9,'-   Inconclusive margin',gray,9)
c.save()
