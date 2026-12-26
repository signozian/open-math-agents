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


def tile(x,y,width,height,s,bg,fg,outline=None,size=11):
    c.setFillColor(bg)
    if outline is not None:
        c.setStrokeColor(outline)
        c.setLineWidth(.8)
    c.roundRect(x,y,width,height,3,stroke=int(outline is not None),fill=1)
    label(x+width/2,y+height/2-.34*size,str(s),fg,size,True,'center')


c = canvas('block','Two omissions at the same six retained ranks',131)
label(2,118,'ONE BLOCK',teal,9,True)
label(458,118,'11    13    17    19    23    29    31',ink,11,True,'right')
line(2,108,458,108,light)
for row,(name,content) in enumerate([('Omit 19',[11,13,17,23,29,31]),('Omit 29',[11,13,17,19,23,31])]):
    y = 78-27*row
    label(3,y+6,name,ink,11,True)
    for j,a in enumerate(content):
        changed = j in (3,4)
        tile(104+60*j,y,53,21,a,pale if changed else neutral,teal if changed else gray,teal if changed else None)
label(3,33,'Difference',gray,10)
for j,a in enumerate([0,0,0,4,6,0]):
    label(130.5+60*j,33,str(a),teal if a else gray,10,bool(a),'center')
line(2,25,458,25,light)
label(3,8,'The shifted positions contribute the two successive prime gaps.',gray,10)
label(458,8,'W = 4B + 6',teal,11,True,'right')
c.save()

c = canvas('mix','Diagonal and uniform components for three active blocks out of eight',117)
label(3,105,'EXAMPLE',teal,9,True)
label(457,105,'Three active blocks out of eight',ink,10,True,'right')
line(3,96,457,96,light)
for i in range(8):
    active = i in (1,4,5)
    tile(4+57*i,67,52,21,('omit 1' if active else 'keep'),pale if active else neutral,teal if active else gray,teal if active else None,9)
label(3,49,'Limiting weights for the matched difference',ink,10,True)
c.setFillColor(neutral)
c.rect(4,15,452*5/8,24,stroke=0,fill=1)
c.setFillColor(teal)
c.rect(4+452*5/8,15,452*3/8,24,stroke=0,fill=1)
label(4+452*5/16,23,'5/8   Concentrated at zero',ink,10,True,'center')
label(456-452*3/16,23,'3/8   Uniform',HexColor('#FFFFFF'),10,True,'center')
c.save()
