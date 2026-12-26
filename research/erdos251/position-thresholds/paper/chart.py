"""Vector diagrams for the observation threshold and the finite tests."""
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


c = canvas('threshold', 'The critical order of observations', 148)
pale = HexColor('#E8F5F2')
tint = HexColor('#FAF2EB')
c.setFillColor(tint)
c.rect(48, 31, 384, 100, stroke=0, fill=1)
region = c.beginPath()
region.moveTo(48, 31)
region.lineTo(48, 121)
region.lineTo(240, 76)
region.lineTo(432, 76)
region.lineTo(432, 31)
region.close()
c.setFillColor(pale)
c.drawPath(region, fill=1, stroke=0)
for x, num in [(48, '0'), (144, '1/8'), (240, '1/4'), (336, '3/8'), (432, '1/2')]:
    line(x, 31, x, 131, light)
    label(x, 19, num, gray, 8.5, align='center')
for y, num in [(31, '0'), (76, '1/2'), (121, '1')]:
    line(48, y, 432, y, light)
    label(39, y-3, num, gray, 9, align='right')
line(48, 31, 432, 31, gray, .7)
line(48, 31, 48, 131, gray, .7)
line(48, 121, 240, 76, ink, 2)
line(240, 76, 432, 76, ink, 2)
dot(240, 76, ink, 3.4)
label(39, 135, 'q / s', ink, 9.5, True, 'right')
label(149, 57, 'Exact marginal matching', teal, 10, True, 'center')
label(330, 103, 'Separation by a sum of tests', red, 10, True, 'center')
label(240, 3, 'Normalized row length   c / a', ink, 9.5, True, 'center')
c.save()

c = canvas('scores', 'Signed margins at each tested order', 224)
with (root.parent/'tests/scores.csv').open() as f:
    records = list(csv.DictReader(f))
row_labels = list(dict.fromkeys(r['d'] for r in records))
label(4, 211, 'Lower bound after both charges, per window', ink, 11, True)
label(29, 191, 'd', gray, 10, True, 'right')
for i in range(1, 7):
    label(73+(i-1)*70, 191, f'q = {i}', gray, 9, True, 'center')
for i, d in enumerate(row_labels):
    y = 168-20*i
    label(29, y+5, d, ink, 9, True, 'right')
    for r in (r for r in records if r['d'] == d):
        x = 40+(int(r['q'])-1)*70
        ok = int(r['margin']) > 0
        c.setFillColor(pale if ok else HexColor('#F1F4F7'))
        c.roundRect(x, y, 66, 17, 2, stroke=0, fill=1)
        value = int(r['margin']) / (int(r['windows']) * 2**80)
        label(x+33, y+5, format(value, '.3f'), teal if ok else gray, 9, ok, 'center')
label(40, 9, 'Positive margins exclude the specified denominator.', teal, 9, True)
label(456, 9, 'Gray entries are inconclusive.', gray, 9, False, 'right')
c.save()
