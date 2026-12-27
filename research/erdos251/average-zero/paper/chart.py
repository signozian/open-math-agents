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


c=canvas('lengths','Uniform exponents and hypotheses',136)
label(0,124,'BINARY EXPONENT IN THE UPPER BOUND',ink,9,True)
for y,name,v,col in [(93,'Individual',8192,teal),(61,'Mean',7200,teal),(29,'Reserved run',1024,red)]:
    label(0,y-3,name,ink,10)
    rect(96,y-4,302,9,light)
    rect(96,y-4,302*v/8192,9,col)
    label(454,y-3,f'{v:,}',col,11,True,'right')
label(96,6,'External integer survey in teal. Closed Lean bound in rust.',gray,9)
save()

rows=[tuple(map(int,row)) for row in csv.reader((root.parent/'tests/cover.csv').open())]
c=canvas('survey','Accumulated cost from disjoint blocks',201)
label(0,188,'CUMULATIVE CERTIFIED COST',ink,9,True)
label(455,188,'Each step covers 16,384 blocks',gray,9,False,'right')
left=48
end=450
base=29
top=168
X=lambda v:left+(end-left)*v/262144
Y=lambda v:base+(top-base)*v/12000
for k in (0,3000,6000,9000,12000):
    line(left,Y(k),end,Y(k),light)
    label(left-8,Y(k)-3,f'{k:,}',gray,8,False,'right')
for k in (0,65536,131072,196608,262144):
    label(X(k),14,f'{k:,}',gray,8,False,'right' if k==262144 else 'center')
line(left,Y(10752),end,Y(10752),red,1.2)
label(left+6,Y(10752)-11,'Proof threshold  10,752',red,9,True)
coords=[(0,0)]+[(a,v/2**20) for a,_,_,_,v,_ in rows]
for (a,b),(x,y) in zip(coords,coords[1:]):
    line(X(a),Y(b),X(x),Y(y),teal,1.8)
    dot(X(x),Y(y),teal,2.3)
label(450,1,'Blocks completed',gray,8,False,'right')
save()

c=canvas('intervals','The orders selected by the multiplier',144)
label(0,131,'EXACT MASKS CONTRIBUTING AT EACH SCALE',ink,9,True)
for a in (0,.125,.25,.5,1):
    x=102+333*a
    line(x,24,x,119,light)
    label(x,11,'0' if a==0 else '1' if a==1 else f'1/{int(1/a)}',gray,9,False,'center')
for j in range(4):
    y=105-j*23
    label(0,y-3,'No omissions' if j==0 else '1 omission' if j==1 else f'{j} omissions',ink,9)
    line(102,y,102+333*(.5**j),y,teal,4)
    dot(102+333*(.5**j),y,teal,3)
label(427,39,'Only the original series',red,9,True,'right')
line(275,33,430,33,red,1)
label(427,21,'Upper half',red,8,False,'right')
save()

c=canvas('windows','The two freely read binary stretches',134)
label(0,121,'KEPT LABELS, IN ORDER OF RECONSTRUCTION',ink,9,True)
for a,b,title,subtitle,col in [
    (0,79,'Read','low bits',teal),(83,186,'Prescribed','common digits',gray),
    (190,280,'Read','identify h',teal),(284,389,'Prescribed','upper digits',gray),
    (393,459,'Read','top a',teal)]:
    rect(a,65,b-a,31,col)
    label((a+b)/2,78,title,HexColor('#ffffff'),9,True,'center')
    label((a+b)/2,49,subtitle,ink,9,False,'center')
line(1,29,458,29,light)
label(0,11,'Start at the right edge of the prime word. Subtract all carries from earlier steps.',gray,9)
save()

stats=list(csv.DictReader((root.parent/'tests/short.csv').open()))
c=canvas('data','Exact upper-half mean on finite samples of primes',194)
label(0,181,'UPPER HALF OF THE MULTIPLIER RANGE',ink,9,True)
label(456,181,'Mean weight in billionths',gray,9,False,'right')
for t in (0,100,200,300):
    y=27+t*.365
    line(32,y,458,y,light)
    label(24,y-3,str(t),gray,8,False,'right')
for j,row in enumerate(stats):
    y=float(row['upper_half_mean'])*1e9
    x=43+23.7*j
    rect(x-7,27,14,.365*y,teal)
    if y==0:
        dot(x,27,gray,1.8)
    label(x,13,row['n'],gray,8,False,'center')
label(455,1,'Input half-length n',gray,8,False,'right')
save()
