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


def sample(m,closed):
    return sum(min(n*5%43,-n*5%43)<2+int(closed) for n in range(1,m+1))


c=canvas('first-event','The first excess at a rational rotation',143)
label(4,129,'Closed count less the rounded prediction',ink,12,True)
label(455,129,'Step 5/43   ·   Radius 2/43',gray,9,False,'right')
for n in range(3):
    y=30+33*n
    line(24,y,449,y,light)
    label(17,y-2,str(n),gray,9,False,'right')
for m in range(1,74):
    diff=sample(m,True)-4*m//43
    if m<52:assert diff in (0,1)
    if m==52:assert diff==2
    x=21+5.8*m
    dot(x,30+33*diff,red if diff==2 else teal,2.1)
for m in [1,9,20,30,43,52,60,70]:
    label(21+5.8*m,16,str(m),red if m==52 else gray,9,m==52,'center')
line(21+5.8*52,100,21+5.8*52,110,red)
label(21+5.8*52,114,'First excess of two',red,9,True,'center')
label(453,1,'Length of the initial segment',gray,8.6,False,'right')
save()

c=canvas('pairs','Two regular hits per line and a periodic tie',159)
label(3,144,'Why the right endpoint matters',ink,12,True)
label(456,144,'Step 5/43   ·   q = 9',gray,9,False,'right')
for h in (1,2,3):
    x=45+5*43*h/2
    rect(x-45,30,90,84,wash)
    label(x,120,'Line '+str(h),teal,9,True,'center')
for y,sign in [(51,False),(94,True)]:
    label(1,y-2,'Closed' if sign else 'Open',gray,9,True)
    line(41,y,451,y,light)
    for m in range(1,76):
        dist=min(5*m%43,-5*m%43)
        if dist<2+int(sign):
            dot(45+5*m,y,red if dist==2 else teal,3.5)
            label(45+5*m,y+8,str(m),ink,8.5,False,'center')
for x,col,txt in [(112,teal,'Strict hit'),(255,red,'Endpoint only')]:
    dot(x,10,col)
    label(x+9,7,txt,gray,9)
save()

c=canvas('witness','Sharpness of four in the return-frequency envelope',119)
label(3,105,'The closest two early returns',ink,12,True)
label(456,105,'Example with f = 8',gray,9,False,'right')
for j in range(9):
    x=30+49*j
    line(x,23,x,84,light)
    label(x,8,str(j),gray,8.4,False,'center')
line(30,23,422,23,gray)
for i in range(1,10):
    d=min(2*i%17,-2*i%17)
    h=58 if i%2 else 72
    if i==9:h=38
    z=30+49*d
    dot(z,h,red if d==1 else teal,2.5)
    label(z,h+6,'m='+str(i),ink,8.1,False,'center')
label(454,29,'Distance in units of 1/17',gray,8.4,False,'right')
save()

c=canvas('growth','Prime observations across consecutive dyads',214)
label(3,199,'Measured integer lower bounds',ink,12,True)
label(456,199,'Series S, both orientations',gray,9,False,'right')
from math import log2
with (root.parent/'tests'/'transition.csv').open() as f:
    data=list(csv.DictReader(f))
for z in range(0,81,20):
    y=36+1.82*z
    line(28,y,389,y,light)
    label(22,y-3,str(z),gray,8.8,False,'right')
for j in range(5,20,2):
    label(34+25*j-125,21,str(j),gray,8.7,False,'center')
for order,col in enumerate([teal,red,ink,HexColor('#7562A2')],1):
    for row in data:
        if int(row['order'])!=order:continue
        j=int(row['log2_start'])
        x=34+25*(j-5)
        y=36+1.82*log2(int(row['combined']))
        if j>5:line(*prev,x,y,col,1.2)
        dot(x,y,col,2.2)
        prev=x,y
    label(x+12,y-3,'h = '+str(order),col,9,True)
label(454,2,'Dyad index t, with height shown in bits',gray,8.5,False,'right')
save()
