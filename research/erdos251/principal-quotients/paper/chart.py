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


c=canvas('returns','A common first return and two exact frequency profiles',139)
label(4,125,'Where the maximum frequency occurs',ink,12,True)
label(456,125,'External integer checks',red,8.5,True,'right')
for row,name,n in [(85,'S',37),(48,'2S',18)]:
    label(5,row-3,name,ink,11,True)
    for j in range(1,39):
        if j<=n:
            dot(25+11*j,row,teal if name=='S' else ink,3.45)
        else:
            dot(25+11*j,row,light,1.4)
for j in (1,5,10,14,18,25,30,37):
    label(25+11*j,25,str(j),gray,8,False,'center')
line(25+11*14.588,38,25+11*14.588,103,red,.9)
label(25+11*14.588,108,'B / q',red,9,True,'center')
label(456,3,'Length of the initial interval in multiples of q',gray,8.5,False,'right')
save()

c=canvas('saw','Quadratic correction at the centered cut',163)
label(2,149,'One centered reciprocity step',ink,12,True)
label(457,149,'Step size 0.4',gray,9,False,'right')
for i in range(5):
    y=30+i*23
    line(41,y,438,y,light)
    if i%2==0:
        label(32,y-3,['0','1.25','2.5'][i//2],gray,9,False,'right')
def location(u):
    return 41+397*(u+.2), 30+92*(2*u-.6)**2
for i in range(100):
    s=-.2+i/100
    line(*location(s),*location(s+.01),teal,2)
for u in [-.2,0,.3,.5,.8]:
    x,y=location(u)
    label(x,14,f'{u:g}',gray,9,False,'center')
    line(x,31,x,y,gray,.35)
    dot(x,y,teal,2.3)
label(239,82,'Zero at the midpoint',ink,10,True,'center')
label(239,69,'Full oscillation 1 / 0.4',gray,9,False,'center')
label(456,1,'Centered remainder',gray,8,False,'right')
save()

c=canvas('prices','Cumulative cost at dyadic digit counts',183)
label(3,168,'Cumulative cost per four denominator bits',ink,12,True)
for i in range(7):
    y=30+20*i
    line(25,y,449,y,light)
    label(18,y-3,str(i*2),gray,8,False,'right')
for prefix,name,color in [('', 'S',teal),('double-','2S',red)]:
    with (root.parent/'tests'/(prefix+'envelope.csv')).open() as f:
        data=list(csv.DictReader(f))
    for i,row in enumerate(data[3:-1],3):
        n=int(row['steps'])
        assert n==2**i
        h=(int(row['sum'])+n)/(4*int(row['minimum_bits']))
        x=28+15.35*(i-3)
        y=30+10*h
        if i>3:
            line(*previous,x,y,color,1.1)
        previous=x,y
        dot(x,y,color,2)
        if not prefix and i%3==0:label(x,16,str(i),gray,8,False,'center')
for x,color,text in [(384,teal,'S'),(420,red,'2S')]:
    dot(x,172,color,2.5)
    label(x+8,169,text,ink,9,True)
label(457,1,'Binary logarithm of the digit count',gray,8,False,'right')
save()
