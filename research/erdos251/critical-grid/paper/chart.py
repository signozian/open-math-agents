"""Vector diagrams for the integer scan, gauge and stopping certificate."""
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
from fractions import Fraction as Q


def table(name):
    with (root.parent/'tests'/(name+'.csv')).open() as f:return list(csv.DictReader(f))


def series(data,x,y,col):
    for a,b in zip(data,data[1:]):line(x(a[0]),y(a[1]),x(b[0]),y(b[1]),col,1.6)
    for a,b in data:dot(x(a),y(b),col,2.35)


c=canvas('pressure','Finite pressure of the first ordered primes',154)
pts=[(math.log2(int(r['length'])),-math.log2(int(r['numerator_low'])/int(r['denominator']))) for r in table('profile')]
x=lambda v:45+(v-6)*31.1
y=lambda v:28+(v-.38)*2900
for v in [.38,.39,.40,.41]:
    line(43,y(v),424,y(v),light)
    label(35,y(v)-3,f'{v:.2f}',gray,8.5,False,'right')
for j in range(6,19,2):
    label(x(j),14,f'{2**j:,}',gray,8,False,'center')
series(pts,x,y,teal)
q=math.log2(4/3)
line(43,y(q),424,y(q),red,1.2)
label(44,y(q)+6,'Constant-gap reference   0.41504',red,9,True)
label(425,75,'Finite values',teal,9,True,'right')
label(424,62,'0.38866 at the final point',ink,9,False,'right')
label(233,2,'Number of input ranks',gray,8,False,'center')
c.showPage();c.save()

c=canvas('boost','Two choices of the local weight',195)
x=lambda u:37+374*u
y=lambda v:22+137*v
for v in [0,.25,.5,.75,1]:
    line(35,y(v),412,y(v),light)
    label(29,y(v)-3,f'{v:g}',gray,8.2,False,'right')
for v in [0,.25,.5,.75,1]:label(x(v),8,f'{v:g}',gray,8.2,False,'center')
for i in range(400):
    a,b=i/400,(i+1)/400
    for fun,color in [(lambda u:(1-u)/(1+2*u),ink),
                      (lambda u:9*((3+2*u)**(-2)-u*u/(1+4*u)**2),teal)]:
        line(x(a),y(fun(a)),x(b),y(fun(b)),color,1.7)
for i,(loc,col,key) in enumerate([(42,ink,'Original weight'),(220,teal,'Square profile')]):
    line(loc,181,loc+17,181,col,1.6)
    label(loc+24,178,key,col,9.5,True)
dot(x(.5),y(.25),ink)
dot(x(.5),y(.3125),teal)
line(x(.5),y(.3125)+4,261,115,teal,.75)
label(266,117,'5/16 at r = 1/2',teal,9.2,True)
line(x(.5),y(.25)-3,198,39,ink,.75)
label(190,36,'1/4',ink,9.2,True,'right')
label(431,8,'r',ink,9,True)
c.showPage();c.save()

c=canvas('blocks','Two interchangeable lists of primes in a reserved interval',148)
data=table('switches')[1]
p=list(map(int,data['labels'].split()))
x=lambda u:54+(u-p[0])/(int(data['terminal'])-p[0])*377
for j,y0 in enumerate([108,50]):
    label(9,y0-4,['A','B'][j],ink,12,True)
    line(43,y0,437,y0,light,1)
    for i,z in enumerate(p):
        keep=(i>0)==(j==0)
        if keep:dot(x(z),y0,teal,4)
        else:
            line(x(z)-3,y0-3,x(z)+3,y0+3,red,1.5)
            line(x(z)-3,y0+3,x(z)+3,y0-3,red,1.5)
    dot(431,y0,ink,3)
    label(54,y0+13,'First label',gray,8.5,False,'center')
    label(253,y0+13,['Keep the six insertions','Omit all six insertions'][j],teal,9.3,True,'center')
    label(431,y0+13,'Next',ink,8.5,True,'center')
label(42,85,'Omit',red,9,True)
label(42,27,'Keep',teal,9,True)
label(230,6,'Input positions scaled by prime value',gray,8.5,False,'center')
c.showPage();c.save()

c=canvas('limitcase','Maximum local ratio in finite prime switches',164)
z=[(int(v['insertions']),float(Q(int(v['ratio_num']),int(v['ratio_den']))-Q(1,3))) for v in table('switches')]
x=lambda w:46+14*(w-4)
y=lambda d:24+28*(math.log10(d)+5.2)
for v in [1e-1,1e-2,1e-3,1e-4,1e-5]:
    line(45,y(v),416,y(v),light)
    label(41,y(v)-3,f'{v:.5f}'.rstrip('0'),gray,8,False,'right')
for j in range(4,31,2):label(x(j),13,str(j),gray,8,False,'center')
series(z,x,y,teal)
label(47,152,'Excess of the maximum ratio over 1/3',ink,9,True)
label(235,2,'Number of inserted primes',gray,8,False,'center')
c.showPage();c.save()
