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


# The two finite families and the conditional conclusions
c=canvas('levels','From one block to many scales',120)
rect(0,3,460,114,wash)
label(14,98,'UNWEIGHTED SUPPORT',teal,8.5,True)
label(14,78,'A hit counts once, regardless of the number of omission patterns.',ink,11)
line(14,65,446,65,light)
for i,(n,s) in enumerate([('41','Lean modules'),('57','integer tests'),('20,971,457','consecutive scales')]):
    x=(14,140,276)[i]
    label(x,36,n,ink,18,True)
    label(x,17,s,gray,9)
    if i:line(x-16,14,x-16,53,light)
save()

c=canvas('map','Where a multiplier can hit',117)
label(0,103,'Critical band',ink,10,True)
label(460,103,'Horizontal coordinate    8 m V(2n) / 2^n',gray,8.5,False,'right')
def x(u):return 15+420*u/1.2
line(x(0),55,x(1.2),55,gray,1)
for u,s in [(0,'0'),(.5,'1/2'),(2/3,'2/3'),(8/9,'8/9'),(1,'1')]:
    line(x(u),51,x(u),59,ink,1)
    label(x(u),38,s,ink,9,False,'center')
rect(x(2/3),60,x(8/9)-x(2/3),18,teal)
label((x(2/3)+x(8/9))*.5,65,'test range','#FFFFFF',9,True,'center')
line(x(0),84,x(1),84,red,2)
label((x(0)+x(1))*.5,88,'Unedited cutoff approaches 1',red,8.5,False,'center')
line(x(0),29,x(.5),29,red,2)
label((x(0)+x(.5))*.5,14,'One omission moves it to 1/2',red,8.5,False,'center')
save()

c=canvas('jump','An increase below the cap',129)
label(0,114,'Consequence of a strict rise with R(t) < C(t)',ink,11,True)
line(15,68,450,68,gray)
rect(176,61,266,14,teal)
for j,(pos,name) in enumerate([(20,'t'),(67,'t + 1'),(118,'t + 2'),(176,'t + 3'),(442,'8(t + 3)')]):
    line(pos,55,pos,80,ink,.7)
    label(pos,40,name,ink,8.5,False,'center')
label(43,87,'rise',red,10,True,'center')
label(309,87,'R(u) = C(u) throughout',teal,10,True,'center')
label(0,13,'The first three positions are shown separately. The long interval is compressed.',gray,8.5)
save()

c=canvas('rows','Overlap of adjacent certificates',134)
label(0,118,'Scales covered by consecutive certificates',ink,10.5,True)
label(460,118,'Units of 2^j',gray,9,False,'right')
def ux(u):return 56+98*(u-2)
for i,u in enumerate([3,4,5,6]):
    y=93-22*i
    label(43,y-1,'u = '+str(u),gray,8.4,True,'right')
    line(ux(2),y+2,ux(6),y+2,light)
    line(ux(.75*u),y+2,ux(u),y+2,teal if u<6 else red,4)
    dot(ux(.75*u),y+2,teal if u<6 else red)
    dot(ux(u),y+2,teal if u<6 else red)
for v in [2.25,3,3.75,4,4.5,5,6]:
    label(ux(v),8,str(v),ink,8.5,False,'center')
save()

c=canvas('atoms','Odd-multiplier measurements',177)
label(0,163,'Odd multipliers   |   distribution in normalized coordinates',ink,10.5,True)
for i,q in enumerate([3,5,9,None]):
    y=130-34*i
    label(1,y+3,'q = '+str(q) if q else 'Uniform',ink,9,True)
    line(62,y,454,y,gray,.55)
    rect(160,y+1,196,25,wash)
    if q:
        for j in range(1,q+1):
            x=62+392*j/q
            line(x,y,x,y+63/q,teal,2)
            dot(x,y+63/q,teal,2.4)
    else:
        line(62,y+63/16,454,y+63/16,red,2)
for t in [0,4,8,12,16]:
    x=62+392*t/16
    line(x,22,x,26,gray)
    label(x,7,str(t),gray,9,False,'center')
save()
