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


c=canvas('mask','From input ranks to the compressed sum',141)
label(2,124,'INPUT',ink,9,True)
label(2,72,'RETAINED',teal,9,True)
p=[2,3,5,7,11,13,17,19,23,29,31,37]
skips={0,2,5}
for i,z in enumerate(p):
    x=84+i*32
    if i in skips:
        line(x-8,115,x+8,115,red,1.3)
        label(x,124,str(z),red,11,True,'center')
        continue
    y=84+32*sum(j not in skips for j in range(i))
    line(x,115,y,86,light,1.25)
    label(x,124,str(z),ink,11,False,'center')
    label(y,72,str(z),teal,11,True,'center')
    label(y,53,'1/'+str(2<<sum(j not in skips for j in range(i))),gray,8,False,'center')
line(260,139,260,109,teal,1.3)
label(2,53,'WEIGHT',gray,9,True)
line(2,39,457,39,light)
label(2,19,'Ranks 0, 2 and 5 are omitted. The second half stays in order.',ink,10)
label(457,19,'n = 6',teal,10,True,'right')
c.showPage(); c.save()

c=canvas('potential','Why the local coefficient cannot increase',198)
x=lambda v:39+91*v
y=lambda v:26+133*v
for z in [0,.25,.5,.75,1]:
    line(39,y(z),432,y(z),light,.45)
    label(31,y(z)-3,f'{z:g}',gray,8.5,False,'right')
for j in range(5):
    label(x(j),10,str(j),gray,9,False,'center')
    line(x(j),23,x(j),25,gray)
for j in range(429):
    a,b=j/100,(j+1)/100
    f=lambda v:1/max(1,v)
    w=lambda v:f(2*v)+(.25*f(v-1) if v>=1 else 0)
    line(x(a),y(f(a)),x(b),y(f(b)),ink,2)
    if j!=99:
        line(x(a),y(w(a)),x(b),y(w(b)),teal,1.3)
line(x(1),y(.5),x(1),y(.75),teal,.8)
dot(x(2),y(.5),red,3)
line(x(2)+5,y(.5)+5,258,122,red,.8)
label(264,124,'Equality at y = 2',red,9.5,True)
label(264,111,'Both choices are available.',gray,8.8)
label(40,180,'B = H = 1',ink,10,True)
line(136,183,154,183,ink,2)
label(160,180,'Parent',ink)
line(227,183,245,183,teal,1.5)
label(252,180,'Keep + 1/4 times omit',teal)
label(444,10,'y',ink,10,True,'right')
c.showPage(); c.save()

c=canvas('cuts','Fixed and variable stopping rows',182)
rows=list(csv.DictReader(open(root.parent/'tests/pressure.csv')))
label(2,164,'d',ink,10,True)
label(45,164,'DELETIONS EXCLUDED THROUGH',ink,9,True)
for i,(col,txt,loc) in enumerate([(gray,'Fixed row',265),(teal,'Variable row',356)]):
    dot(loc,167,col,3)
    label(loc+8,164,txt,col,9,True)
for i,r in enumerate(rows):
    Y=143-20*i
    k=int(r['allowance'])
    j=(int(r['fixed_cost'])-int(r['d_last'])-1)//int(r['c'])
    l=42+(j-250000)*.002
    h=42+(k-250000)*.002
    label(16,Y-3,r['d'],ink,9.5,True,'right')
    line(l,Y,h,Y,light,2.7)
    dot(l,Y,gray,3)
    dot(h,Y,teal,3)
    label(l-7,Y-3,f'{j:,}',gray,9,False,'right')
    label(h+7,Y-3,f'{k:,}',teal,9,True)
c.showPage(); c.save()
