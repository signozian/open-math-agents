"""Reproduce the vector figures from theorems and integer tables."""
from pathlib import Path
import csv, math, re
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


def ring(x,y,col):
    c.setStrokeColor(col)
    c.setFillColor(HexColor('#ffffff'))
    c.setLineWidth(1.3)
    c.circle(x,y,3.6,stroke=1,fill=1)


c=canvas('threshold','Exact first two minimax levels',176)
label(1,163,'MINIMUM OF THE MAXIMUM OVER 65,536 POSITIONS',ink,10,True)
label(1,147,'Each path can keep or increase its positive integer height at the next position.',gray,9)
x0,x1=8,452
late=(root.parent/'lean/LatePath.lean').read_text()
boundary=int(re.search(r'lateCap : ℕ := (0x[0-9a-f]+)',late)[1],16)
pivot=x0+(x1-x0)*math.log2(boundary)/2048
line(x0,32,x1,32,light)
for b in [0,512,1536,2048]:
    xx=x0+(x1-x0)*b/2048
    line(xx,28,xx,36,light)
    label(xx,16,str(b),gray,8,False,'right' if b==2048 else 'center')
line(pivot,32,pivot,128,light,.75)
label(pivot,16,'log2 B*',ink,8,True,'center')
label((x0+x1)/2,3,'Binary logarithm of the ceiling B',gray,8,False,'center')
line(x0,106,pivot,106,teal,2.6)
line(pivot,63,x1,63,red,2.6)
dot(x0,106,teal)
ring(pivot,106,teal)
dot(pivot,63,red,3.6)
dot(x1,63,red)
label(14,118,'0.4999989950471019...',teal,11,True)
label(14,89,'Forced by position 57,478',gray,9)
label(pivot+14,76,'0.4999951434626879...',red,11,True)
label(pivot+14,46,'Forced by position 34,674',gray,9)
label(x1,117,'B* has 1,008 bits',ink,10,True,'right')
label(x1,103,'The decrease starts at B* itself.',gray,9,False,'right')
save()

records=list(csv.DictReader((root.parent/'tests/profile.csv').open()))
c=canvas('trajectories','Certified lower height on two rank intervals',216)
label(3,202,'HEIGHT FORCED BY THE NEIGHBOR INEQUALITIES',ink,10,True)
for offset,phase,xlo,xhi,top in [(0,'Early',34674,51010,2049),(236,'Late',57478,65535,1008)]:
    key=teal if phase=='Early' else red
    xx=offset+36
    right=offset+212
    y0,y1=36,158
    label(offset+3,179,phase+' path',key,10,True)
    label(right,179,format(top,',')+' bits at exit',ink,9,False,'right')
    for y in [0,top//2,top]:
        py=y0+(y1-y0)*y/top
        line(xx,py,right,py,light)
        label(xx-5,py-3,format(y,','),gray,8,False,'right')
    pts=[]
    for row in records:
        if row['phase']!=phase:continue
        px=xx+(right-xx)*(int(row['rank'])-xlo)/(xhi-xlo)
        py=y0+(y1-y0)*int(row['bits'])/top
        pts.append((px,py))
    for i in range(1,len(pts)):line(*pts[i-1],*pts[i],key,1.6)
    for point in (pts[0],pts[-1]):dot(*point,key)
    label(xx,21,format(xlo,','),gray,8)
    label(right,21,format(xhi,','),gray,8,False,'right')
label(230,3,'Orbit position within each separate interval',gray,8,False,'center')
save()

c=canvas('markers','One interval update in the counting algorithm',162)
label(3,146,'AN INTERVAL WITH REWARD ONE',ink,10,True)
label(3,128,'Insert a marker at 3. Remove the first marker strictly above 6.',gray,9)
for i in range(1,10):
    xx=58+42*i
    if i==3:rect(xx-16,30,158,78,wash)
for y,word in [(87,'Before'),(45,'After')]:
    line(90,y,449,y,light)
    label(3,y-3,word,ink,10,True)
for i in range(1,10):
    xx=58+42*i
    label(xx,13,str(i),gray,8,False,'center')
    for y in (45,87):line(xx,y-3,xx,y+3,gray)
for y in (45,87):
    for i in (1,4,6,9):dot(58+42*i,y,teal,3.6)
    dot(58+42*4,y+10,teal,3.6)
dot(58+42*7,87,red,3.8)
dot(58+42*3,45,red,3.8)
label(58+42*7,100,'removed',red,8,True,'center')
label(58+42*3,58,'added',red,8,True,'center')
save()

# Build the exact table from the two complete traversals.
from decimal import Decimal


def table_data(stem):
    with (root.parent/'tests'/(stem+'.csv')).open() as f:
        rows = list(csv.DictReader(f))
    assert len(rows) == 33
    for j, row in enumerate(rows):
        assert int(row['ranks']) == 1 << j
        assert int(row['bad']) + int(row['guaranteed']) == 1 << j
        assert int(row['lower']) == 1 << 16 and int(row['upper']) == 1 << 32
    return rows


def num(s):
    return f'{int(s):,}'.replace(',', r'\,')


front, back = table_data('optimum'), table_data('reverse')
assert front[-1]['guaranteed'] == back[-1]['guaranteed']
total = int(front[-1]['guaranteed'])
with (root/'totals.tex').open('w') as out:
    def macro(key, value):
        out.write('\\newcommand{\\' + key + '}{' + str(value) + '}\n')

    macro('TotalSeparated', num(total))
    macro('TotalPercent', f'{Decimal(total) * 100 / (1 << 32):.6f}')
    macro('FrontRefined', num(front[-1]['refined_rows']))
    macro('BackRefined', num(back[-1]['refined_rows']))
    out.write('\\newcommand{\\ResultRows}{%\n')
    for j in [16, 20, 24, 26, 28, 29, 30, 31, 32]:
        out.write('$2^{' + str(j) + '}$ & ' + num(front[j]['guaranteed']) +
                  ' & ' + num(back[j]['guaranteed']) + ' \\\\\n')
    out.write('}\n')
