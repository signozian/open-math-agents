"""Vector diagrams for the two-factor series and the distribution levels."""
from pathlib import Path
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
import csv

root=Path(__file__).parent
ink,gray,teal,red,light=map(HexColor,('#14273B','#506376','#006862','#AE481E','#D7E3E5'))


def create(name,title,height):
    canvas=Canvas(str(root/(name+'.pdf')),pagesize=(460,height),invariant=True)
    canvas.setTitle(title)
    canvas.setAuthor('signozian')
    return canvas


def label(x,y,s,color=gray,size=9,bold=False,align='left'):
    c.setFont('Helvetica-Bold' if bold else 'Helvetica',size)
    c.setFillColor(color)
    {'left':c.drawString,'right':c.drawRightString,'center':c.drawCentredString}[align](x,y,s)


def line(x,y,a,b,col,width=.65):
    c.setStrokeColor(col)
    c.setLineWidth(width)
    c.line(x,y,a,b)


def dot(x,y,col,r):
    c.setFillColor(col)
    c.circle(x,y,r,stroke=0,fill=1)


c=create('exponents','Two inequalities for a common level',135)
label(4,120,'Exponent of the high-divisor cutoff',ink,10,True)
def X(x):
    return 15+428*(x-.5146)/.0007
lo=1/1.94225
slack=8e-5+12e-7+2e-6
hi=(1-1e-5-.15-slack)/1.65
for n in range(8):
    x=.5146+.0001*n
    line(X(x),29,X(x),73,light)
    label(X(x),13,f'{x:.4f}',size=8,align='center')
a,b,m=X(lo),X(hi),X(.5149)
line(15,51,443,51,light,5)
line(a,51,b,51,teal,5)
for x,y,txt,num,col,align in [(a,91,'Lower threshold',f'{lo:.7f}',gray,'right'),(m,91,'Chosen', '0.5149000',teal,'center'),(b,91,'Upper threshold',f'{hi:.7f}',gray,'left')]:
    line(x,51,x,y-18,col,1)
    dot(x,51,col,3.9)
    if x == a:
        line(x,y-18,x-20,y-18,col)
        x -= 20
    label(x,y,txt,col,9,True,align)
    label(x,y-12,num,col,9,False,align)
c.save()

c=create('cells','Certified five-bit words on two ordered lists',230)
with (root.parent/'tests/witnesses.csv').open() as f:
    rows=[{k:int(v) for k,v in row.items()} for row in csv.DictReader(f) if int(row['word_bits'])==5]
for idx,(R,col,title) in enumerate([(1,ink,'Primes'),(2,teal,'Primes and semiprimes')]):
    y=136-111*idx
    label(5,y+70,title,col,10,True)
    for i in range(33):
        line(8+i*13.85,y+2,8+i*13.85,y+59,light)
        if i%4==0 and i<32:
            label(8+(i+.5)*13.85,y-9,f'{i:05b}',size=7.9,align='center')
    for row in [r for r in rows if r['omega_limit']==R]:
        h=row['word_value']
        x=8+(h+.5)*13.85
        j=row['rank']+row['b']+row['k']+row['l']+row['m']
        B=17*((j+2)**2+2*(j+2)+3)
        err=(B+row['pivot'])/2**row['m']
        err=row['D']+(row['E']+(row['F']+err)/2**row['l'])/2**row['k']
        ratio=4*2**(5-row['b'])*err
        height=26*ratio
        line(x,y+30-height,x,y+30+height,col,2.0)
        dot(x,y+30,col,2.4)
c.save()
