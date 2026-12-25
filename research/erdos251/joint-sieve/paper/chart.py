"""Draw the leading cap at alpha=1 and theta=1/2."""
from math import log, sqrt
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor

def draw():
    c = Canvas('boundary.pdf', pagesize=(468,199), invariant=True)
    c.setTitle('Support cap at level one half')
    c.setAuthor('signozian')
    ink, muted, grid = map(HexColor, ('#14273B','#516478','#D6E4E5'))
    teal, rust = map(HexColor, ('#006862','#A13E23'))
    x = log(2)/4
    boundary = 1-2*x
    def X(a):
        return 39+402*a
    def Y(b):
        return 31+99*b
    def label(px,py,s,size=9,col=muted,anchor='left',bold=False):
        c.setFillColor(col)
        c.setFont('Helvetica-Bold' if bold else 'Helvetica', size)
        {'left':c.drawString,'center':c.drawCentredString,'right':c.drawRightString}[anchor](px,py,s)
    def line(x0,y0,x1,y1,color=grid,weight=0.6):
        c.setStrokeColor(color)
        c.setLineWidth(weight)
        c.line(x0,y0,x1,y1)
    label(39,183,'Smallest support cap',10,ink,bold=True)
    label(441,183,'Units of log2(log X)',9,muted,'right')
    for b in (0,.25,.50,.75,1,1.25):
        label(31,Y(b)-3,f'{b:.2f}',9,muted,'right')
        line(X(0),Y(b),X(1),Y(b))
    for a in (0,.2,.4,.6,.8,1):
        label(X(a),17,f'{a:.1f}',9,muted,'center')
        line(X(a),Y(0)-2,X(a),Y(0),muted)
    label(X(.5),3,'Tuple order',9,ink,'center',True)
    c.setDash(3,2)
    line(X(0),Y(1),X(1),Y(1),rust,1)
    line(X(boundary),Y(0),X(boundary),Y(1),rust,1)
    c.setDash()
    path = c.beginPath()
    for k in range(1001):
        a = (k/1000)**2
        b = (sqrt(x)+sqrt(a/2))**2 if a <= 2*x else a+2*x
        (path.lineTo if k else path.moveTo)(X(a),Y(b))
    c.setLineWidth(2.25)
    c.setStrokeColor(teal)
    c.drawPath(path)
    for a,b,col in [(0,x,teal),(boundary,1,rust)]:
        c.setFillColor(col)
        c.circle(X(a),Y(b),3,fill=1,stroke=0)
    label(X(boundary)+8,Y(1)-15,'0.653426...',10,rust,bold=True)
    label(X(.026),Y(.145),'0.173287...',9,teal)
    label(X(.025),Y(1)+6,'Logarithmic height',9,rust)
    c.save()

if __name__ == '__main__':
    draw()
