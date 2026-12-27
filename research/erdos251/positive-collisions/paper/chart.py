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

import math


def rect(x,y,w,h,col):
    c.setFillColor(col)
    c.rect(x,y,w,h,fill=1,stroke=0)

def arrow(x,y,b,col):
    line(x,y,b,y,col,1.3)
    line(b-4,y+3,b,y,col,1.3)
    line(b-4,y-3,b,y,col,1.3)

c=canvas('gap','A strictly positive gap on a circular grid',130)
label(13,115,'SCALED DIFFERENCE',ink,9,True)
label(447,115,'Two short prime words',gray,9,False,'right')
X=lambda x:30+77*x
rect(X(.5),53,X(4.5)-X(.5),26,wash)
line(X(0),53,X(5.35),53,ink,1)
for x in [0,.5,1,2,3,4,4.5,5]:
    line(X(x),50,X(x),56,ink,.7)
    label(X(x),37,str(x),ink,9,False,'center')
for x in [.5,4.5]:
    line(X(x),53,X(x),79,teal,1.25)
label(X(2.5),63,'Accepted residues after scaling by n',teal,10,True,'center')
c.setFillColorRGB(1,1,1)
c.setStrokeColor(red)
c.setLineWidth(1.5)
c.circle(X(0),53,3.5,fill=1,stroke=1)
label(12,20,'Exact equality is excluded',red,9,True)
label(445,20,'A successful pair has true separation at most 5 / n.',gray,9,False,'right')
arrow(X(0),90,X(.5),red)
label(X(0),97,'0',red,8,True,'center')
c.save()

c=canvas('run','Two certificates near 10 to the eighteenth power',156)
label(8,141,'LOCAL PRIME DATA',ink,9,True)
label(449,141,'Lengths in consecutive prime labels',gray,9,False,'right')
for j,t in enumerate(['First pair, left','First pair, right','Second pair, left','Second pair, right']):
    y=112-28*j
    label(9,y,t,ink,10,j==0)
    rect(109,y-2,35,12,teal)
    if j==0:
        for n in range(1,9):
            rect(109+35*n,y-2,34,12,light)
        label(447,y,'2,304',ink,9,True,'right')
    if j:
        label(151,y,'256',teal,9,True)
line(109,12,142,12,teal,3)
label(149,9,'Short tests',ink)
line(239,12,273,12,light,3)
label(280,9,'Eight additional blocks of 256',ink)
c.save()

rows=list(csv.DictReader(open(root.parent/'tests/distribution.csv')))
c=canvas('metric','Finite counts and a Lebesgue metric calculation',200)
label(12,184,'A    Successes per rank',ink,10,True)
label(248,184,'B    Ranks with a success (%)',ink,10,True)
def plot(offset,lo,hi,rep,val,display):
    coord=lambda k:offset+42+16.8*k
    yy=lambda x:43+(x-lo)*119/(hi-lo)
    for v in (lo,(lo+hi)/2,hi):
        line(coord(0),yy(v),coord(9),yy(v),light,.55)
        label(coord(0)-7,yy(v)-3,display(v),gray,8,False,'right')
    c.setDash(3,2)
    line(coord(0),yy(rep),coord(9),yy(rep),red,1.25)
    c.setDash()
    for k,row in enumerate(rows):
        x,y=coord(k),yy(val(row))
        if k:line(s,t,x,y,teal,1.2)
        s,t=x,y
        dot(x,y,teal,2.6)
        label(x,29,str(k+10),gray,8,False,'center')
    label(coord(4.5),15,'Binary exponent of the starting rank',gray,8.5,False,'center')
plot(6,3.96,4.10,4,lambda r:int(r['ordered_pairs'])/int(r['lower_rank']),lambda v:f'{v:.2f}')
plot(243,97.5,99.1,100*(1-math.exp(-4)),lambda r:100*int(r['active_ranks'])/int(r['lower_rank']),lambda v:f'{v:.1f}')
c.save()

c=canvas('mask','Local editing intervals for exact integer defects',151)
label(12,134,'ONE PAIR OF ORDERS',ink,9,True)
label(448,134,'Schematic. Both tails are literal after the edit.',gray,9,False,'right')
for y,a,b,title in [(94,116,413,'List E'),(51,175,368,'List F')]:
    label(9,y,title,ink,10,True)
    rect(50,y-3,a-50,15,light)
    rect(a,y-3,b-a,15,wash)
    line(b,y+4.5,450,y+4.5,gray,1.2)
    if y==94:rect(a,y-3,4,15,red)
    label((a+b)/2,y,'Choose e deletions' if y==94 else 'Choose f deletions',teal,9.5,True,'center')
for x,low,high,t in [(116,43,112,'r'),(175,43,75,'r + L'),(368,43,75,'r + e + f - 1'),(413,85,112,'r + 2e')]:
    line(x,low,x,high,ink,.6)
    label(x,high+4,t,ink,8,False,'center')
rect(52,14,22,8,light)
label(80,14,'Mandatory prefix',gray,9)
rect(224,14,5,8,red)
label(236,14,'Mandatory first deletion',gray,9)
c.save()
