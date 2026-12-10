"""Compute all gaps after 2**256 and the Farey bracket with exact arithmetic."""
from fractions import Fraction
from hashlib import sha256
from pathlib import Path
from math import isqrt
import json
import gmpy2

def farey_neighbours(x, limit):
    # Consecutive continued-fraction convergents, as in limit_denominator.
    a,b,c,d = 0,1,1,0
    n,m=x.numerator,x.denominator
    while m:
        h=n//m
        if b+h*d>limit:
            break
        a,b,c,d=c,d,a+h*c,b+h*d
        n,m=m,n-h*m
    assert m and d
    h=(limit-b)//d
    return sorted([Fraction(a+h*c,b+h*d),Fraction(c,d)])

def generate():
    x=2**256
    k=12288
    p=int(gmpy2.next_prime(x))
    first=p
    gaps=[]
    numerator=0
    for _ in range(k):
        nxt=int(gmpy2.next_prime(p))
        gap=nxt-p
        gaps.append(gap)
        numerator=2*numerator+gap
        p=nxt
    err=100*(p+8)**2
    lo=Fraction(numerator,2**k)
    hi=Fraction(numerator+err,2**k)
    mid=(lo+hi)/2
    # Start near inverse square root of interval width, then reduce if needed.
    limit=isqrt((1<<k)//err)
    while True:
        left,right=farey_neighbours(mid,limit)
        if left<lo<hi<right:
            break
        limit//=2
    lower=left.denominator+right.denominator
    data={'anchor_bits':256,'first_offset':first-x,'gaps':gaps,
          'left':[str(left.numerator),str(left.denominator)],
          'right':[str(right.numerator),str(right.denominator)]}
    path=Path(__file__).with_name('block.json')
    path.write_text(json.dumps(data,separators=(',',':'))+'\n')
    print('gaps',k,'first offset',first-x,'last offset',p-x,'denominator decimal digits',len(str(lower)),'sha256',sha256(path.read_bytes()).hexdigest())

if __name__=='__main__':
    generate()
