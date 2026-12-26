"""Build and verify finite switches of actual prime labels."""
from fractions import Fraction as Q
from pathlib import Path
from math import isqrt
from functools import lru_cache
import csv
import io
import sys

# Trial division suffices even for the longest instance.
V = 3_000_000_000_001
def sieve(n):
    mask=bytearray([1])*(n+1)
    for p in range(2,isqrt(n)+1):
        if mask[p]:mask[p*p::p]=bytes((n-p*p)//p+1)
    return [p for p in range(2,n+1) if mask[p]]


primes=sieve(isqrt(V))


@lru_cache(None)
def prime(x):
    assert 1<x<=V
    for p in primes:
        if p*p>x: return True
        if x%p==0: return False
    return True


def nearest(r):
    c=int(r)//2*2
    for t in range(1,4001,2):
        for x in (c+t,c-t):
            if 1<x<=V and prime(x): yield x


def value(xs,v):
    for p in reversed(xs):v=(p+v)/2
    return v


def ratios(xs,next_label,end):
    tail=Q(end)
    B=[tail-next_label]
    for a in reversed(xs):
        tail=(tail+a)/2
        B.append(tail-a)
    B.reverse()
    assert min(B[:-1])>0 and B[-1]>=0
    return [y/(2*x) for x,y in zip(B,B[1:])]


def target(t,y):
    return y-(V-y)/(3*(1-Q(2,3)**t))


def build(h):
    p0=next(nearest(V-2_000_000_000_000))
    start=(V+p0)//2
    y=start
    block=[p0]
    for t in range(h,3,-1):
        a=next(nearest(target(t,y)))
        block.append(a)
        y=2*y-a
    for p in nearest(target(3,y)):
        x=2*y-p
        for q in nearest(target(2,x)):
            r=2*(2*x-q)-V
            if prime(r):
                return block+[p,q,r],next(nearest(V-100)),start
    raise ValueError('Increase the search radius')


def verify(h,xs,z,start):
    assert len(xs)==h+1 and all(prime(p) for p in xs+[z])
    assert all(u<v for u,v in zip(xs,xs[1:]+[z])) and z<V
    assert value(xs[:1],Q(V))==value(xs[1:],Q(V))==start
    W=0
    for p in xs[1:]:W=2*W+p
    assert W==2**(h-1)*xs[0]+(2**(h-1)-1)*V
    # The ratio inequalities become affine in the unknown terminal
    # when multiplied by the positive denominator. Both endpoints suffice.
    r=max(ratios(xs,z,z)+ratios(xs,z,V))
    assert Q(1,3)<r<1
    return r


def run():
    report=io.StringIO()
    out=csv.writer(report,lineterminator='\n')
    out.writerow(['insertions','start','terminal','next_label','ratio_num','ratio_den','labels'])
    for h in [4,6,8,10,12,14,16,18,20,22,24,26,28,30]:
        xs,z,start=build(h)
        r=verify(h,xs,z,start)
        out.writerow([h,start,V,z,r.numerator,r.denominator,' '.join(map(str,xs))])
        print(h,'insertions with exact maximum',r,'decimal display',f'{float(r):.9f}')
    filename=Path(__file__).with_name('switches.csv')
    if sys.argv[1:]==['--write']:filename.write_text(report.getvalue())
    assert report.getvalue()==filename.read_text()


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
