"""Rational brackets for finite products of infinite-tail weights.

A floating-point estimate only proposes an interval. Directed integer
rounding of the backward heights and products proves both endpoints.
"""
from array import array
from fractions import Fraction
from pathlib import Path
from math import isqrt, log, fsum
import sys
import csv
import io
from itertools import combinations

UNIT=1<<96
GRID=10**9


def labels(n):
    limit=1<<25
    sieve=bytearray([1])*(limit//2)
    sieve[0]=0
    for p in range(3,isqrt(limit)+1,2):
        if sieve[p//2]:
            start=p*p//2
            sieve[start::p]=bytes(1+(len(sieve)-1-start)//p)
    v=array('I',[2])
    for i,b in enumerate(sieve):
        if b:
            v.append(2*i+1)
            if len(v)==n:return v
    raise RuntimeError('Extend the sieve.')


def interval_weights(p,n):
    low,high=0,100*(2*n+2)**2*UNIT
    pairs=[]
    for j in reversed(range(2*n)):
        g=(p[j+1]-p[j])*UNIT
        if j<n:
            l=UNIT*g//(g+3*high)
            u=1+(UNIT*g-1)//(g+3*low)
            assert 0<l<=u<UNIT and u-l<=10
            pairs.append((l,u))
        low=(low+g)//2
        high=(high+g+1)//2
    return pairs[::-1]


def compare(pairs,b,top):
    # The current bound on the product is x*2^e / UNIT.
    part=UNIT*b//GRID if not top else (UNIT*b+GRID-1)//GRID
    x=UNIT
    e=0
    for v in pairs:
        y=x*(part+v[int(top)])
        shift=y.bit_length()-97
        x=(y+((1<<shift)-1 if top else 0))>>shift
        e+=shift-96
    if e>=0:return (x<<e)-UNIT
    return x-(UNIT<<(-e))


def bracket(pairs):
    u=[(a+b)/(2*UNIT) for a,b in pairs]
    a,b=0,GRID
    while b>a+1:
        mid=(a+b)//2
        if fsum(log(x+mid/GRID) for x in u)<0:a=mid
        else:b=mid
    assert compare(pairs,a,True)<0 and compare(pairs,b,False)>0
    assert compare(pairs,750000000,True)<0
    return a,b


def weights(p,n):
    b=[0]*(n+1)
    t=Fraction(0)
    for j in range(2*n-1,-1,-1):
        t=(p[j]+t)/2
        if j<=n:b[j]=t-p[j]
    assert b[-1]>=Fraction(1,4)
    return [(2*x-y)/(2*(x+y)) for x,y in zip(b,b[1:])],b


def benchmark(w,k):
    # At cut i first take the coefficient of degree k-1 on the
    # preceding i-1 slots, then keep the current label. All live
    # coefficients and the running sum have one common denominator.
    b=[1]+[0]*(k-1)
    z=0
    den=1
    for i in range(3*k):
        z+=b[-1]
        a,q=w[i].numerator,w[i].denominator
        den*=q
        z*=q
        b=[a*b[j]+(q*b[j-1] if j else 0) for j in range(k)]
    return Fraction(z,den)


def direct(w,k):
    z=0
    for e in range(2*k+1):
        for comb in combinations(range(k+e-1),e):
            x=1
            for i in comb:x*=w[i]
            z+=x
    return z


def ppm(x):return int(x*10**6)


def report(filename,cols,rows):
    train=io.StringIO()
    f=csv.writer(train,lineterminator='\n')
    f.writerow(cols.split())
    f.writerows(rows)
    path=Path(__file__).with_name(filename)
    if sys.argv[1:]==['--write']:path.write_text(train.getvalue())
    assert path.read_text()==train.getvalue()


def run():
    p=labels(2**19+1)
    pairs=interval_weights(p,2**18)
    steps=[]
    for b in range(6,19):
        n=2**b
        x,y=bracket(pairs[:n])
        steps.append([n,p[n-1],x,y,GRID])
        print('Product root',n,x,y,'over',GRID,flush=True)
    report('profile.csv','length last_prime numerator_low numerator_high denominator',steps)
    rows=[]
    for k in [2,3,4,5,8,12,16,20,24,32,48,64,80,96,128]:
        n=4*k
        w,b=weights(p,n)
        F=benchmark(w,k)
        if k<=5: assert F==direct(w,k)
        pool=F-1
        assert pool>0
        rows.append([k,n,ppm(pool),ppm(pool/(2*k+1)),int((1+4*max(b[:3*k+1]))*10**6)])
    report('dyadic.csv','k n benchmark_millionths_floor shift_floor_millionths prefix_factor_millionths_floor',rows)
    print('Integer products and stopping sums passed.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
