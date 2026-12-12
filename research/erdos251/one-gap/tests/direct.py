"""Independent finite checks from an elementary sieve and exact binary comparisons."""

import argparse
import csv
from math import isqrt
from pathlib import Path

HERE=Path(__file__).parent

def primes_count(count):
    bound=32*count
    sieve=bytearray([1])*(bound+1)
    sieve[:2]=bytes(2)
    for p in range(2,isqrt(bound)+1):
        if sieve[p]:
            sieve[p*p::p]=bytes(1+(bound-p*p)//p)
    primes=[]
    for n,b in enumerate(sieve):
        if b:
            primes.append(n)
            if len(primes)==count:
                return primes
    raise ArithmeticError("candidate bound too small")

def log2(n):
    return max(0,n.bit_length()-1)

def factor(n):
    bound=1+log2(log2(n))
    f,i=1,2
    while (f*i)**2<=bound:
        f*=i
        i+=1
    return f

def past(g,e):
    a=g[e-1]
    limit=0
    for r in range(e):
        v=(r+2)*(r+3)*a
        if 1<<r>v:
            # From r=1 the ratio 2^r / ((r+2)(r+3)) increases.
            break
        if all(g[e-1-s]<<s <= v for s in range(r,-1,-1)):
            limit=v
            lag=r
    c=8*factor(e)**2*factor(e+1)
    k=min(e,log2(c*limit))
    w=sum(g[e-1-r]<<r for r in range(k))
    return k,lag,w

def future(g,e):
    J=32+4*log2(e+8)
    # Check all J gaps. Return the first maximizing offset in a tie.
    best=hmax=0
    for h in range(J):
        v=((h+1)*(h+2)*g[e+h])<<(J-h-1)
        if v>best:
            best,hmax=v,h
    return best,J,hmax

def measure(P,g,j):
    n=1<<j
    k0=log2(j)+log2(1+log2(j))+4
    q=1<<k0
    counts=[0]*(3*(q+1))
    depth=[]
    lag=[]
    argmax=[]
    weak=strong=every=0
    d=factor(n//2)
    for e in range(n,2*n):
        assert d==factor(e//2)
        k,r,w=past(g,e)
        b,J,h=future(g,e)
        depth.append(k)
        lag.append(r)
        argmax.append(h)
        Q=1<<k
        residue=Q-(d*w%Q)
        weak+=residue<<J>d*b
        strong+=residue<<J>d*d*b
        every+=all((Q-(m*w%Q))<<J>d*m*b for m in range(1,d+1) if d%m==0)
        # Recompute the fixed-width forecast independently.
        w0=0
        for i in range(e-k0,e):
            w0=2*w0+P[i+1]-P[i]
        start=q-(2*w0%q)
        end=start-g[e]
        counts[3*start+2]+=1
        counts[3*max(end,0)+1]+=1
        if end>=0:
            counts[3*end]+=1
    return ([j,n,P[n],P[2*n],d,weak,strong,every,sum(depth),max(depth),
             sum(lag),max(lag),sum(argmax),max(argmax)],
            [j,k0,P[2*n]-P[n]]+counts)

def coverage(P,g,lo,hi):
    # The proof uses two final successes. In this finite check the
    # search ends at n, with the global exclusion supplied by Lean.
    for n in range(lo,hi):
        c=8*factor(n)**2*factor(n+1)
        ell=max(j for j in range(1,n+1) if 1<<j<=c*g[n+j-1])
        k=max(j for j in range(ell,n+1)
              if 1<<j<=c*(j-ell+1)*(j-ell+2)*g[n+j-1])
        e=n+k
        depth,_,_=past(g,e)
        cap,J,_=future(g,e)
        assert k<=depth and c*cap<=1<<(k+J)
        assert P[e+J]-P[e]==sum(g[e:e+J])

def main():
    parser=argparse.ArgumentParser()
    parser.add_argument("--through",type=int,default=17)
    args=parser.parse_args()
    assert 10<=args.through<=21
    p=primes_count((2<<args.through)+256)
    g=[b-a for a,b in zip(p,p[1:])]
    coverage(p,g,128,1024)
    print("Both last-hit searches and cap comparison checked at 896 starting ranks.")
    with (HERE/"one-gap.csv").open() as f:
        rows=list(csv.reader(f))[1:]
    hist=(HERE/"score-counts.txt").read_text().splitlines()
    assert len(rows)==len(hist)==21
    for j in range(8,args.through+1):
        row,count=measure(p,g,j)
        assert list(map(int,rows[j-8]))==row,j
        assert list(map(int,hist[j-8].split()))==count,j
        print("Verified band",j,"using all",row[1],"ranks and the full future horizon.")
    assert sum(int(x[1]) for x in rows)==(1<<29)-256
    assert all(int(x[6])==int(x[7])<=int(x[5]) for x in rows)
    print("Number of bands in the independent computation",args.through-7)

if __name__=="__main__":
    main()
