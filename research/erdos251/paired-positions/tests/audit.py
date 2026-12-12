"""Reconstruct every listed prime neighborhood using a separate segmented sieve."""
from bisect import bisect_left
from collections import defaultdict
from csv import DictReader
from itertools import combinations
from math import isqrt
from pathlib import Path
import re

HERE=Path(__file__).parent
DEPTH=11
R=DEPTH+1
B=10

def horizon(e):
    return 32+4*((e+8).bit_length()-1)

def admissible(p,e):
    return all((h+1)*(h+2)*(p[e+h+1]-p[e+h])<=2*B*(1<<(h+1)) for h in range(horizon(e)))

def read_ranks(indices,last,full_through):
    """Count all primes, materializing only requested or small ranks."""
    indices=sorted(indices)
    d=isqrt(last)
    prime=bytearray([1])*(d+1)
    prime[:2]=bytes(2)
    for i in range(2,isqrt(d)+1):
        if prime[i]:
            prime[i*i::i]=bytes((d-i*i)//i+1)
    factors=[i for i in range(3,d+1,2) if prime[i]]
    stored={0:2}
    early=[2]
    base=1
    step=1<<20
    marks=re.compile(b"\x01")
    for lo in range(3,last+1,2*step):
        length=min(step,(last-lo)//2+1)
        flags=bytearray([1])*length
        for p in factors:
            if p*p>lo+2*(length-1):
                break
            first=max(p*p,-(-lo//p)*p)
            if first%2==0:
                first+=p
            pos=(first-lo)//2
            if pos<length:
                flags[pos::p]=bytes((length-1-pos)//p+1)
        count=flags.count(1)
        a,b=bisect_left(indices,base),bisect_left(indices,base+count)
        if a<b or base<=full_through:
            block=[lo+2*m.start() for m in marks.finditer(flags)]
            assert len(block)==count
            if base<=full_through:
                assert len(early)==base
                early.extend(block)
            for i in indices[a:b]:
                stored[i]=block[i-base]
        base+=count
    assert len(early)>full_through
    assert all(i in stored for i in indices)
    return stored,early,base

def size(words):
    if not words:
        return 0
    if not words[0] or len(words)==1:
        return 1
    by=defaultdict(list)
    for row in words:
        by[row[0]].append(row[1:])
    opt=[0,0]
    for v,lst in by.items():
        parity=(v//2)%2
        opt[parity]=max(opt[parity],size(lst))
    return sum(opt)

def main():
    rows=[]
    wanted=set()
    with (HERE/"branches.csv").open() as f:
        for record in DictReader(f):
            j,t,count,maximum,end=map(int,(record[k] for k in
                ("j","period","eligible","maximum","last_prime_read")))
            rank=(2<<j)+191
            wanted.add(rank)
            ends=list(map(int,record["end_ranks"].split()))
            assert len(ends)==maximum and len(set(ends))==maximum and count>=maximum
            assert all((1<<j)<=e<(2<<j) and e%t==0 for e in ends)
            for e in ends:
                wanted.update(range(e-R,e+horizon(e)+1))
            rows.append((j,t,count,ends,rank,end))
    assert [(j,t) for j,t,*_ in rows]==[(j,t) for j in range(15,27)
            for t in (1,12,60,420,2520,27720,360360)]
    p,early,n=read_ranks(wanted,rows[-1][-1],(1<<20)+256)
    print("Independently counted",n,"primes with last value",p[rows[-1][-2]])
    distinct=0
    byband={}
    for j,t,count,ends,rank,end in rows:
        assert p[rank]==end
        if j<20:
            if j not in byband:
                byband[j]=[e for e in range(1<<j,2<<j) if admissible(early,e)]
            allowed=[e for e in byband[j] if e%t==0]
            assert len(allowed)==count
            words=[tuple(early[e-h]-early[e-h-1] for h in range(DEPTH)) for e in allowed]
            assert size(words)==len(ends)
        out=[]
        for e in ends:
            assert admissible(p,e)
            offsets=[p[i]-p[e] for i in range(e-R,e)]
            assert all(x%2==0 for x in offsets)
            out.append(offsets)
        for x,y in combinations(out,2):
            changed=[i for i in range(R) if x[i]!=y[i]]
            assert changed and max(changed)>0
            i=max(changed)
            assert (x[i]-y[i])%4==2
        keys={sum(x<<i for i,x in enumerate(reversed(v)))%(1<<R) for v in out}
        assert len(keys)==len(out)
        distinct+=len(keys)
    print("Checked all",len(rows),"certificates and",distinct,"listed rows using the full horizons.")
    print("Recomputed all 35 optimum sizes on bands 15 through 19.")
    assert len(rows[-3][3])==11 and rows[-3][1]==2520
    print("The 2520-period sample on band 26 has",len(rows[-3][3]),"compatible endpoints.")

if __name__=="__main__":
    main()
