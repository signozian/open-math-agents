"""Check the logarithm bounds and independently reconstruct prime-tail intervals."""
from bisect import bisect_left
import csv
from fractions import Fraction as Q
from math import isqrt
from pathlib import Path

HERE=Path(__file__).parent

def log2_bounds():
    # log 2 = 2 atanh(1/3).
    partial=sum(Q(2, (2*i+1)*3**(2*i+1)) for i in range(90))
    upper=partial+Q(2,3**181)*Q(9,8)
    base=12486629536330718
    assert base<partial*2**54<upper*2**54<base+1
    return partial,upper

def sieve(u):
    flags=bytearray([1])*(u+1)
    flags[:2]=bytes(2)
    for i in range(2,isqrt(u)+1):
        if flags[i]:
            flags[i*i::i]=bytes((u-i*i)//i+1)
    return [i for i,x in enumerate(flags) if x]

def main():
    loglo,loghi=log2_bounds()
    rows=list(csv.reader((HERE/"tails.csv").open()))[1:]
    assert len(rows)==18
    assert sum(int(row[1]) for row in rows)==203280221-1900
    assert all(int(row[-4])==0 for row in rows)
    depth=160
    top=23
    stop=1<<(top+1)
    P=sieve(stop+10000)
    g=[b-a for a,b in zip(P,P[1:])]
    n=bisect_left(P,stop)
    assert len(P)>n+depth
    # Compute the 160-gap word from the far end. The final extra gap
    # in the old word is removed before division by two.
    state=sum(g[n+i]<<(depth-i-1) for i in range(depth))
    for j in range(top,13,-1):
        bins=[0]*8
        near=bit=0
        left=bisect_left(P,1<<j)
        count=n-left
        lower=[(j*loglo*x*(1<<depth))//4 for x in (1,2,4,8,12,16,24)]
        upper=[(j*loghi*x*(1<<depth))//4+1 for x in (1,2,4,8,12,16,24)]
        while n>left:
            n-=1
            state=(g[n]<<(depth-1))+(state-g[n+depth])//2
            # This bound uses a different, deliberately larger terminal estimate.
            high=state+100*(P[n+depth]+8)**2
            b=bisect_left(upper,state)
            assert b==len(upper) or high<lower[b]
            bins[b]+=1
            if b==2 and all(u%4==0 and u<j*loglo for u in g[n-1:n+2]):
                near+=1
            if b<=2 and g[n]%16==0:
                bit+=sum(g[n-1-h]<<h for h in range(4))%16==8
        expected=[j,count,*bins,0,near,bit,bins[0]]
        assert expected==list(map(int,rows[j-14])),(expected,rows[j-14])
    print("Independently checked ten complete dyads using 160 gaps per tail.")
    print("All 18 published dyads have zero ambiguous bin assignments.")

if __name__=="__main__":
    main()
