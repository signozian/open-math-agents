"""Recompute the residues from prime positions, independently of gap folds."""
from fractions import Fraction as Q
import csv
from math import factorial
from pathlib import Path
from direct import least_factors


def verify_row(r,P,lf,ordered):
    j=int(r['j'])
    bits=int(r['bits'])
    N=1<<j
    u=j.bit_length()-1
    k=u+(u+1).bit_length()+3
    d=max(factorial(i) for i in range(10) if factorial(i)**2<=u+1)
    delta=P[2*N]-P[N]
    q=1<<k
    actual_k=k+bits-2
    if r['schedule']=='adaptive':
        z=ordered[delta-((109 if bits==2 else 141)*N)//100-1]
        b=d*((50*q*N)//(219*delta*d))
    else:
        z=1<<(12*j//25 if bits==2 else 2*j//5)
        b=d*max(1,(25*q)//(76*j*d))
    assert (actual_k,b,z)==tuple(int(r[key]) for key in ('k','multiplier','cutoff'))
    count=flags=surv=prim=0
    for e in range(N,2*N):
        prior=sum(P[e-i]<<i for i in range(actual_k))
        for n in range(P[e]+1,P[e+1]+1):
            # Only the preceding primes enter this expression.
            code=(-b*(n+prior))%(1<<actual_k)
            yes=code>>(actual_k-bits)==0
            count+=lf[n]>z
            flags+=yes
            surv+=yes and lf[n]>z
            prim+=yes and n==P[e+1]
    result=(delta,count,flags,surv,prim)
    assert result==tuple(int(r[key]) for key in
        ('integers','survivors','all_yes','survivor_yes','prime_yes'))


def study():
    lf=least_factors(1800000)
    P=[i for i in range(2,len(lf)) if lf[i]==i]
    with Path('prefix.csv').open() as f:
        rows=list(csv.DictReader(f))
    assert len(rows)==84
    for j in range(8,29):
        block=[r for r in rows if int(r['j'])==j]
        assert len(block)==4
        N=1<<j
        if j<=16:
            ordered=sorted(lf[P[N]+1:P[2*N]+1])
        for r in block:
            assert int(r['ranks'])==N
            assert int(r['prime_yes'])<=int(r['survivor_yes'])<=int(r['all_yes'])
            assert int(r['prime_yes'])<=N<=int(r['survivors'])<=int(r['integers'])
            if r['schedule']=='adaptive':
                assert 100*int(r['survivors'])<=(109 if r['bits']=='2' else 141)*N
            if j<=16:
                verify_row(r,P,lf,ordered)
    print("All 36 leading-bit rows in nine bands agree with the direct position formula.")


def arcs():
    # The following checks complement the proofs for arbitrary real heights.
    for M,margin,cap in ((4,Q(3,50),Q(109,100)),(8,Q(1,40),Q(141,100))):
        gamma=Q(2,M-1)
        assert Q(11,10)*cap*(1+gamma)/2<1
        assert gamma*Q(19,200)-Q(11,8000)>margin
        H=Q(30001,3)
        period=M*H
        c=(H+1)/period
        def value(t):
            r=t%period
            return min(r,H+1)-c*r
        # Probe either side of every endpoint, including noninteger periods.
        for i in range(5):
            for edge in (0,H,H+1,H/2,(H+1)/2,period/2,(period+H+1)/2,period):
                for v in range(-10,11):
                    x=i*period+edge+Q(v,4)
                    if x<0:continue
                    active=int(x%period<H)
                    assert active<=c+value(x+1)-value(x)
                    assert value(2*x)-value(x)<=((1+gamma)/2)*H*active-gamma*H+(gamma-c)*min(x,period)+2
    print("Verified the period boundaries and the two margins in rational arithmetic.")


if __name__=="__main__":
    arcs()
    study()
