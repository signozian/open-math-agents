"""Common right endpoint within each folded pair. No auxiliary prime data."""
from pathlib import Path
from control import *
import sys

def counts(gs,N,r):
    L=2*factor(N)
    b=4*N.bit_length()
    q,v=1<<b,1<<r
    assert r>b and L>6
    D={}
    ref=Counter()
    w=word(gs,2*N-1,r)
    correction=0
    for i in range(2*N-1,N-1,-1):
        if i<2*N-1:
            assert w%2==gs[i+r]%2
            w=(w-gs[i+r])//2+(gs[i]<<(r-1))
        small=w-(gs[i]<<(r-1))
        x=L*w
        y=L*small
        d=2*center(x,v-1)-center(y,v//2-1)-center(x,q)
        if i%233==0:
            assert w==word(gs,i,r) and small==word(gs,i+1,r-1)
        diff=center(d-L*gs[i],q)
        assert abs(diff)<=3
        correction=max(correction,abs(diff))
        if d not in D:D[d]=[gs[i],0]
        assert D[d][0]==gs[i]
        D[d][1]+=1
        ref[gs[i]]+=1
    C=sum(n*n for u,n in D.values())
    R=sum(n*n for n in ref.values())
    assert N<=C<=R
    return (N,r,b,L,len(D),correction,C,R)

def run():
    yield 'lower_rank,length,low_bits,multiplier,distinct,max_correction,observed,reference'
    ps=primes(10*4096)
    gs=gaps(ps)
    for s in range(7,13):
        N=1<<s
        b=4*N.bit_length()
        for r in (b+1,b+4,b+8,b+16,6*N):
            row=counts(gs,N,r)
            yield ','.join(map(str,row))
    for s in range(7,13):
        N=1<<s
        b=4*N.bit_length()
        for r in (b+1,b+4,b+8,b+16,6*N):
            ctrl=counts([2]*(9*N),N,r)
            assert ctrl[-2]==ctrl[-1]==N*N

if __name__=='__main__':
    lines=list(run())
    text='\n'.join(lines)+'\n'
    print(text,end='')
    path=Path(__file__).with_suffix('.csv')
    if '--write' in sys.argv:path.write_text(text)
    else:assert path.read_text()==text
