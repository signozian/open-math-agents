"""All windows at each tabulated scale, summed over the entire menu."""
from control import factor,word,read,odd_count,primes,gaps,Counter
from pathlib import Path
from fractions import Fraction
import sys

def all_windows(Q,g):
    k=6*Q
    V=1<<k
    T=4<<Q
    a=factor(Q)
    z=word(g,1,k)%V
    fs=[]
    for i in range(16*Q):
        u=a*z%V
        if i%211==0:
            assert z==word(g,i+1,k)%V
            assert odd_count(200,V,u)==sum(read(t*u,V)%2 for t in range(1,201))
        h=odd_count(T,V,u)
        assert 0<=h<=T
        fs.append((g[i+k],h,read(u,V)%2))
        z=(2*z+g[i+k+1])%V
    bins=Counter()
    odd=Counter()
    unit=Counter()
    ref=lost=one=0
    def change(x,d):
        nonlocal ref,lost,one
        v,c,u=x
        n=bins[v]
        ref-=n*n
        lost-=n*odd[v]
        one-=n*unit[v]
        n+=d
        bins[v]=n
        odd[v]+=d*c
        unit[v]+=d*u
        ref+=n*n
        lost+=n*odd[v]
        one+=n*unit[v]
    for j in range(Q):change(fs[j],1)
    for r in range(15*Q+1):
        if r:
            change(fs[r-1],-1)
            change(fs[r+Q-1],1)
        assert ref>=Q and 0<=lost<=ref*T and 0<=one<=ref
        if r%(2*Q)==0:
            rows=fs[r:r+Q]
            cc=Counter(v for v,h,c in rows)
            assert ref==sum(v*v for v in cc.values())
            assert lost==sum(cc[v]*h for v,h,c in rows)
            assert one==sum(cc[v]*c for v,h,c in rows)
        yield r,ref,ref*T-lost,ref-one

def compute(Q,g):
    T=4<<Q
    rows=list(all_windows(Q,g))
    best=min(rows,key=lambda row:Fraction(row[2],row[1]))
    worst=max(rows,key=lambda row:Fraction(row[2],row[1]))
    r,U,A,o=best
    w,W,B,v=worst
    passing=sum(16*a<=15*n*T for i,n,a,b in rows)
    active=sum(16*b<=15*n for i,n,a,b in rows)
    return (Q,factor(Q),T,len(rows),passing,active,r,U,A,w,W,B)

def run():
    yield 'scale,factor,menu,windows,passing,first_slot_passing,min_start,min_reference,min_hits,max_start,max_reference,max_hits'
    gs=gaps(primes(23*512+3))
    for Q in [32,48,64,96,128,192,256,384,512]:
        out=compute(Q,gs)
        assert out[4]>0 and out[5]>0
        yield ','.join(map(str,out))
    ctrl=compute(32,[2]*800)
    assert ctrl[4]==ctrl[5]==0

if __name__=='__main__':
    lines=[]
    for row in run():
        lines.append(row)
        print(row,flush=True)
    text='\n'.join(lines)+'\n'
    path=Path(__file__).with_suffix('.csv')
    if '--write' in sys.argv:path.write_text(text)
    else:assert text==path.read_text()
