"""Check the code transfer with unequal surrounding widths and exhaust small lifts."""
from fractions import Fraction as Q
from itertools import product
from math import floor
from random import Random

def fold(b,series):
    state=0
    for v in series:
        state=b*state+v
    return state

def fraction(x):
    return x-floor(x)

def check_transfer(trials):
    rng=Random(251)
    negative=0
    for _ in range(trials):
        w=rng.randint(1,8)
        b=1<<w
        a,m,z=[rng.randint(1,6) for _ in range(3)]
        widths=[rng.randrange(1,10) for _ in range(a)]+[w]*m+[rng.randrange(1,10) for _ in range(z)]
        p=[101]
        for _ in widths[1:]:
            p.append(p[-1]+2*rng.randint(1,20))
        k=[0]
        for step in widths:
            k.append(k[-1]+step)
        value=sum(Q(x,1<<u) for x,u in zip(p,k[1:]))
        e=a+m
        T=sum(Q(p[i],1<<(k[i+1]-k[e])) for i in range(e,len(p)))
        V=(b-1)*T-p[e]
        negative+=V<0
        D=floor(b**m*fraction(value*(1<<k[a])))
        W=fold(b,[p[i+1]-p[i] for i in range(a,e)])
        corr=floor((b-1)*fraction(value*(1<<k[e])))-floor(V)
        assert W % b**m == ((b-1)*D+corr) % b**m
    assert 0<negative<trials
    print("Exact rational code identities",trials,"including",negative,"negative end corrections.")

def exhaustive(b,m):
    modulus=b**m
    lookup={}
    counts=[0]*modulus
    for a in product(range(1,2*b+1),repeat=m):
        r=fold(b,[2*x for x in a])%modulus
        lift=fold(b,a)%modulus
        assert lift in [r//2, r//2+modulus//2]
        counts[r]+=1
        for i in range(m):
            key=(lift,a[i+1:])
            assert lookup.setdefault(key,a[i]%b)==a[i]%b
    assert all(c==(2**(m+1) if r%2==0 else 0) for r,c in enumerate(counts))
    print("All backward choices verified for radix",b,"length",m,"over",sum(counts),"words.")

if __name__=="__main__":
    check_transfer(4096)
    for pair in [(2,8),(4,5),(8,4),(16,3)]:
        exhaustive(*pair)
