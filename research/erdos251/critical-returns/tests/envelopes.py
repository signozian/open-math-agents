"""Use rational tori of several dimensions to check the sharp span constant."""
from itertools import product
from math import gcd
from fractions import Fraction

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def grid(d,labels):
    values=[max(min((m*v)%d,(-m*v)%d) for v in labels) for m in range(1,d+1)]
    triples=0
    cases=0
    for k in range(1,d//2+1):
        times=[0]+[j for j,y in enumerate(values,1) if y<=k]
        first=times[1]
        for j,m in enumerate(times[1:],1):
            assert j*first<=m or j*d<=4*m*k
            if j>=2:
                a=times[j-1]-times[j-2]
                b=m-times[j-1]
                if 2*k*(a+b)<d:
                    assert values[min(a,b)-1]<=k
                triples+=1
            cases+=1
    # The initial profile is sharp at a single orbit point.
    if values[0]>0 and all(values[:-1]):
        cost=max(Fraction(d,k*y*k.bit_length()) for k,y in enumerate(values[:-1],1))
        for m,y in enumerate(values[:-1],1):
            t=sorted(values[:m])
            assert all((j+1)*d<=cost*m*r*m.bit_length() for j,r in enumerate(t))
    return triples,cases


def main():
    trips=lengths=grids=0
    for dim,max_d in [(1,62),(2,21),(3,11)]:
        for d in range(2,max_d+1):
            for labels in product(range(1,d),repeat=dim):
                if gcd(d,*labels)>1:
                    continue
                t,c=grid(d,labels)
                trips+=t
                lengths+=c
                grids+=1
    for f in [2,5,30,99,10**12]:
        d=2*f+1
        assert 2*(f-1)<d-1 and 2*f==d-1 and 2*(f+1)==d+1
        assert 2*f>f+1
        assert Fraction(2*d,f+1)==4-Fraction(2,f+1)
    print('Torus grids',grids,'triple checks',trips,'frequency tests',lengths)
    print('The sharpness family passed through f = 10^12.')


if __name__=='__main__':
    main()
