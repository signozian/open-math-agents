"""Exact maximum over all positive odd denominators at shift zero."""
from fractions import Fraction as Q
from math import prod
from profile import labels,weights,ppm,report

counter=[7,11,61,83,193,197,241,257,263,269,307,311,317,337,373,397]


def numerator(xs):
    z=0
    for x in xs:z=2*z+x
    return z


def verify_one(p,n,w,d):
    """Direct scan for the proposed maximizing odd denominator."""
    V=numerator(p[n:2*n])
    def tree(i,j,W,z):
        if i==n:
            base=1<<(n+j)
            a=d*((W<<n)+V)%base
            return z if (8<<n)*min(a,base-a)<=base else 0
        return (tree(i+1,j+1,2*W+p[i],z*w[i].denominator)+
                tree(i+1,j,W,z*w[i].numerator))
    return tree(0,0,0,1)


def table(p,n):
    w,b=weights(p,n)
    q=prod(z.denominator for z in w)
    a=[1]
    low=[{0:1},{},{}]
    for i in range(n):
        x=p[i]
        A,B=w[i].numerator,w[i].denominator
        mask=(2<<i)-1
        # For an omission, retain the old residue class. A keep
        # appends a binary digit and restricts the new parity.
        new=[A*z for z in a]*2
        for j,v in enumerate(a):
            new[(2*j+x)&mask]+=B*v
        a=new
        small=[]
        for kept in range(3):
            q0={k:A*t for k,t in low[kept].items()}
            if kept:
                for y,z in low[kept-1].items():
                    t=(2*y+x)%(1<<kept)
                    q0[t]=q0.get(t,0)+B*z
            small.append(q0)
        low=small
    # Fewer than three retained labels in the first half leave
    # an odd integer strictly closer than one to a multiple of 2^n.
    part=[sum(low[j].get(t%(1<<j),0) for j in range(3)) for t in range(4)]
    W=numerator(p[:n])%(1<<n)
    for t in range(len(a)):a[t]-=part[t%4]
    best=max(a)
    alpha=a.index(best)
    witness=pow((alpha<<n)+numerator(p[n:2*n]),-1,1<<(2*n))
    assert witness%2 and verify_one(p,n,w,witness)==best
    assert min(a)>=0
    return [n,W,alpha,witness,ppm(Q(best,q)),ppm(Q(a[W],q))]


def run():
    p=labels(64)
    rows=[]
    for n in range(5,21):
        row=table(p,n)
        assert row[1]==row[2]
        rows.append(['primes']+row)
    row=table(counter,8)
    assert all(x in labels(90) for x in counter)
    assert row[1:3]==[15,111] and row[4]>row[5]
    rows.append(['sublist']+row)
    report('odd.csv','input n original maximizing odd_witness maximum_millionths_floor original_millionths_floor',rows)
    print('Odd denominator maxima verified at 16 lengths and on the counterexample.')


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable Python assertions.')
    run()
