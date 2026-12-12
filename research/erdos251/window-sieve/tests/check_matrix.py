"""Finite exact test of the active thinning and singleton redistribution.
Uses a step-function discretization of the truncated three-coordinate cube.
The cap here is chosen so that the explicit reserve bound is positive.
"""
from fractions import Fraction as F
from itertools import product,combinations
from math import prod


def masks(n):
    return [frozenset(s) for j in range(n+1) for s in combinations(range(n),j)]


def check():
    n=4
    m=3
    scale=F(1,6)
    b=F(1,3)
    cap=2
    pts=[t for t in product(range(m),repeat=n) if sum(t)<=m-1]
    sub=masks(n)
    # For even an all-active eigenvector, the empty reserve covers the debit.
    full=sum((len(A)-1)*b**len(A)*(1-b)**(n-len(A)) for A in sub if len(A)>cap)
    assert (1-scale/b)>(scale/b)*full
    tests=0
    for x,y in product(pts,repeat=2):
        identity=int(x==y)
        # Thin the commuting projections. P has entries 1/m, I-bP the complement.
        D={A:(scale/b)*prod((b/m if i in A else int(x[i]==y[i])-b/m) for i in range(n))
           for A in sub}
        D[frozenset()]+=(1-scale/b)*identity
        for A in sub:
            if len(A)<=cap: continue
            v=D[A]
            D[A]=F(0)
            for i in A:
                D[frozenset((i,))]+=v
            D[frozenset()]-=(len(A)-1)*v
        assert sum(D.values())==identity
        assert not any(D[A] for A in sub if len(A)>cap)
        for i in range(n):
            target=scale/m*int(all(x[j]==y[j] for j in range(n) if j!=i))
            assert sum(v for A,v in D.items() if i in A)==target
            tests+=1
    print('positive matrix completion, entries tested:',tests)


if __name__=='__main__':
    check()
