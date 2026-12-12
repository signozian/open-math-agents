"""Exact checks of the coefficients, node weighting and launch conditions."""
from fractions import Fraction as Q
from itertools import product


def constants():
    c=Q(402)+Q(1,400)
    ratio=Q(402)/c
    assert 0<ratio<1
    assert Q(402*802,10**9)<Q(1,400)
    assert Q(401)*c<200000
    assert 402*401+1<=401*c
    assert Q(10**15)*24/10**22 < Q(1,100000)
    assert Q(2,50000)+Q(10**15,10**20)+Q(1,100000)<Q(1,10000)
    assert Q(402,100000)+2*Q(1,400)<Q(1,100)-Q(1,10000)
    assert Q(2,5)*(1+(1-ratio)*200000)<1
    assert c*Q(3,2)<80000*(Q(1,100)-Q(1,10000))
    assert Q(2,10**22)+Q(3,10**22)<Q(1,10**20)
    # Check every active branch of the deterministic comparison.
    eps=Q(1,1000000)
    for signal in (0,1):
        for short,long in [(401,2*eps),(2*eps if signal else 1+eps,1+eps)]:
            assert short+401*long+signal<=c
    assert Q(200000)**2==4*Q(1,100000)*Q(10**15)
    print("Exact inequalities for the finite transition and the final thresholds passed.")


def paths():
    # Finite examples of the discounted recursion. Check explicit enumeration
    # of each weighted path against the recursive sum.
    gamma=Q(402)+Q(1,400)
    weight=(Q(1,402),Q(401,402))
    for n in range(1,11):
        def score(t):
            return Q(3+sum(t),3+len(t))
        def evaluate(path):
            if len(path)==n:return Q(0)
            return score(path)+(evaluate(path+(0,))+401*evaluate(path+(1,)))/gamma
        value=Q()
        scale=Q(1)
        for k in range(n):
            for path in product((0,1),repeat=k):
                value+=scale*weight[1]**sum(path)*weight[0]**(k-sum(path))*score(path)
            scale*=402/gamma
        assert value==evaluate(())
    print("The two ways of computing the mixture agree through ten levels.")


def inequalities():
    # Exercise the sliding estimate including heights that exceed the cutoff.
    for gaps in product(range(1,5),repeat=6):
        x=[0]
        for g in gaps:x.append(x[-1]+g)
        for end in (1,19,815):
            u=[Q(end)]
            for g in reversed(gaps):u.append((u[-1]+g)/2)
            u=u[::-1]
            for first,A,L,H in ((0,6,2,4),(1,12,8,9),(3,7,5,7)):
                def charge(z,v):
                    return sum(t for y,t in zip(x,u) if z<=y<z+v and t<H)
                total=sum(charge(first+a,L) for a in range(A))
                big=charge(first,A+L)
                assert big<=A+L+2*H
                assert total<=L*big<=4*L*A
    print("Sliding charges checked for 12288 finite trajectories.")


if __name__=="__main__":
    constants()
    paths()
    inequalities()
