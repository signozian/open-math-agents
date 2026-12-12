"""Exact tests of the finite arithmetic and square identities."""
from fractions import Fraction as Q
from math import gcd, lcm
from itertools import product


def arithmetic(D):
    mu = [0, 1] + [0]*(D-1)
    phi = [0]*(D+1)
    div = [[] for _ in range(D+1)]
    for i in range(1, D+1):
        for j in range(i, D+1, i):
            div[j].append(i)
        if i > 1:
            mu[i] = -sum(mu[x] for x in div[i][:-1])
        phi[i] = i-sum(phi[x] for x in div[i][:-1])
    return mu,phi,div


def coefficients(D):
    """Integer numerator coefficients for the non-centered wave."""
    mu,phi,div = arithmetic(D)
    L = lcm(*range(1,D+1))
    J = sum(mu[i]**2*(L//i) for i in range(1,D+1))
    M = sum(mu[i]**2*phi[i]*(L//i)**2 for i in range(1,D+1))
    w = [0]*(D+1)
    for d in range(1,D+1):
        for x in div[d]:
            w[x] += (L//d)*mu[d]*x*mu[d//x]
    assert w[1] == J and M <= L*J
    assert sum(w[x]*w[y]*(L//lcm(x,y)) for x,y in product(range(1,D+1),repeat=2)) == L*M
    return L,J,M,w


def pulse():
    for a in range(1,11):
        z=Q(a,a+1)
        for D in range(0,40):
            mass=Q(0)
            for g in range(1,51):
                final=z**(D-g) if g<=D else Q(0)
                mass+=final
                assert final-mass/(a+1)==z**D-int(D<g)
    print("Verified 20,000 pulse identities including missed deadlines.")


def periods():
    for D in range(1,15):
        L,J,M,w=coefficients(D)
        mu,phi,div=arithmetic(D)
        sums=[0]*(L+1)
        for i in range(1,D+1):
            for x in range(i,L+1,i):
                sums[x]+=w[i]
        assert sum(v*v-M for v in sums[1:])==0
        for n in range(1,min(320,L)+1):
            c=[0]+[sum(x*mu[d//x] for x in div[d] if n%x==0)
                   for d in range(1,D+1)]
            assert sums[n]==sum(mu[d]*(L//d)*c[d] for d in range(1,D+1))
            for d,e in product(range(1,D+1),repeat=2):
                k=sum(mu[d//x]*mu[e//y]*gcd(x,y)*
                      (lcm(x,y)*int(n%lcm(x,y)==0)-1)
                      for x in div[d] for y in div[e])
                assert k==c[d]*c[e]-phi[d]*int(d==e)
    print("Checked complete periods through D=14 and the pairwise diagonal identity.")



def product_expansion():
    """Square an arbitrary profile by two independent finite algorithms."""
    D=24
    mu,phi,div=arithmetic(D*D)
    sites=[n for n in range(1,D+1) if mu[n]]
    profile={n: Q(1) if n<=10 else Q((D-n)**2,14**2) for n in sites}
    centers={}
    for d,e in product(sites, repeat=2):
        both=gcd(d,e)
        other=d*e//both**2
        for part in div[both]:
            q=other*part
            value=profile[d]*profile[e]
            for p in div[both]:
                if p>1 and len(div[p])==2:
                    value*= Q(2-p,p) if part%p==0 else Q(p-1,p*p)
            centers[q]=centers.get(q,Q(0))+value
    assert centers[1]==sum(profile[d]**2*Q(phi[d],d*d) for d in sites)
    for n in range(1,151):
        def local(q):
            return Q(mu[q],q)*sum(x*mu[q//x] for x in div[q] if n%x==0)
        left=sum(profile[d]*local(d) for d in sites)
        right=sum(centers[q]*local(q) for q in centers)
        assert left*left==right
    print("Verified the coefficient product for 150 integers at cutoff 24.")


def asymptotic_parameters():
    for b in [16,17,101,1925,3851,10000]:
        for u in [b*b, (b+1)**2-1]:
            # Bound the ratios without constructing N=2^j.
            assert 1920*b+5<=1925*b
            for r in [1,2,4,10,100]:
                if b>=2*r:
                    assert 2*r<=b
                if b>=1925*r:
                    assert r*(1920*b+5)<=u
                if b>=1921*r:
                    assert 1920*b+1<=u//r
    for j in range(16,501):
        for a in range(1,j//8+1):
            m=(60*j+a-1)//a
            assert 60*j<=a*m and m<=60*j
            assert 2**(2*m+5)>30*4**m
    print("Checked parameter inequalities and integer rounding at the thresholds.")


if __name__=="__main__":
    pulse()
    periods()
    product_expansion()
    asymptotic_parameters()
