"""Finite tests of the congruence, moment and disjointness identities.
All combinatorial comparisons use integers or fractions. Decimal arithmetic
is used only for the open inequalities in the parameter schedule.
"""
from decimal import Decimal as D, getcontext
from fractions import Fraction as F
from itertools import product, combinations
from math import comb, factorial, prod
from functools import lru_cache

getcontext().prec = 60


def check_schedule():
    eta, c, alpha, nu = map(D, ('.2498','1.0005','.995','.998'))
    rho, kappa = D('.999'), D('.9995')
    b0, t, delta = D('.313'), D(1), D('.002')
    x = eta*alpha*D(2).ln()/c
    b = b0+x*(1+t)**2
    cost = b0+2*(1+delta)*x*t*t
    bstar = D('.9965')
    eps, gamma = D('.0001'), D('.00005')
    assert 2*eta < D('.5') and 1 < c and 0 < alpha < bstar < nu < rho < kappa < 1
    assert b > D('1.00178') and cost < D('.65809') and cost + gamma < D('.66')
    d = [bstar*i/1024 for i in range(1025)] + [b]
    widths = [v-u for u,v in zip(d,d[1:])]
    assert all(w < (nu-alpha)/2 for w in widths[:-1])
    assert gamma < eps and 6*eps < min(nu-bstar,bstar-alpha,nu-alpha,b-1,*widths)
    exps = [nu-gamma-v-eps+max(0,u-2*eps) for u,v in zip(d,d[1:-1])]
    assert min(*exps,bstar-2*eps)>alpha
    assert 1-D('.497')*D(2).ln()<D('.66')
    print(f'1025 groups: final exponent {b:.12f}, core-free cost {cost:.12f}')


def check_word():
    # Real arithmetic of the prefix is tested against the modular formula.
    # These are artificial ordered positions and a positive tail.
    seen = 0
    for r in range(1,14):
        m = r+1
        M = 3 << m
        for code in range(1<<r):
            e0 = (2*code * pow(3,-1,1<<m)%(1<<m))*3
            assert e0%3 == 0 and 0<=e0<M and e0%(1<<m) == 2*code
            fixed = [M*(i*i-10**6) for i in range(m)]
            fixed[-1] += e0
            before = [-(1 << (m+13))*j for j in (20,13,9,6,4,3,2,1)]
            after = [0,2,4,8,12,16,24,30,44]
            slots = fixed+before+after
            assert all(i<j for i,j in zip(slots,slots[1:]))
            K=len(slots)
            exit_position = 102
            exit_height = F(157,7)
            direct = sum(F(x,1<<(i+1)) for i,x in enumerate(slots))
            direct += (exit_position + exit_height)/(1<<K)
            folded=exit_height + exit_position
            for y in reversed(slots):
                folded=(y+folded)/2
            assert direct == folded
            residue=sum(F(x%(1<<(i+1)),1<<(i+1)) for i,x in enumerate(slots))
            true = residue + (exit_position+exit_height)/(1<<K)
            assert true == direct%1 and code < true*(1<<r)<code+1
            seen+=1
    print('strict packet residue and cylinder identities:',seen)


def falling(n,k):
    return prod(range(n-k+1,n+1))


def charlier(y,M,t,lam):
    return sum(t**j*sum((F(-lam)**(j-i))*comb(y,i)/factorial(j-i)
                        for i in range(min(y,j)+1)) for j in range(M+1))


def bivariate(M,t,lam,U,r,fac):
    # Direct extraction using (z+w+zw)^j via a finite multinomial sum.
    total=F()
    for j in range(2*M+1):
        for a in range(j+1):
            for b in range(j+1-a):
                c=j-a-b
                value=fac[U+r+j]/(factorial(a)*factorial(b)*factorial(c))
                def part(u):
                    return sum(t**(u+i+k)*comb(r,i)*(-lam)**k/factorial(k)
                               for i in range(r+1) for k in range(M-u-i+1))
                total+=value*part(a+c)*part(b+c)
    return total


def check_tilt():
    tests = 0
    for lam, t in [(F(8,3),F(1)),(F(7,5),F(5,4))]:
        for M in range(5):
            prob = [F((i+1)**2, sum((j+1)**2 for j in range(19))) for i in range(19)]
            fac=[sum(p*falling(i,j) for i,p in enumerate(prob)) for j in range(20)]
            pois=[lam**j for j in range(20)]
            for U,r in product(range(4),range(3)):
                direct=sum(prob[i]*falling(i,U+r)*charlier(i-U,M,t,lam)**2
                           for i in range(U,len(prob)))
                assert direct==bivariate(M,t,lam,U,r,fac)
                expected=lam**(U+r)*sum((lam*t*t)**k/factorial(k)*
                    sum(comb(r,i)*t**i for i in range(min(M-k,r)+1))**2 for k in range(M+1))
                assert expected == bivariate(M,t,lam,U,r,pois)
                tests+=2
    print('factorial reweighting and Poisson truncations:',tests)


def check_component():
    # A finite disjointness partition and its connected-graph expansion.
    p=(7,11,13,17)
    labels=tuple(range(5))
    laws=[
        [(set(),F(1,2)),({p[i%4]},F(1,3)),({p[(i+1)%4],p[(i+2)%4]},F(1,6))]
        for i in labels]
    laws[0]=[({p[0],p[3]},F(1))]
    @lru_cache(None)
    def Z(v):
        return sum(prod(w for s,w in choice)
            for choice in product(*(laws[i] for i in v))
            if all(not (a[0] & b[0]) for a,b in combinations(choice,2)))
    @lru_cache(None)
    def C(v):
        value=F()
        for choice in product(*(laws[i] for i in v)):
            edges=[(a,b) for a,b in combinations(range(len(v)),2) if choice[a][0]&choice[b][0]]
            for count in range(len(v)-1,len(edges)+1):
                for sub in combinations(edges,count):
                    nodes={0}
                    for _ in range(len(v)):
                        for a,b in sub:
                            if a in nodes or b in nodes: nodes.update((a,b))
                    if len(nodes)==len(v):
                        value+=(-1)**count*prod(w for s,w in choice)
        return value
    tests=0
    for root in labels:
        others=tuple(i for i in labels if i!=root)
        for k in range(5):
            for V in combinations(others,k):
                rhs=Z(V)
                for j in range(1,k+1):
                    for J in combinations(V,j):
                        rhs+=C(tuple(sorted((root,)+J)))*Z(tuple(i for i in V if i not in J))
                assert rhs==Z(tuple(sorted((root,)+V)))
                tests+=1
    print('connected-component insertion identities:',tests)


if __name__=='__main__':
    check_schedule()
    check_word()
    check_tilt()
    check_component()
