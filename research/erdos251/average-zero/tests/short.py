"""Reverse congruence scan independent of the continued fraction algorithm."""
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, prod

from averages import prime_data, examples, members, round_down


def factors(labels,n):
    # Compute the two integer weights for each position directly from gaps.
    # Every term has the common denominator product(d).
    c,d = [],[]
    for i in range(n):
        k = 2*n-i-1
        total = sum((labels[i+1+j]-labels[i+1]) << (k-1-j)
                    for j in range(1,k))-labels[i+1]
        gap = (labels[i+1]-labels[i]) << k
        common = gcd(gap,3*total)
        c.append(gap//common)
        d.append((gap+3*total)//common)
        assert 0<c[-1]<d[-1]
    return c,d


def search(labels,n,lo,hi,lists=False):
    # All intervals in this experiment lie in 1 <= m < 2^n.
    assert 0 < lo <= hi < 1<<n
    V = sum(labels[2*n-1-j]<<j for j in range(n))
    den = 1<<n
    c,d = factors(labels,n)

    @lru_cache(maxsize=None)
    def unconstrained(i,j):
        if j<0 or j>i:
            return 0
        if i==0:
            return 1
        return c[i-1]*unconstrained(i-1,j)+d[i-1]*unconstrained(i-1,j-1)

    @lru_cache(maxsize=None)
    def scan(i,k,residue,free):
        # Choose k low labels from the remaining i. Higher keeps are free.
        if k==0:
            if not lists:
                return comb(i,free),unconstrained(i,free)
            return [(1<<i)-1-sum(1<<j for j in keep)
                    for keep in combinations(range(i),free)]
        if i<k+free:
            return [] if lists else (0,0)
        left = scan(i-1,k,residue,free)
        if lists:
            left = [x | (1<<(i-1)) for x in left]
        else:
            left = left[0],c[i-1]*left[1]
        delta = residue-labels[i-1]
        if delta%2:
            return left
        right = scan(i-1,k-1,(delta>>1)%(1<<(k-1)),free)
        if lists:
            return left+right
        return left[0]+right[0],left[1]+d[i-1]*right[1]

    try:
        for m in range(lo,hi+1):
            a = (m&-m).bit_length()-1
            h = m>>a
            z = (h*V+den//2)//den
            delta = abs(h*V-z*den)
            assert delta
            minimum = (delta-1).bit_length()+3
            if minimum>n-a:
                continue
            res = (-z*pow(h,-1,den))%den
            for r in range(minimum,n-a+1):
                ans = scan(n,r,res % (1<<r),a)
                if (bool(ans) if lists else ans[0]>0):
                    yield m,n-r-a,ans
            if scan.cache_info().currsize>200000:
                scan.cache_clear()
    finally:
        scan.cache_clear()
        unconstrained.cache_clear()


def validate():
    for n in (16,17,18,19,20):
        for kind in ('P','A','B','C'):
            p = examples(kind,n)
            D = (1<<(n-3))//p[2*n]
            actual = {(A,m) for m,e,As in search(p,n,1,D,True) for A in As}
            expected = set(members(p,n))
            assert actual==expected, (n,kind,len(actual),len(expected))
            c,d = factors(p,n)
            price = sum(prod(c[j] if A>>j&1 else d[j] for j in range(n))
                        for A,m in expected)
            totals = list(search(p,n,1,D))
            assert (len(expected),price) == (
                sum(t[0] for _,_,t in totals),sum(t[1] for _,_,t in totals))
    return True


def rows(heights):
    yield 'n,D,total_pairs,upper_half_pairs,distinct_m,first_m,last_m,min_order,max_order,M,upper_half_mean'
    for n in heights:
        p = prime_data(2*n+1)
        D = (1<<(n-3))//p[2*n]
        z = list(search(p,n,1,D))
        m = {t for t,_,_ in z}
        orders = [e for _,e,_ in z]
        den = prod(factors(p,n)[1])
        mean = Fraction(sum(w[1] for _,_,w in z),D*den)
        upper = Fraction(sum(w[1] for t,_,w in z if 2*t>D),(D-D//2)*den)
        yield ','.join(map(str,[n,D,sum(w[0] for _,_,w in z),
            sum(w[0] for t,_,w in z if 2*t>D),len(m),min(m,default=0),max(m,default=0),
            min(orders,default=-1),max(orders,default=-1),
            round_down(mean,22),round_down(upper,22)]))


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions must be enabled')
    for row in rows(range(16,34)):
        print(row,flush=True)
