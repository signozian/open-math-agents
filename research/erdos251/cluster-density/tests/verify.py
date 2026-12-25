"""Verify the prime blocks and finite estimates. Only Python's standard library is used."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import comb, gcd, isqrt, prod
from pathlib import Path
import csv
import json

if not __debug__:
    raise RuntimeError("Enable Python assertions for this verifier")


def prime_blocks():
    entry = json.loads(Path('examples.json').read_text())
    records = {int(n):v for n,v in entry['certificates'].items()}
    used = set()

    @lru_cache(maxsize=None)
    def check(n):
        assert n > 1
        if n <= 1000:
            assert all(n%d for d in range(2,isqrt(n)+1))
            return
        used.add(n)
        a, factors = records[n]
        assert factors == sorted(set(factors)) and 1 < a < n
        assert pow(a,n-1,n) == 1
        # For every prime divisor ell of n, the order of a mod ell
        # divides n-1 and contains the full q-part for every q | n-1.
        rest = n-1
        for q in factors:
            assert 1 < q < n and rest%q == 0
            check(q)
            while rest%q == 0:
                rest //= q
            assert gcd(pow(a,(n-1)//q,n)-1,n) == 1
        assert rest == 1

    b,r,H = entry['width'],entry['word_length'],entry['span']
    assert (b,r,H) == (3,2,52) and F(11,4)**H < 10**23
    blocks = entry['blocks']
    assert set(map(int,blocks)) == set(range(1<<r))
    composites = 0
    for h,seq in blocks.items():
        assert len(seq)==b+r+1 and seq==sorted(set(seq))
        assert 10**23 < seq[0] and seq[-1] < 2*10**23 and seq[-1]-seq[0]<H
        for n in seq:
            check(n)
        for n in range(seq[0],seq[-1]+1):
            if n not in seq:
                assert pow(2,n-1,n) != 1
                composites += 1
        gaps = [y-x for x,y in zip(seq,seq[1:])]
        def word(g):
            v = 0
            for x in g:
                v = 2*v+x
            return v % (1<<b)
        assert word(gaps[:b]) == int(h)<<(b-r)
        assert all(g%(1<<b)==0 for g in gaps[b:]) and word(gaps[r:])==0
        print(f"{int(h):02b}   {seq[0]}   {gaps}   span {seq[-1]-seq[0]}")
    assert used==set(records)
    print(f"Four blocks, {len(used)} recursive certificates and {composites} composite witnesses passed.")


def truncation():
    def U(n,m):
        return sum((-1)**j * comb(n,j) for j in range(m+1))
    cases=0
    for m in range(0,20,2):
        for n,l in product(range(20),repeat=2):
            u=U(n,m)*U(l,m)-int(n==l==0)
            assert 0 <= (2**(m+1))*u <= 8**n+8**l
            cases+=1
    print(f"Band inequality passed on {cases} count triples.")


def overlap():
    cases = 0
    for n in range(1,12):
        for h,k in product(range(n+1),repeat=2):
            for z in (F(0),F(1,9),F(7,2),F(101)):
                actual=sum(comb(h,r)*comb(n-h,k-r)*(1+z)**r
                           for r in range(min(k,h)+1))
                assert actual <= comb(n,k)*(1+z*k/n)**h
                cases+=1
    print(f"Subset overlap bound passed in {cases} cases.")


def rough_classes():
    # Uniform small rows on odd origins. The step has no odd factors.
    primes = (3,5,7,11)
    modulus = prod(primes)
    unit = F(prod(p-1 for p in primes),modulus)
    checks=0
    for Q in (2,4,16,32):
        for length in (3,6,20,71):
            counts = [sum(gcd(v+Q*i,modulus)==1 for i in range(length)) for v in range(modulus)]
            mean=length*unit
            assert F(sum(counts),modulus)==mean
            assert F(sum(k*k for k in counts),modulus)-mean**2 <= mean
            checks+=len(counts)
    print(f"Small-prime marginal and variance checked over {checks} rows.")


def mixture():
    # Two independently chosen three-site lists with accidental congruences.
    sites = range(7)
    blocks = list(combinations(sites,3))
    primes = (5,7,11,13)
    patterns=list(product(*(range(p) for p in primes)))
    entries=[]
    for A in blocks:
        forbidden=[{(-u)%p for u in A} for p in primes]
        P=prod(F(p-len(T),p) for p,T in zip(primes,forbidden))
        vals=[]
        for row in patterns:
            N=sum(int(x in T) for x,T in zip(row,forbidden))
            b=1-N+comb(N,2)
            assert b>=int(N==0)
            vals.append((N,b))
        assert F(sum(n==0 for n,b in vals),len(vals))==P
        entries.append((P,vals))
    avg=sum((F(sum(v*v for n,v in a),len(a))/p**2 for p,a in entries),F(0))/len(entries)
    marginal=[F(0)]*len(patterns)
    for p,a in entries:
        for i,(n,v) in enumerate(a):
            marginal[i]+=F(v,len(entries))/p
    second=sum(y*y for y in marginal)/len(marginal)
    assert second<avg
    print(f"Exact variance reduction checked with {len(entries)} lists on {len(patterns)} rows.")


def design():
    # Each line pays for the mean, for the largest group and for the
    # few sites needed to place the requested word after the group boundary.
    with Path(__file__).with_name('parameters.csv').open() as file:
        params=list(csv.DictReader(file))
    for row in params:
        eps,alpha,beta,eta,sigma,c,gamma=map(F,(row[k] for k in
            ('epsilon','alpha','beta','eta','sigma','c','gamma')))
        m = int(row['groups'])
        assert 0<alpha<beta<1 and eta>0 and sigma>0 and c>1 and eta+sigma<F(1,4)
        rate=eta*alpha*(4+eps/2)/c
        assert m*gamma<1 and rate>1+m*m*gamma
        assert (rate-1-m*m*gamma)**2*sigma*m>rate**2
    print(f"All {len(params)} rows of design parameters passed.")


if __name__=='__main__':
    prime_blocks()
    truncation()
    overlap()
    rough_classes()
    mixture()
    design()
    print("All finite tests passed.")
