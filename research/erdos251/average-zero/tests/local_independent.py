"""Recheck the six empty intervals by integer products and sets of residues."""
from csv import DictReader
from pathlib import Path


def independent_primes(n):
    # Trial division uses only previously proved primes.
    out = [2]
    v = 3
    while len(out)<2*n+1:
        for d in out:
            if d*d>v:
                out.append(v)
                break
            if v%d==0:
                break
        v += 2
    return out


def possible(p, n, h, residue, emax, depth):
    # At row j, (k,t) requires the k remaining low letters to solve
    # hW = t modulo 2^k. At most emax omissions can be used.
    top = 1<<depth
    h %= top
    states = {(depth,residue % top)}
    for j in range(depth+emax):
        if not states:
            return False
        term = h*p[n-1-j]
        new = set()
        for k,t in states:
            if j+k-depth<emax:
                new.add((k,t))
            diff = t-term
            if not diff&1:
                if k==1:
                    return True
                new.add((k-1,(diff % (1<<k))//2))
        states = new
    return False


def check(row):
    n = int(row['n'])
    p = independent_primes(n)
    depth = int(row['depth'])
    span = 2**int(row['bits'])
    assert span==1+int(row['length'])
    den = 1<<n
    D = den//(8*p[-1])
    start = span*((7*D)//(10*span))
    assert 2*D<3*start and 4*(start+span)<3*D
    V = sum(x<<(2*n-1-j) for j,x in enumerate(p[n:2*n],n))
    candidates = 0
    largest = -1
    # This run uses increasing m, without grouping by valuation or
    # maintaining a residue across successive multipliers.
    for m in range(start+1,start+span):
        u,r = divmod(V*m,den)
        if 2*r>den:
            u,r = u+1,den-r
        assert r
        pow2 = m&-m
        if r>den//8 or u%pow2:
            continue
        e = 0
        while (r << (e+1))<=den//8:
            e += 1
        assert depth <= n-e-(pow2.bit_length()-1)
        candidates += 1
        largest = max(largest,e)
        assert not possible(p,n,m//pow2,-(u//pow2),e,depth)
    assert candidates==int(row['terminal_candidates'])
    assert largest==int(row['max_omissions'])
    assert int(row['surviving_candidates'])==0
    print(f'Confirmed n={n}, {candidates:,} terminal candidates, no surviving suffix.',flush=True)


def controls():
    p=independent_primes(16)
    for depth in (3,5,7):
        for h in (1,3,17):
            for a in (0,1,2,3):
                from itertools import combinations
                targets=set()
                for chosen in combinations(p[16-depth-a:16],depth):
                    w = sum(x<<j for j,x in enumerate(reversed(chosen)))
                    targets.add(h*w % (1<<depth))
                for r in range(1<<depth):
                    assert possible(p,16,h,r,a,depth)==(r in targets)
    print('Confirmed both outcomes by direct enumeration of small suffixes.',flush=True)


if __name__=='__main__':
    if not __debug__:
        raise SystemExit('Python assertions must be enabled')
    controls()
    with Path(__file__).with_name('local.csv').open() as f:
        for r in DictReader(f):
            check(r)
