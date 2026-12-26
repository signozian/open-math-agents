"""Verify finite witnesses for words in two fully ordered infinite lists."""
import csv
from pathlib import Path
from fractions import Fraction as Q


def verify():
    rows = list(csv.DictReader((Path(__file__).parent/'witnesses.csv').open()))
    bound = 75000
    omega = bytearray(bound+1)
    for p in range(2, bound+1):
        if omega[p] == 0:
            q = p
            while q <= bound:
                for j in range(q, bound+1, q):
                    omega[j] += 1
                q *= p
    seq = {R:[n for n in range(2,bound+1) if omega[n] <= R] for R in (1,2)}
    seen = set()
    for row in rows:
        R,n,x,r,h,b,P,c,k,l,m,D,E,F = map(int, row.values())
        a = seq[R]
        assert 0 <= n and n+b+k+l+m <= len(a)
        assert a[n] == x and 32768 <= x < 65536
        assert 1 <= r <= 5 and 0 <= h < 2**r and min(b,k,l,m) > 0
        key = R,r,h
        assert key not in seen
        seen.add(key)
        assert c >= 0
        code = 0
        for t in a[n:n+b]:
            code = 2*code+t
        assert (code+c)%(2**b) == 0
        assert 2**r*(P-c) == 2**b*(h+Q(1,2))
        at = n+b
        for count, limit in [(k,D),(l,E),(m,F)]:
            assert max(abs(t-P) for t in a[at:at+count]) == limit
            at += count
        cap = 17*((at+2)**2+2*(at+2)+3)
        error = D+(E+(F+Q(cap+abs(P),2**m))/2**l)/2**k
        assert 4*2**r*error <= 2**b
        # Cross-check with direct partial sums, retaining the full
        # remaining interval rather than reducing a floating approximation.
        low = sum(Q(t,2**(j+1)) for j,t in enumerate(a[n:at]))
        upper = low+Q(cap,2**(at-n))
        z = low//1
        assert h+Q(1,4) <= 2**r*(low-z) <= 2**r*(upper-z) <= h+Q(3,4)
    assert seen == {(R,r,h) for R in (1,2) for r in range(1,6) for h in range(2**r)}
    print(f'{len(seen)} exact certificates across both lists. All words of lengths 1 to 5 passed.')


if __name__ == '__main__':
    verify()
