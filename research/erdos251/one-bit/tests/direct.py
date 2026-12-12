"""Verify the first nine rank bands with a direct sieve and longer words."""
from array import array
import csv
from math import isqrt, factorial
from pathlib import Path


def least_factors(limit):
    least = array('I', range(limit+1))
    for p in range(2, isqrt(limit)+1):
        if least[p] == p:
            for n in range(p*p, limit+1, p):
                if least[n] == n:
                    least[n] = p
    return least


def audit(rows, j, P, least):
    N = 1 << j
    start, end = P[N], P[2*N]
    span = end-start
    u = j.bit_length()-1
    k = u+(u+1).bit_length()+3
    d = max(factorial(i) for i in range(10) if factorial(i)**2 <= u+1)
    Q = 2**k
    fixed = 1 << (2*j//5)
    lf = least[start+1:end+1]
    # At most floor(3N/2) values may remain strictly above the cutoff.
    cut = sorted(lf)[span-3*N//2-1]
    selected = sum(x>cut for x in lf)
    preset = sum(x>fixed for x in lf)
    assert 2*selected<=3*N<2*sum(x>=cut for x in lf)
    expected = [2*(7*span//(12*N)+1),4*j//5//2*2]
    expected += [c*(span//(12*N)) for c in (12,14,18)]
    expected += [c*(23*j//400) for c in (12,14,18)]
    assert [int(r['width']) for r in rows] == expected
    widths = set(expected)
    counters = {h:[0]*8 for h in widths}
    misses = 0
    for e in range(N,2*N):
        w = sum((P[e-i+1]-P[e-i]) << (i-1) for i in range(1,k+1))
        prediction = (2*(Q-d*w%Q))//d
        gap = P[e+1]-P[e]
        misses += gap>prediction
        # Direct 160-term sum for T_(e+1).
        terminal = e+161
        word = sum((P[l+1]-P[l]) << (terminal-1-l)
                   for l in range(e+1,terminal))
        upper = word+17*(terminal+2)**2+34*(terminal+2)+51
        assert word>>160 == upper>>160
        for n in range(P[e]+1,P[e+1]+1):
            flags = (True,least[n]>cut,least[n]>fixed,least[n]==n)
            x = prediction-(n-P[e])
            y = (word>>160)+P[e+1]-n
            for H in widths:
                vals = counters[H]
                if 0<=x<H:
                    for m,flag in enumerate(flags):
                        vals[m]+=flag
                if y<H:
                    for m,flag in enumerate(flags):
                        vals[4+m]+=flag
    for r in rows:
        meta=[N,start,end,misses,cut,selected,fixed,preset]
        assert list(map(int,list(r.values())[1:9]))==meta
        assert list(map(int,list(r.values())[11:]))==counters[int(r['width'])]


if __name__=="__main__":
    least=least_factors(1800000)
    P=[i for i in range(2,len(least)) if least[i]==i]
    with Path('samples.csv').open() as f:
        rows=list(csv.DictReader(f))
    for j in range(8,17):
        audit([r for r in rows if int(r['j'])==j],j,P,least)
    print("All 72 rows in nine bands agree with the independent 160-gap computation.")
