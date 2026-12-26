"""Recompute the finite prime samples and all residue tests with integers."""
import csv
import io
from math import isqrt
from pathlib import Path
import sys

ROOT = Path(__file__).parent
DENOMINATORS = (1, 3, 5, 7, 19)
BANDS = range(9, 19)


def primes(limit):
    sieve = bytearray([1])*(limit+1)
    sieve[:2] = b'\0\0'
    for p in range(2, isqrt(limit)+1):
        if sieve[p]:
            sieve[p*p::p] = bytes((limit-p*p)//p + 1)
    return [i for i, hit in enumerate(sieve) if hit]


def word(p, n, k):
    b = 0
    for i in range(n, n+k):
        b = 2*b + p[i+1] - p[i]
    return b


def cap(i):
    return 17*((i+2)**2+2*(i+2)+3)


def shift(w, p, n, k):
    return 2*w - (p[n+1]-p[n])*(1 << k) + p[n+k+1]-p[n+k]


def study(p, j):
    N = 1 << j
    G = (p[2*N] - p[N] + N-1)//N
    k = 6*G.bit_length()
    r = isqrt(k-1)
    l = 4*j+20
    H = (k-isqrt(k*k.bit_length()//14))*G
    assert p[2*N+k+1+r+l+1] < 2**l
    high = bad_tail = total = 0
    cover = dict.fromkeys(DENOMINATORS, 0)
    witnesses = {}
    w = word(p, N, k)
    v = word(p, N+k+1+r, l)
    for n in range(N, 2*N):
        # A translation t in [p[n-1], p[n]) has p[n] as its next prime.
        # It contains at least k+r+2 primes if p[n+k+1+r] <= t+H.
        e = n+k+1+r
        ways = p[n]-p[n-1]
        good = max(0, p[n]-max(p[n-1], p[e]-H))
        high += good
        total += ways
        # The recursive upper bound at e is exactly (v+2*cap(e+l))/2**l.
        late = v+2*cap(e+l) > G*(1 << (r+l))
        if late:
            bad_tail += ways
        for d in DENOMINATORS:
            y = (-d*w) % (1 << k)
            if late or y < d*(H+G+1):
                cover[d] += ways
            elif good and d not in witnesses:
                witnesses[d] = [j,d,n,p[n],p[e],p[n]-1,w,y,d*(H+G+1),v,cap(e+l)]
        if n % 4999 == 0:
            assert w == word(p,n,k) and v == word(p,e,l)
        w = shift(w,p,n,k)
        v = shift(v,p,e,l)
    assert total == p[2*N-1]-p[N-1] and high <= total
    assert all(cover[d] >= high or d in witnesses for d in DENOMINATORS)
    return [j,N,G,k,r,l,H,total,high,bad_tail]+list(cover.values()), list(witnesses.values())


def write_or_check(name, rows):
    txt = io.StringIO()
    csv.writer(txt, lineterminator='\n').writerows(rows)
    value = txt.getvalue()
    if sys.argv[1:] == ['--write']:
        (ROOT/name).write_text(value)
    else:
        assert not sys.argv[1:]
    assert (ROOT/name).read_text() == value, name


def run():
    p = primes(9000000)
    rows = [['j','N','G','k','r','l','H','translations','high','late']
            +[f'cover_{d}' for d in DENOMINATORS]]
    witnesses = [['j','d','rank','first_prime','last_observed_prime','translation',
                  'word','terminal_residue','exclusive_limit','future_word','last_cap']]
    for j in BANDS:
        row, certs = study(p,j)
        rows.append(row)
        witnesses.extend(certs)
    write_or_check('bands.csv', rows)
    write_or_check('witnesses.csv', witnesses)
    for j,d,n,first,end,t,w,y,limit,v,upper in witnesses[1:]:
        _,N,G,k,r,l,H,*_ = rows[1+j-min(BANDS)]
        assert N <= n < 2*N and first == p[n] and p[n-1] <= t < first
        assert end == p[n+k+1+r] and end-t <= H
        assert first > t and p[n+k+1+r+l+1] < 2**l
        assert y == (-d*word(p,n,k)) % (1 << k) >= limit == d*(H+G+1)
        e = n+k+1+r
        assert v == word(p,e,l) and upper == cap(e+l)
        assert v+2*upper <= G*(1 << (r+l))
    passes = sum(1 for row in rows[1:] for u in row[10:] if u < row[8])
    print(f'Checked {len(witnesses)-1} individual exclusions and {passes} strict comparisons.')
    print(f'Checked {sum(row[7] for row in rows[1:])} translations on {len(BANDS)} bands.')


if __name__ == '__main__':
    run()
