"""Census at an integral shift and independent controls of known period."""
import csv
from collections import Counter
from io import StringIO
from math import comb, isqrt, gcd
from pathlib import Path
import sys


def table(name, rows):
    if not __debug__:
        raise RuntimeError('Enable Python assertions.')
    output = StringIO()
    csv.writer(output, lineterminator='\n').writerows(rows)
    path = Path(__file__).with_name(name)
    data = output.getvalue().encode()
    if sys.argv[1:] == ['--write']:
        path.write_bytes(data)
    else:
        assert not sys.argv[1:] and path.read_bytes() == data, name
    print(f'{name} verified, {len(rows)-1:,} records')


def primes(n):
    bits = bytearray([1])*(n+1)
    bits[:2] = b'\x00\x00'
    for p in range(2, isqrt(n)+1):
        if bits[p]:
            bits[p*p::p] = bytes((n-p*p)//p+1)
    return [j for j, yes in enumerate(bits) if yes]


def word(values):
    out = 0
    for x in values:
        out = 2*out+x
    return out


def counts(labels, m):
    """Horner recurrence on the selected length and the integer numerator."""
    a = [Counter({0:1})] + [Counter() for _ in range(m)]
    n = len(labels)
    for i, p in enumerate(labels, 1):
        for j in range(min(i, m), max(0, m-n+i-1), -1):
            for x, k in a[j-1].items():
                a[j][2*x+p] += k
    assert sum(a[m].values()) == comb(n, m)
    return a[m]


def control(gaps, n):
    a = [3]
    for j in range(1, n):
        a.append(a[-1]+gaps[(j-1)%len(gaps)])
    return a


def census(family, labels, gaps, r):
    k = 10
    N = 11*r
    assert len(labels) >= N and r >= k
    editable = labels[r:r+k]
    full, tail = word(editable), word(labels[r+k:N])
    common = word(labels[:N])
    prec = 1 << (2*r)
    mesh = 1 << (10*r)
    H = k*(labels[4*r]//r+1)
    numer, pre = word(labels[:r]), word(labels[:2*r])
    scale = 1 << (10*r-k)
    if gaps:
        mod = (1 << len(gaps))-1
        j = (r+k)%len(gaps)
        future = labels[r+k]*mod+word(gaps[j:]+gaps[:j])
        d = mod//gcd(mod, future)
    for e in range(1, k+1):
        total = fixed = 0
        case = counts(editable, k-e)
        residue = ((2**e-1)*common) % (1 << (9*r))
        pulse = min(residue, 2**(9*r)-residue) <= prec
        for Z, mult in case.items():
            signed = scale*((Z<<e)-full)+((1<<e)-1)*tail
            u = (signed+mesh//2)//mesh
            accepted = 0 < u <= H and abs(signed-u*mesh) <= prec
            left = ((numer << (k-e))+Z)*scale+tail
            assert (left << e)-common == signed
            cut = ((numer << (k-e))+Z)*2**(r-k)+word(labels[r+k:2*r])
            off = 2**e*(pre-cut)+(u<<r)
            assert signed-u*mesh == (2**e-1)*common-(off << (9*r))
            if gaps:
                diff = ((Z<<e)-full)*mod+((1<<e)-1)*future
                assert accepted == (diff == (u<<k)*mod and 0 < u <= H)
                assert pulse == ((2**e-1)%d == 0)
            if accepted:
                assert pulse
                total += mult
                fixed += mult*(u == 3)
        yield [family,r,k,e,H,int(pulse),total,fixed]


def main():
    ps = primes(40000)
    rows = [['labels','rank','editable','omissions','maximum_shift',
             'pulse','accepted_pairs','shift_three']]
    for r in [10,11,12,13,16,21,31,48,64,96,128,256]:
        rows.extend(census('primes', ps, None, r))
        for gaps in ([3], [2,4], [2,6,4], [6,2,4,8,2]):
            rows.extend(census(f'cycle-{len(gaps)}',control(gaps,11*r),gaps,r))
    assert all(row[-2]==0 for row in rows[1:] if row[0]=='primes')
    assert any(row[-1] > 0 for row in rows[1:])
    table('shifts.csv',rows)


if __name__ == '__main__':
    main()
