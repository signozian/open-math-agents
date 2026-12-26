"""Check a one-sided sparse phase comparison with exact integers."""
import csv
from io import StringIO
from math import isqrt
from pathlib import Path
import sys

from model import correct

FIRST = 1 << 15
COUNT = 1 << 15
K = 28
P = 1 << K
TOP = 12
MULTIPLIERS = (1, 2, 3, 5, 7, 19, 127, 255)


def primes(limit):
    table = bytearray([1])*(limit+1)
    table[:2] = b'\0\0'
    for i in range(2, isqrt(limit)+1):
        if table[i]:
            table[i*i::i] = bytes((limit-i*i)//i+1)
    return [i for i, x in enumerate(table) if x]


def dist(z):
    return min(z % P, (-z) % P)


def sample(p, i):
    # Three address bits, stride one. Marked positions in multiply
    # occupied cells are frozen at the actual prime.
    z = p[i:i+K+1]
    delta = []
    base = W = free = 0
    for j, x in enumerate(z):
        y = (x-1)//2
        center = x
        if (p[i+j-1]-1)//16 != y//8 != (p[i+j+1]-1)//16:
            a, _ = correct(y % 8)
            center = x+2*(a-y%8)
            free += 1
        c = max(1, P >> (j+1)) if j else -(P//2)
        base += c*center
        if j:
            W = 2*W+x-z[j-1]
        gap = c*(x-center)
        if gap % P:
            delta.append(gap)
    assert W == base+sum((max(1, P >> (j+1)) if j else -(P//2)) *
                         (x-anchor(p, i+j)) for j, x in enumerate(z))
    assert (W-base-sum(delta)) % P == 0
    return W, delta, free


def anchor(p, i):
    # Independent description of the nearest codeword for three bits.
    x = p[i]
    start = x - ((x-1) % 16)
    if p[i-1] >= start or p[i+1] < start+16:
        return x
    u = (x-start)//2
    return start + (14 if u.bit_count() >= 2 else 0)


def table():
    p = primes(3_000_000)
    N = FIRST+COUNT+K
    assert len(p) > 2*N and 100*(p[2*N]+8)**2 < 2**N
    sums = {d: [0]*(TOP+1) for d in MULTIPLIERS}
    raw = dict.fromkeys(MULTIPLIERS, 0)
    flexible = 0
    for i in range(FIRST, FIRST+COUNT):
        W, delta, free = sample(p, i)
        flexible += free
        for d in MULTIPLIERS:
            raw[d] += 8*dist(d*W)**2
            # e[j] is P^j times an upper bound on the absolute layer.
            e = [1] + [0]*TOP
            for r, diff in enumerate(delta, 1):
                cap = min(2*P, 7*dist(d*diff))
                for j in range(min(r, TOP), 0, -1):
                    e[j] += cap*e[j-1]
            for j in range(2, TOP+1):
                sums[d][j] += e[j]
    for d in MULTIPLIERS:
        terminal = 7*d*(p[2*N]+1)*P
        for j in range(2, TOP+1):
            margin = (raw[d]-terminal)*P**(j-2) - 2*sums[d][j]
            yield [d, j, COUNT, flexible, K, N, p[2*N], raw[d],
                   terminal, sums[d][j], margin]


def main():
    data = list(table())
    out = StringIO()
    writer = csv.writer(out, lineterminator='\n')
    writer.writerow(('d order starts free_positions gaps rank_cap last_prime '
                     'raw terminal layer margin').split())
    writer.writerows(data)
    path = Path(__file__).with_name('scores.csv')
    if sys.argv[1:] == ['--write']:
        path.write_text(out.getvalue())
    assert path.read_text() == out.getvalue()
    print(f'{len(data)} comparisons on {COUNT} starts with {data[0][3]} flexible positions.')
    print(f'{sum(x[-1] > 0 for x in data)} positive lower margins.')
    print([(d, min([x[1] for x in data if x[0] == d and x[-1] > 0], default=None))
           for d in MULTIPLIERS])


if __name__ == '__main__':
    main()
