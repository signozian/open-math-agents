"""Read the Lean rows as data and check their numerical claims independently."""
import argparse
import csv
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
TOKEN = re.compile(r'\((0x[0-9a-f]+),(0x[0-9a-f]+)\)')
GUARD = 1 << 38


def prime_prefix():
    n = 1 << 20
    sieve = bytearray([1]) * n
    sieve[:2] = b'\0\0'
    for p in range(2, math.isqrt(n - 1) + 1):
        if sieve[p]:
            sieve[p*p::p] = bytes((n - 1 - p*p) // p + 1)
    count = word = last = 0
    for p, ok in enumerate(sieve):
        if ok:
            word = 2 * word + p
            count += 1
            last = p
    assert (count, last, word.bit_length()) == (82025, 1048573, 82027)
    return word


def peaks(word):
    heights = []
    for n in range(65536):
        shift = 82024 - n - 128
        assert (word >> shift) == (word + GUARD) >> shift
        rem = (word >> shift) % (1 << 128)
        heights.append((min(rem, (1 << 128) - rem), n))
    by_size = sorted(heights, reverse=True)
    assert [b for _, b in by_size[:2]] == [57478, 34674]
    assert all(by_size[k][0] > by_size[k + 1][0] + 2 for k in (0, 1))
    for n, floor in [(57478, 4999989950471019005418497619058760),
                     (34674, 4999951434626879604422674557798022)]:
        m = 1 << (82024 - n)
        err = m - word % m
        assert GUARD < err < m // 2
        assert floor * m < 10**34 * (err - GUARD) and 10**34 * err < (floor + 1) * m
        print('Peak at', n, 'has first 34 digits', floor)


def check_pair(word, tail, n, h, b, d):
    # The integer part of 2^n X cancels from the crossed products.
    bits = 82024 - n
    m = 1 << bits
    rem = word & (m - 1)
    if d:
        if not (0 < b and h < b + d):
            return False
        a = (b * rem) >> bits
        c = ((d * rem) >> bits) + 1
        return (c*b == a*d + 1 and
                2*h*(b*rem - a*m) > m and
                2*h*(c*m - d*(rem + GUARD)) > m)
    if not tail:
        return b == 0
    if not 1 <= b <= h:
        return False
    residue = (rem*b) & (m - 1)
    if residue + b*GUARD >= m:
        return False
    bound = min(residue + b*GUARD, m - residue)
    return 1000000*h*bound < 499994*m


def check_route(word, mode):
    late = mode == 'Late'
    lo, limit, panels, expected = ((57478, 65536, 6, 2345) if late
                                   else (34674, 51011, 11, 4711))
    expected_src = (ROOT / 'lean' / (mode + 'Path.lean')).read_text()
    end = int(re.search(r'Cap : ℕ := (0x[0-9a-f]+)', expected_src)[1], 16)
    n, h = lo, 2
    shifts, active = 0, set()
    sample = []
    for j in range(1, panels + 1):
        src = (ROOT / 'lean' / f'{mode}Route{j}.lean').read_text()
        tokens = TOKEN.findall(src)
        assert 0 < len(tokens) <= 2048
        for x, y in tokens:
            b, d = int(x, 16), int(y, 16)
            assert n < limit and check_pair(word, late, n, h, b, d)
            if d:
                if shifts == 0:
                    assert not check_pair(word, late, n, h, 0, d)
                shifts += 1
                active.add(n)
                h = b + d
            else:
                if late and n == lo:
                    assert not check_pair(word, late, n, h, 0, 0)
                if (n - lo) % 64 == 0 or n == limit - 1:
                    sample.append((mode, n, shifts, len(active), h.bit_length(), h))
                n += 1
    assert (n, h, shifts) == (limit, end, expected)
    if late:
        assert end.bit_length() == 1008
    else:
        assert end > 1 << 2048
    print(mode, 'increases', shifts, 'active ranks', len(active), 'final bits', end.bit_length())
    return sample


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--write', action='store_true', help='Regenerate the sampled trajectory table.')
    args = ap.parse_args()
    word = prime_prefix()
    peaks(word)
    rows = check_route(word, 'Early') + check_route(word, 'Late')
    table = Path(__file__).with_name('profile.csv')
    header = ('phase', 'rank', 'increases', 'active', 'bits', 'height')
    if args.write:
        with table.open('w', newline='') as f:
            out = csv.writer(f, lineterminator='\n')
            out.writerows([header, *rows])
    with table.open() as f:
        assert list(csv.reader(f)) == [list(map(str, row)) for row in [header, *rows]]
    print('Compared', len(rows), 'profile rows.')


if __name__ == '__main__':
    main()
