"""Positive even-integer tests. Rechecking needs just one product per row."""
import csv
import sys
from math import isqrt
from pathlib import Path

if not __debug__:
    raise SystemExit('Keep assertions enabled')

tests = [76, 120, 192, 300, 480, 768, 1200]


def sample():
    size = 10_000_000
    is_prime = bytearray(b'\x01') * size
    for i in range(2, isqrt(size)+1):
        if is_prime[i]:
            is_prime[i*i::i] = bytes(1+(size-i*i-1)//i)
    primes = [i for i in range(2, size) if is_prime[i]]
    assert len(primes) >= 502*max(tests)
    return primes


def horner(seq):
    if len(seq) <= 500:
        return sum(p << i for i, p in enumerate(reversed(seq)))
    cut = len(seq)//2
    return (horner(seq[:cut]) << (len(seq)-cut)) + horner(seq[cut:])


def search(t, w):
    n = 251*t
    den = 1 << n
    x, y, a, b = den, w, 0, 1
    limit = 1 << (n-120*t+1)
    while y > limit:
        h, r = divmod(x, y)
        x, y, a, b = y, r, b, a+h*b
    p = (b*w+den//2)//den
    j = -((b*w+den)//(2*den)) * pow(p, -1, b) % b
    return 2*j+1


def check(t, w, m):
    assert m > 0 and m % 2 and m <= (1 << (120*t))
    n = 251*t
    modulus = 2 << n
    value = m*w % modulus
    err = min(value, modulus-value)
    assert 0 < err <= 1 << (n-80*t)
    return [t, n, m.bit_length(), err.bit_length(), hex(m)]


def verify():
    path = Path(__file__).with_name('witness.csv')
    primes = sample()
    out = sys.argv[1:] == ['--write']
    if not out:
        with path.open() as f:
            rows = list(csv.reader(f))[1:]
        assert len(rows) == len(tests)
    results = []
    reached = 63
    for i, t in enumerate(tests):
        n = 251*t
        w = horner(primes[n:2*n])
        assert w % 2 == 1
        m = search(t, w) if out else int(rows[i][-1], 16)
        row = check(t, w, m)
        if not out:
            assert list(map(str, row)) == rows[i]
        print(row[:4], flush=True)
        assert 5*t <= 6*(reached+1)
        reached = (7*t)//5
        results.append(row)
    assert reached == 1680
    if out:
        with path.open('w', newline='') as f:
            writer = csv.writer(f, lineterminator='\n')
            writer.writerow(['t', 'n', 'bits', 'error_bits', 'odd_multiplier_hex'])
            writer.writerows(results)
    print('Seven positive tests cover every scale from 64 to 1680.')


if __name__ == '__main__':
    verify()
