"""Exact counts by floor sums on the true and a rational comparison list."""
import csv
import sys
from pathlib import Path
from margins import primes

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def floors(N, M, a, b):
    total = 0
    while N:
        t, a = divmod(a, M)
        v, b = divmod(b, M)
        total += N*(N-1)//2*t + N*v
        N, b = divmod(a*N+b, M)
        a, M = M, a
    return total


def frequency(n, num, count, start, parity, x, y):
    Q = 1 << (2*n)
    mod = y*Q
    base = y*(start+parity)*num-x*Q
    delta = 2*y*num
    threshold = y << (n-3)
    return (floors(count, mod, delta, base+threshold)
            - floors(count, mod, delta, base-threshold-1))


def brute(n, num, count, start, parity, x, y):
    Q = 1 << (2*n)
    mod = y*Q
    total = 0
    for j in range(count):
        r = (y*(start+2*j+parity)*num-x*Q) % mod
        total += min(r, mod-r) <= y << (n-3)
    return total


def evaluate(p, n, test=False):
    h = p[2*n+6]
    Q = 1 << (2*n)
    word = 0
    for t in p[:2*n]:
        word = (2*word+t) % Q
    M = (1 << n)*h**4
    values = []
    for start, x, y in [(M,0,1), (-M+1,1,7), (M+17,-3,10)]:
        for parity in (0,1):
            k = frequency(n, word, M//2, start, parity, x, y)
            if test:
                length = 79*n+17
                assert frequency(n, word, length, start, parity, x, y) == brute(
                    n, word, length, start, parity, x, y)
            values.append(k)
    return [n, h, *values]


def main():
    p = primes()
    comp = [2]+[2*i+1 for i in range(1, 2*8192+7)]
    indices = list(range(64, 257))+[300, 384, 512, 768, 1024, 1536, 2048, 3072, 4096, 8192]
    for n in range(3, 31):
        evaluate(p, n, True)
        evaluate(comp, n, True)
    data = []
    for n in indices:
        row = evaluate(p, n)
        h = row[1]
        assert all(2**26*abs(8*k-h**4) < h**4 for k in row[2:])
        # The comparison has exact one-based sum 7/2.
        assert evaluate(comp, n)[2:] == [0]*6
        data.append(row)
    dest = Path(__file__).with_name('signals.csv')
    names = ['n', 'height', 'zero_first', 'zero_second', 'one_seventh_first',
             'one_seventh_second', 'negative_three_tenths_first', 'negative_three_tenths_second']
    if sys.argv[1:] == ['--write']:
        with dest.open('w', newline='') as f:
            csv.writer(f, lineterminator='\n').writerows([names, *data])
    else:
        with dest.open() as f:
            reader = csv.reader(f)
            assert next(reader) == names and data == [list(map(int, x)) for x in reader]
    print('203 actual prefix rows verified, along with a rational comparison list.')
    print(data[0], data[-1])


if __name__ == '__main__':
    main()
