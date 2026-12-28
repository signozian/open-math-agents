"""Check the dyadic brackets and reproduce small cases by Euclidean division."""
from pathlib import Path
from csv import reader
from margins import primes

if not __debug__:
    raise SystemExit('Keep assertions enabled')


def boundary(n, word):
    R = 1 << n
    x, y = R*R, word % (R*R)
    a, b = 0, 1
    while 8*y > R:
        t, r = divmod(x, y)
        a, b = b, a+t*b
        x, y = y, r
    residue = b*word % (R*R)
    assert 8*min(residue, R*R-residue) <= R
    return b


def decide(n, a, b):
    # No floating point. Floor(d log_2 x) is bitlength(x^d)-1.
    assert 0 < a <= b < 2**96
    for k in range(3, 19):
        d = 2**k
        i = (n**d).bit_length()-1
        lo = 96*d-(b**d).bit_length()
        hi = 96*d+1-(a**d).bit_length()
        if 2*hi**3 < 9*d*i*i:
            return True, k
        if 2*lo**3 >= 9*d*(i+1)**2:
            return False, k
    raise ArithmeticError(n)


def main():
    with Path(__file__).with_name('least.csv').open() as f:
        data = [list(map(int, row)) for row in list(reader(f))[1:]]
    assert len(data) == 19
    with Path(__file__).with_name('limits.csv').open() as f:
        mid = [tuple(map(int,r)) for r in list(reader(f))[1:]]
    assert [x for x, _, _ in mid] == sorted({x for x, _, _ in mid})
    seen, resolved, depth = 0, 0, 0
    previous, above, below, word, cut = 63, 0, 0, 0, 0
    ps = primes()
    for j, (n, low, high, loose, num, yes, no) in enumerate(data, 6):
        assert n == 1 << j and num == n-previous
        assert 0 <= yes <= num and 0 <= no <= num-yes
        assert 2*low**3 <= 9*(j-1)**2 < 2*(low+1)**3
        assert 2*(high-1)**3 < 9*j*j <= 2*high**3
        assert loose**3 <= 216*(j-1)**2 < (loose+1)**3
        assert 3 <= low <= high <= loose
        if n <= 2048:
            ok, fail = 0, 0
            for i in range(previous+1, n+1):
                while cut < 2*i:
                    word = 2*word+ps[cut]
                    cut += 1
                b = boundary(i, word)
                ok += b > 1 << (i-low)
                fail += b <= 1 << (i-high)
                assert b > 1 << (i-loose)
            assert (ok, fail) == (yes, no)
        for i,a,b in mid[seen:seen+num-yes-no]:
            assert previous < i <= n
            v, k = decide(i, a, b)
            depth = max(depth,k)
            resolved += v
        seen += num-yes-no
        above += yes
        below += no
        previous = n
    assert seen == len(mid)
    print('Dyadic brackets:', above, 'above,', below, 'at or below,', seen, 'interior.')
    print('Exact sharper cutoff:', above+resolved, 'above,',
          below+seen-resolved, 'at or below. Maximum precision exponent', depth)


if __name__ == '__main__':
    main()
