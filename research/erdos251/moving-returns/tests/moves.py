"""Direct rational controls for the determinant argument, with exact errors."""
from math import gcd
from collections import Counter


def best(y, d, height):
    best_error = d + 1
    for q in range(1, height + 1):
        a = (2*q*y + d) // (2*d)
        e = q*y - a*d
        if abs(e) < best_error:
            best_error = abs(e)
            point = q, a, e
    return point


def example(num, den, H, counters):
    first = None
    old = None
    b = c = 1
    z = num
    for i in range(len(H) - 5):
        q, a, e = best(z, den, H[i])
        if 49 * H[i + 5] * abs(e) < 22 * den:
            assert gcd(q, a) == 1
            counters['accepted'] += 1
            if old is not None:
                p, y, v = old
                det = p * a - 2 * q * y
                if not det:
                    assert ((p == q and a == 2*y and e == 2*v) or
                            (p == 2*q and a == y and e == v))
                    if first is not None:
                        if p == q:
                            c *= 2
                        else:
                            b *= 2
                    counters['flat'] += 1
                else:
                    counters['jump'] += 1
                    assert det in [-1, 1] and det*v > 0 and det*e < 0 and p % 2 == 1
                    assert 2*q*abs(v) + p*abs(e) == den
                    assert 5*H[i - 1] < 22*p and 5*den < 49*H[i]*abs(e)
                    if first is not None:
                        j, left, right, initial, outgoing, orientation = first
                        assert orientation == -det
                        assert b in [1, 2, 4] and c in [1, 2, 4]
                        assert right == b*p and v == c*outgoing
                        assert 2*right*abs(initial) + left*abs(outgoing) == den
                        k, remainder = divmod(left - 2*c*(q - right), p)
                        assert remainder == 0 and k % 2
                        assert 49*c*H[j] < 44*c*right + 22*left
                        if b <= 2 or c <= 2:
                            assert i <= j + 5
                            assert 49*c*H[i] < 44*c*right + 22*left
                            assert k >= 1
                        counters['adjacent'] += 1
                    first = i - 1, p, q, v, e, det
                    b = c = 1
            old = q, a, e
        else:
            old = first = None
            counters['outside'] += 1
        if H[i] >= den:
            assert e == 0
        z *= 2


def main():
    counts = Counter()
    for d in range(1, 100):
        for a in range(d):
            if gcd(a, d) != 1:
                continue
            for H in [[j] * 37 for j in [1, 2, 3, 7, 16, 31]]:
                example(a, d, H, counts)
            for step in [1, 3, 9]:
                example(a, d, [1 + i // step for i in range(37)], counts)
    assert counts['jump'] > 0 and counts['adjacent'] > 0 and counts['outside'] > 0
    print('Rational controls', dict(counts))


if __name__ == '__main__':
    main()
