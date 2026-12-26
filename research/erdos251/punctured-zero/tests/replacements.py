"""Rational examples for the exact block replacement law."""
from fractions import Fraction
from windows import table, horner, slot


def model(D, i=256, length=1000):
    """Integer labels with prescribed reduced odd tail denominator D.

    The default increments continue forever with the displayed residue.
    The finite enlargement before i creates one large preceding gap.
    """
    u = [20*D + 2*pow(2, j, D) for j in range(length)]
    for j in reversed(range(i-12, i)):
        step = 1 << max(0, 11-(i-1-j))
        u[j] += 2*D*step
    assert all(2*a > b for a, b in zip(u, u[1:]))
    Y = [D*1000001 + u[0]]
    for a in u:
        Y.append(Y[-1]+a)
    assert all((x-y) % D == 0 for x, y in zip(Y, u))
    p = [(x-y)//D for x, y in zip(Y, u)]
    assert all(x < y for x, y in zip(p, p[1:]))
    assert all(2*x-y == D*z for x, y, z in zip(Y, Y[1:], p))
    return Y, p


def test_all(p, i, h, d):
    # All candidates are integer labels strictly in the preceding gap.
    budget = d*100*(6*i+2)**2
    mod = 1 << (3*i+1)
    w = horner(p[:i]+[0]+p[i+1+h:i+1+h+2*i])
    return [x for x in range(p[i-1]+1, p[i])
            if (d*(w + (x << (2*i))) + budget) % mod <= 2*budget]


def main():
    i = 256
    rows = [['odd_denominator','length_decrease','preceding','first',
             'integral_candidate','candidate','finite_hits','off_grid_hits']]
    for D in [1, 3, 5, 7, 9, 11, 13, 17, 31, 61]:
        Y, p = model(D, i)
        for h in range(1, 65):
            x = Fraction(2*Y[i]-Y[i+1+h], D)
            assert p[i-1] < x < p[i]
            assert (x.denominator == 1) == (pow(2, h, D) == 1 % D)
            hits = test_all(p, i, h, D)
            assert hits == ([int(x)] if x.denominator == 1 else [])
            off = test_all(p, i, h, D+1) if D > 1 else []
            assert not off
            rows.append([D, h, p[i-1], p[i], int(x.denominator==1), str(x),
                         len(hits), len(off) if D > 1 else ''])
        if D in [1, 3]:
            flank, H = 80, 100000
            left = p[i-flank:i]
            right = p[i:i+flank]
            m = 2 if D == 1 else 3
            assert not list(slot(left, right, m-1, D, H))
            if D == 1:
                inside = sorted({x for x, _ in slot(left, right, m, D, H)})
                assert len(inside) >= 3
    table('witnesses.csv', rows)


if __name__ == '__main__':
    main()
