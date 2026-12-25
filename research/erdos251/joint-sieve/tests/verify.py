"""Exact finite checks for the joint residue and mark model. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import prod, comb, factorial, log, sqrt, isclose
from pathlib import Path
import csv

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def subsets(n):
    return [frozenset(t) for j in range(n + 1) for t in combinations(range(n), j)]


def redistribution():
    """Signed raw corrections need a positive extension even on three rows."""
    K, R, q = 5, 3, 2
    odds, lam = F(3, 20), F(3, 4)
    sets = subsets(K)
    w = [lam**j / factorial(j) for j in range(K + 1)]
    a = {(t, j): prod(F(t-i, j-i) for i in range(q+1) if i != j) if j <= q else F(0)
         for t in range(R+1, K+1) for j in range(R+1)}
    for t in range(R+1, K+1):
        for k in range(q+1):
            assert sum(j**k * a[t, j] for j in range(R+1)) == t**k
    for j in range(R+1):
        assert sum(w[t] * max(-a[t, j], 0) for t in range(R+1, K+1)) <= w[j]
    # One coordinate records whether the fifth label is available.
    # The other takes three values. Tests are affine in this second coordinate.
    rows = list(product((K-1, K), (-1, 0, 1)))
    D, raw, B = {}, {}, {}
    for U in sets:
        for n, x in rows:
            z = odds**len(U) / (2 * (1 + odds)**n) if U <= set(range(n)) else F(0)
            D[U, n, x] = z * (int(x == 0) if len(U) > R else F(int(x != 0), 2))
    negative = 0
    for S in sets:
        for n, x in rows:
            entry = D[S, n, x] + sum(
                a[len(T), len(S)] * D[T, n, x] / comb(len(T), len(S))
                for T in sets if S <= T and len(T) > R) if len(S) <= R else F(0)
            raw[S, n, x] = entry
            negative += int(entry < 0)
        for n, x in rows:
            # Replace evaluation at the middle point by the average at the two ends.
            B[S, n, x] = (raw[S, n, x] + raw[S, n, 0]/2) if x else F(0)
            assert B[S, n, x] >= 0
            assert not B[S, n, x] or (len(S) <= R and S <= set(range(n)))
        for n in (K-1, K):
            for sign in (-1, 1):
                # These two tests generate the affine nonnegative cone on each triple.
                val = lambda T: sum(D[T, n, x] * (1+sign*x) for x in (-1, 0, 1))
                assert sum(val(T) for T in sets if S < T and len(T) == len(S)+1) <= lam * val(S)
    assert sum(B.values()) == sum(D.values()) == 1 and negative > 0
    count = 0
    for J in sets:
        if len(J) > q:
            continue
        for n in (K-1, K):
            for degree in range(2):
                sample = lambda law: sum(law[S, n, x] * x**degree for S in sets if J <= S
                                         for x in (-1, 0, 1))
                assert sample(D) == sample(raw) == sample(B)
                count += 1
    print(f"Redistribution checked {count} basis observations and repaired {negative} negative entries.")


def endpoints():
    paths = 0
    for d in (1, 3, 4, 7):
        for m in range(5):
            for g in product((1, 2, 5), repeat=m):
                for M in (d, 2*d, 4*d):
                    for a in range(M):
                        heights = [a]
                        for gap in g:
                            heights.append(2 * heights[-1] - d * gap)
                        A, period = 9*d + 1, M << m
                        k, r = divmod(heights[-1]-A, period)
                        lift = [h - (M*k << i) for i, h in enumerate(heights)]
                        assert (lift[0] - a) % M == 0 and lift[-1] == A + r
                        assert all(d <= h < A + period for h in lift)
                        assert all(lift[i+1] == 2*lift[i] - d*g[i] for i in range(m))
                        for length in (0, r, r+1, period):
                            found = any(A <= heights[-1] - j*period < A+length
                                        for j in (k-1, k, k+1))
                            assert found == (r < length)
                        paths += 1
    y = [-256, -192, -128, -80, -64, 0, 1, 2, 3, 4, 5]
    m = len(y)-1
    u, e = zip(*(divmod(value, 1 << (i+1)) for i, value in enumerate(y[:-1])))
    word = sum(v << (m-i-1) for i, v in enumerate(e))
    assert word + y[-1] == 31
    for d in range(1, 33):
        cut = 2**m - d*(word + y[-1])
        assert cut > 0
        def terminal(start):
            for i in range(m):
                start = 2*start - d*(y[i+1]-y[i])
            return start
        best = 1 - d*y[0] + d*sum(u)
        assert terminal(best) == cut and terminal(best-1) <= 0
        assert all(terminal(k) <= 0 or terminal(k) >= cut for k in range(best-5, best+6))
    print(f"Endpoint spacing checked on {paths} paths. Packet bound attained for 32 denominators.")


def tilted_bits():
    n, p, t = 7, F(1, 7), F(3, 4)
    v, a = t*t*p*(1-p), t*(1-p)
    sets = subsets(n)
    cases = 0
    for M in range(n+1):
        actual = [F(0)] * 3
        for A in sets:
            layer = [F(0)] * (n+1)
            layer[0] = 1
            for i in range(n):
                for k in range(i+1, 0, -1):
                    layer[k] += t * (int(i in A) - p) * layer[k-1]
            w = sum(layer[:M+1])**2 * p**len(A) * (1-p)**(n-len(A))
            for h in range(3):
                if set(range(h)) <= A:
                    actual[h] += w
        for h in range(3):
            def c(k):
                return sum(comb(h, j) * a**j for j in range(h+1) if k+j <= M)
            middle = sum(comb(n-h, k) * v**k * c(k)**2 for k in range(n-h+1))
            low = (1+a)**(2*h) * sum(comb(n-h, k)*v**k
                                     for k in range(n-h+1) if k+h <= M)
            assert low <= middle <= (1+a)**(2*h)*(1+v)**(n-h)
            assert actual[h] == p**h * middle
            cases += 1
    print(f"Truncated Bernoulli product matched enumeration in {cases} cases.")


def signed_kernel():
    k, rejection = 3, F(2, 7)
    bits = subsets(k)
    rows = list(range(-1, k))
    tables, copies = 0, 0
    for den in (11, 17, 29):
        b = F(1, den)
        law = {j: b if j >= 0 else 1-k*b for j in rows}
        independent = {A: b**len(A)*(1-b)**(k-len(A)) for A in bits}
        M = {(j, A): independent[A] * ((int(j in A)/b) if j >= 0
             else (1-len(A))/(1-k*b)) for j in rows for A in bits}
        assert all(sum(M[j, A] for A in bits) == 1 for j in rows)
        assert all(sum(law[j]*M[j, A] for j in rows) == independent[A] for A in bits)
        assert all(M[-1, A] == 0 for A in bits if len(A) == 1)
        assert all(M[j, A] == 0 for A in bits for j in range(k) if j not in A)
        for j in rows:
            copy = frozenset() if j < 0 else frozenset({j})
            assert M[j, copy] > 0
            cost = sum(abs(M[j, A]) / rejection**len(A-copy) for A in bits if A != copy)
            if j >= 0:
                assert cost == (1-b+b/rejection)**(k-1) - (1-b)**(k-1)
            else:
                assert cost == sum(comb(k,h)*b**h*(1-b)**(k-h)*(h-1) /
                                   ((1-k*b)*rejection**h) for h in range(2,k+1))
            copies += 1
        tables += len(M)
    print(f"Signed kernel checked on {tables} entries and {copies} tilted copy costs.")


def aggregate():
    """Compare the count polynomial to an enumeration of all marked sets."""
    n, p, t = 8, F(2, 9), F(5, 4)
    all_sets = subsets(n)
    checks = 0
    for U, M in [(0, 1), (1, 1), (2, 2), (3, 1)]:
        q = U + 2*M
        values = []
        for y in range(n+1):
            if y < U:
                values.append(F(0))
                continue
            layer = sum(comb(y-U, i)*comb(n-y, j)*(t*(1-p))**i*(-t*p)**j
                        for i in range(M+1) for j in range(M+1-i))
            values.append(F(comb(y, U), comb(n, U)) * layer**2)
        coeff = [sum((-1)**(j-i) * comb(j, i)*values[i] for i in range(j+1))
                 for j in range(n+1)]
        assert all(c == 0 for c in coeff[q+1:])
        basis = [comb(n, j)*p**j for j in range(q+1)]
        absolute = sum(abs(coeff[j])*basis[j] for j in range(q+1))
        bound = p**U * (1 + 4*t*p + t*t*(p+3*p*p))**(n-U)
        assert absolute <= bound
        # The loss depends on which positions are present.
        data = [F(0)]*(q+1)
        direct = F(0)
        for A in all_sets:
            y = len(A)
            r = len(A.intersection({0, 1, 2, 3}))
            loss = F((r-2)**2 + (y-r-2)**2, 6)
            weight = p**y * (1-p)**(n-y)
            score = weight*(1-loss)
            assert values[y] == sum(coeff[j]*comb(y, j) for j in range(q+1))
            for j in range(q+1):
                data[j] += score*comb(y, j)
            direct += score*values[y]
            checks += 1
        assert direct == sum(coeff[j]*data[j] for j in range(q+1))
        assert direct > 0
    print(f"Signed binomial calibration matched {checks} finite weighted rows.")


def curve():
    x = log(2) / 4
    with Path(__file__).with_name("examples.csv").open() as f:
        samples = list(csv.DictReader(f))
    for row in samples:
        a, expected = float(row['order']), float(row['cap'])
        calc = (sqrt(x) + sqrt(a/2))**2 if a <= 2*x else a + 2*x
        assert isclose(calc, expected, abs_tol=1e-10, rel_tol=0)
    assert 0.6534264097 < 1-2*x < 0.6534264098
    print(f"Threshold curve checked at {len(samples)} orders.")


if __name__ == "__main__":
    redistribution()
    endpoints()
    tilted_bits()
    signed_kernel()
    aggregate()
    curve()
    print("All finite tests passed.")
