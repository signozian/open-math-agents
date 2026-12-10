"""Check the finite sign-cube identities with exact rational arithmetic."""
from fractions import Fraction
from itertools import product


def payoffs(depth):
    primes = [2, 3, 5, 7, 11]
    # Unmatched length-depth prefixes receive the next prime in this finite check.
    return [primes[(x & -x).bit_length()-1] if x else primes[depth]
            for x in range(1 << depth)]


def coefficients(f):
    size = len(f)
    # A singleton character at last coordinate j has coefficient c_j.
    return [Fraction(sum(v if (x & (1 << j)) == 0 else -v
                         for x, v in enumerate(f)), size)
            for j in range(size.bit_length()-1)]


def variance(values):
    n = len(values)
    return Fraction(n*sum(v*v for v in values)-sum(values)**2, n*n)


def run(depth, configurations):
    f = payoffs(depth)
    c = coefficients(f) + [Fraction(0)]
    size = len(f)
    tested = 0
    for w in configurations:
        M = sum(w)
        if not M:
            continue
        z = [sum(weight*f[x ^ y] for y, weight in enumerate(w)) for x in range(size)]
        actual = variance(z)
        exact = lower = Fraction(0)
        for j in range(1, depth+1):
            bins = 1 << j
            counts = [sum(w[start::bins]) for start in range(bins)]
            energy = bins*sum(v*v for v in counts)-M*M
            r = M % bins
            delta = c[j-1]**2-c[j]**2
            exact += delta*energy
            lower += delta*r*(bins-r)
        assert actual == exact and actual >= lower
        # Give each residue class its occupancy among 0,...,abs(M)-1.
        sign = 1 if M > 0 else -1
        balanced = [sign*len(range(start, abs(M), size)) for start in range(size)]
        opt = [sum(weight*f[x ^ y] for y, weight in enumerate(balanced))
               for x in range(size)]
        assert variance(opt) == lower
        stop = (abs(M) & -abs(M)).bit_length()
        if stop <= depth:
            median = sorted(z)[size//2]
            lad = Fraction(sum(abs(v-median) for v in z), size)
            tail_min = min(c[j]*(1 << j) for j in range(stop))
            assert lad >= tail_min
        tested += 1
    return tested


if __name__ == '__main__':
    n = run(2, product(range(-2,3), repeat=4))
    sample = [[(x % 5)-2+(x == j) for x in range(16)] for j in range(16)]
    sample += [[(1 if x == j else 0) for x in range(16)] for j in range(16)]
    print(f'{n + run(4,sample)} finite-cube configurations verified')
