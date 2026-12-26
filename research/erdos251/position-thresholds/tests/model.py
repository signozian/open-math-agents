"""Exact lower and upper certificates for eight finite profiles."""
from collections import Counter
from csv import DictReader
from itertools import combinations, product
from math import gcd, isqrt
from pathlib import Path


def prime(x):
    return x >= 2 and all(x % i for i in range(2, isqrt(x)+1))


def profile(v, span, h, U):
    """The cell boundaries are v, v+h, ... . Ignore unoccupied cells."""
    assert span % h == 0
    packet = []
    actual = []
    for a in range(v, v+span, h):
        cell = range(a+1, a+h+1)
        hits = [x for x in cell if prime(x)]
        if hits:
            rough = [x for x in cell if all(x % i for i in range(2, U+1))]
            assert len(hits) == 1 and len(rough) == 2 and hits[0] in rough
            packet.append(rough)
            actual.append(hits[0])
    return packet, tuple(actual)


def path(row, A):
    """A is in absolute half-coordinates. Run the exact inverse recursion."""
    later = None
    for x in reversed(row):
        assert x % 2 == 1
        y = x//2
        height = A-y
        assert height > 0 and height % 2 == 0
        if later:
            x1, next_height = later
            assert 2*height == next_height+x1-x
        later = x, height
        A = (A+y)//2


def verify(record):
    v, span, h, U, m, T, skip, q, mask, missing, count = map(
        int, (record[k] for k in
              'start span width cutoff marks length skip order mask missing support'.split()))
    weights = list(map(int, record['weights'].split()))
    packet, actual = profile(v, span, h, U)
    assert len(packet) == m and 0 < T < 2**m and 0 < q < m
    offset = packet[-1][-1]//2 + 1 + skip
    support = []
    raw = []
    for idx, row in enumerate(product(*packet)):
        D = 0
        for x in row:
            D = 2*D+x//2
        b = (-D-offset) % (1 << m)
        if b < T:
            path(row, offset+b)
            support.append(idx)
            raw.append(row)
    assert len(support) == len(weights) == count and min(weights) > 0
    assert actual not in raw
    # Weight order follows lexicographic row order restricted to the bucket.
    # Exact marginal tests include every cylinder of width at most q.
    checks = 0
    needs_weight = False
    for k in range(q+1):
        for indices in combinations(range(m), k):
            subset = sum(1 << i for i in indices)
            counts = Counter()
            uniform = Counter(label & subset for label in support)
            needs_weight |= any(2**k*w != count for w in uniform.values())
            for label, weight in zip(support, weights):
                counts[label & subset] += weight
            assert len(counts) == 2**k
            assert all(2**k*w == sum(weights) for w in counts.values())
            checks += 2**k
    # A single missing pattern, which has positive replacement probability,
    # excludes all possible laws on this bucket at the next order.
    assert 0 <= mask < 2**m and mask.bit_count() == q+1
    assert 0 <= missing == missing & mask
    assert all(label & mask != missing for label in support)
    assert gcd(*weights) == 1
    assert needs_weight == (min(weights) < max(weights))
    return count, checks, needs_weight


def main():
    with Path(__file__).with_name('patterns.csv').open() as f:
        results = [verify(record) for record in DictReader(f)]
    assert len(results) == 8
    rows, tests, nonuniform = map(sum, zip(*results))
    print(f'{len(results)} exact profiles with {rows} supported rows, '
          f'{tests} cylinders, {nonuniform} nonconstant weight vectors.')


if __name__ == '__main__':
    main()
