"""Count two-bit codes of consecutive prime half-gaps on complete dyadic intervals."""
import argparse
import csv
from collections import deque
from math import isqrt, lcm
import sys


def primes_to(limit):
    # Index i represents the odd integer 2i+1.
    flags = bytearray([1]) * ((limit + 1) // 2)
    flags[0] = 0
    for factor in range(3, isqrt(limit) + 1, 2):
        if flags[factor // 2]:
            start = factor * factor // 2
            flags[start::factor] = bytes(1 + (len(flags) - 1 - start) // factor)
    yield 2
    for i, flag in enumerate(flags):
        if flag:
            yield 2*i + 1


def measure(first, last, check_words):
    # j=ceil(log2(s))+2. The rank modulus eventually contains every fixed period.
    depths = {s: (s-1).bit_length() + 2 for s in range(first, last+1)}
    periods = {s: lcm(*range(1, s.bit_length())) for s in depths}
    hist = {s: [[0]*4 for _ in range(periods[s])] for s in depths}
    rank = {s: 0 for s in depths}
    bits = max(depths.values()) + 2
    recent = deque(maxlen=bits)
    mask = (1 << bits) - 1
    word = 0
    previous = 2
    for p in primes_to(1 << (last+1)):
        if p < 5:
            previous = p
            continue
        h = (p - previous) // 2
        previous = p
        word = (2*word + h) & mask
        if check_words:
            recent.append(h)
        s = p.bit_length()-1
        if s not in depths:
            continue
        j = depths[s]
        code = (word >> j) & 3
        if check_words:
            exact = sum(h << i for i, h in enumerate(reversed(recent)) if i < j+2)
            if code != (exact // (1 << j)) % 4:
                raise ArithmeticError('rolling and direct codes differ')
        hist[s][rank[s] % periods[s]][code] += 1
        rank[s] += 1
    for s in depths:
        outside = 0
        for row in hist[s]:
            best = max(row[i] + row[(i+1) % 4] for i in range(4))
            outside += sum(row)-best
        yield s, depths[s], periods[s], rank[s], outside


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--first', type=int, default=12)
    ap.add_argument('--last', type=int, default=24)
    ap.add_argument('--direct', action='store_true', help='also recalculate each word from its individual gaps')
    args = ap.parse_args()
    if not 7 <= args.first <= args.last:
        ap.error('require 7 <= first <= last')
    writer = csv.writer(sys.stdout, lineterminator='\n')
    writer.writerow(('s', 'j', 'rank_modulus', 'prime_endpoints', 'outside_best_adjacent_pair'))
    writer.writerows(measure(args.first, args.last, args.direct))


if __name__ == '__main__':
    main()
