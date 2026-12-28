"""Check both optimized readers against scalar dynamic programming."""
import csv
import math
from pathlib import Path
import subprocess
import sys
import tempfile


def readers(binary_dir, word_file, j, a, b):
    def run(name):
        args = [str(binary_dir / name), str(word_file), str(j), str(a), str(b)]
        output = subprocess.check_output(args, text=True)
        return [{k: int(v) for k, v in r.items()} for r in csv.DictReader(output.splitlines())]

    forward, reverse = run('frontier'), run('reversed')
    assert forward[-1]['guaranteed'] == reverse[-1]['guaranteed']
    for row in forward + reverse:
        assert row['bad'] + row['guaranteed'] == row['ranks']
        assert row['lower'] == 1 << a and row['upper'] == 1 << b
    return forward, reverse


def generate(n):
    bound = 20 * n
    prime = [True] * bound
    for a in range(2, math.isqrt(bound) + 1):
        if prime[a]:
            prime[a*a::a] = [False] * ((bound - 1) // a - a + 1)
    primes = [p for p in range(2, bound) if prime[p]][:n]
    assert len(primes) == n
    word = 0
    for p in primes:
        word = 2 * word + p
    return word % (1 << n)


def literal(word, j, a, b):
    low, high = 1 << a, 1 << b
    n = 1 << j
    unit = 1 << 240
    rows = []
    comparisons = 0
    for i in range(1, n + 1):
        y = (word >> (n + 512 - 240 - i)) % unit
        mark = []
        best = unit
        step = 0
        for q in range(1, high + 1):
            step = (step + y) % unit
            best = min(best, step, unit - step)
            if q >= low:
                assert abs(2 * q * best - unit) > 4 * q * q
                mark.append(int(2 * q * best <= unit))
                comparisons += 1
        rows.append(mark)

    def solve(data):
        dp = [0] * (high - low + 1)
        out = []
        for i, row in enumerate(data, 1):
            acc = 0
            for k, reward in enumerate(row):
                acc = max(acc, dp[k] + reward)
                dp[k] = acc
            if i & (i - 1) == 0:
                out.append((i, dp[-1], sum(x != y for x, y in zip([0] + dp, dp))))
        return out

    first = solve(rows)
    last = solve([r[::-1] for r in rows[::-1]])
    assert first[-1][1] == last[-1][1]
    return first, last, comparisons


def near_ties(binaries, file):
    for sign in [-1, 1]:
        seed = (1 << (320 - 34)) + sign * (1 << (320 - 123))
        file.write_bytes(seed.to_bytes(40, 'little'))
        first, last = readers(binaries, file, 5, 20, 32)
        assert first[-1]['refined_rows'] and last[-1]['refined_rows']
        # At rank n put h=2^(33-n). Below 2h the minimum is near
        # 1/(2h). Only the height h is sensitive to the perturbation.
        heights = sorted({1 << 20, 1 << 32} |
                         {h for k in range(2, 35)
                          for h in [2**k - 1, 2**k, 2**k + 1]
                          if 1 << 20 <= h <= 1 << 32})
        dp = [0] * len(heights)
        for n in range(1, 33):
            h = 2**(33 - n)
            best = 0
            for k, x in enumerate(heights):
                bad = x < h or (x == h and sign < 0) or x >= 2 * h
                best = max(best, dp[k] + bad)
                dp[k] = best
        assert first[-1]['bad'] == dp[-1]
        print('Refinement control', sign, first[-1]['refined_rows'], last[-1]['refined_rows'])


def main(binaries, full=None):
    total = 0
    with tempfile.TemporaryDirectory() as temp:
        file = Path(temp) / 'prefix'
        for j, a, b in [(8, 0, 5), (9, 4, 4), (10, 3, 7), (12, 5, 8)]:
            n = 1 << j
            word = generate(n + 512)
            file.write_bytes((word >> 256).to_bytes((n + 256) // 8, 'little'))
            if full is not None:
                with full.open('rb') as f:
                    f.seek(-(n + 256) // 8, 2)
                    assert f.read() == file.read_bytes()
            left, right, checks = literal(word, j, a, b)
            first, last = readers(binaries, file, j, a, b)
            for data, ref in [(first, left), (last, right)]:
                assert [(r['ranks'], r['bad'], r['distinct']) for r in data] == ref
            total += checks
            print('Compared ranks', n, 'heights', 1 << a, 1 << b, 'minimum', n - left[-1][1])
        near_ties(binaries, file)
    assert total == 1054208
    print('Compared', total, 'literal height cells.')


if __name__ == '__main__':
    main(*(Path(s).resolve() for s in sys.argv[1:]))
