"""Check the charge for one independent sieve coordinate on finite prime products."""
from bisect import bisect_left, bisect_right
from itertools import product
from windows import passes, primes, table


def main():
    H = 91
    lo, hi = 10100, 13200
    candidates = primes(15000)
    base = [p for p in candidates if p <= 100]
    pins = [p for p in candidates if 100 < p and p*p <= hi]
    assert min(pins) > H
    R = [n for n in range(lo-H, hi+H+1) if all(n % p for p in base)]
    E = [x for x in R if lo < x <= hi and x not in candidates]
    assert E and all(any(x % p == 0 for p in pins) for x in E)
    rows = [['colors','moduli','flank','products','sieves','all_passes',
             'absent_passes','best','max_absent','worst']]
    for k, a in product([2, 3], [4, 5, 6]):
        reports = {}
        for color in product(range(k), repeat=len(pins)):
            erase = [p for p, c in zip(pins, color) if c == 0]
            alive = [r for r in R if all(r % p for p in erase)]
            accepted = gone = 0
            for x in E:
                u = bisect_left(alive, x)
                v = bisect_right(alive, x)
                L, U = alive[max(0,u-a):u], alive[v:v+a]
                hit = (len(L) == len(U) == a and x-L[0] <= H and U[-1]-x <= H
                       and passes(L+[x]+U, x, 1, 4*H))
                reports[color, x] = hit, u == v
                accepted += int(hit)
                gone += int(hit and u == v)
            reports[color, None] = accepted, gone
        total = total_absent = 0
        for x in E:
            idx = next(i for i, p in enumerate(pins) if x % p == 0)
            for color in product(range(k), repeat=len(pins)):
                forced = color[:idx]+(0,)+color[idx+1:]
                ok, absent = reports[color, x]
                assert reports[forced, x] == (ok, True)
                total += int(ok)
                total_absent += int(absent and ok)
        assert total <= k*total_absent
        agg = [v for (_, x), v in reports.items() if x is None]
        best = min(u for u, _ in agg)
        worst = max(u for u, _ in agg)
        bound = max(v for _, v in agg)
        assert best <= k*bound and total == sum(u for u, _ in agg)
        rows.append([k,len(pins),a,len(E),len(agg),total,total_absent,best,bound,worst])
    table('thinning.csv', rows)


if __name__ == '__main__':
    main()
