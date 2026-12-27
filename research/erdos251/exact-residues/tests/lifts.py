"""Check the residue composition step and the suffix partition exactly."""
from collections import Counter
from math import comb
from residues import counts, primes, table, word


def split(y, e, l):
    n = len(y)
    v = n-e-l
    result = Counter()
    # k counts omissions after the vth keep.
    for k in range(e+1):
        if v == 0 and k != e:
            continue
        scale = 1 if not v else comb(v+e-k-1,v-1)
        for z, mass in counts(y[n-k-l:],l,l).items():
            result[z] += scale*mass
    assert sum(result.values()) == comb(n,e)
    return result


def main():
    p = primes(1000)
    rows = [['start','length','first_keeps','last_keeps','depth',
             'guaranteed_count','observed_count','low_bit_fraction_numerator',
             'low_bit_fraction_denominator']]
    for offset in [0, 1, 2, 5, 11, 21, 35, 51]:
        for a, b in [(4,4), (5,4), (6,5), (7,6)]:
            y = p[offset:offset+24]
            n, m = len(y), a+b
            for l in [1,b,m-1,m]:
                assert counts(y,m,l) == split(y,n-m,l)
            primary = counts(y[:12], a,a)
            secondary = counts(y[12:], b,b+1)
            low = min(primary[z] for z in range(1,1 << a,2))
            end = min(secondary[z] for z in range(1,1 << (b+1),2))
            # Preserve all high bits when calculating the exact output masses.
            suffix = counts(y[12:], b,m)
            full = Counter()
            for x, u in primary.items():
                for z, v in suffix.items():
                    full[((x << b)+z) % (1 << m)] += u*v
            assert sum(full.values()) == comb(12,a)*comb(12,b)
            observed = min(full[z] for z in range(1,1 << m,2))
            assert observed >= low*end
            all_masks = counts(y,m,m)
            assert all(full[z] <= all_masks[z] for z in full)
            ref = word(y) % (1 << m)
            rows.append([offset,n,a,b,1,low*end,observed,all_masks[ref],comb(n,m)])
    assert any(row[5] for row in rows[1:])
    table('lifts.csv',rows)


if __name__ == '__main__':
    main()
