"""Compare the interval search with literal enumeration and test the spacing bound."""
from itertools import combinations, product
from windows import passes, slot, table


def brute(left, right, m, d, H):
    a = len(left)
    indices = list(range(a)) + list(range(a+1, a+len(right)+1))
    for v in range(left[-1]+1, right[0]):
        if max(v-left[0], right[-1]-v) > H:
            continue
        sample = left+[v]+right
        for e in range(0, m+1):
            for drop in combinations(indices, e):
                if passes([x for i, x in enumerate(sample) if i not in drop], v, d, 4*H):
                    yield v, drop


def main():
    rows = [['family','left','right','drop_limit','multiplier','H','cases',
             'center_mask_pairs','separation_w','min_slot_difference']]
    # Use unequal flanks, negative labels, repeated neighboring spacings
    # and a range cutoff that sometimes clips part of an open gap.
    for a, b, m, d, H in [(5, 6, 2, 1, 23), (6, 5, 1, 3, 19),
                           (7, 5, 2, 2, 23), (5, 7, 0, 5, 25)]:
        trials = matches = 0
        for offset, step, factors in product([-51, 9], [1, 2, 3], product(range(1, 5), repeat=4)):
            y = [offset]
            for j in range(1, a+b):
                y.append(y[-1]+(step+factors[j-a+1] if a-1 <= j <= a+2 else step))
            left, right = y[:a], y[a:]
            literal = set(brute(left, right, m, d, H))
            fast = set(slot(left, right, m, d, H))
            assert literal == fast
            trials += 1
            matches += len(literal)
        rows.append(['literal', a, b, m, d, H, trials, matches, '', ''])

    for a, b, d, H in [(25, 19, 1, 300), (29, 23, 3, 300), (32, 24, 7, 300)]:
        w = a-(16*d*H).bit_length()
        assert 0 < w < a and 16*d*H < 2**(a-w) and 16*H < 2**b
        missing = set(range(71, 1700, 69))
        y = [5+6*j for j in range(1830) if j not in missing]
        accepted = []
        for i in range(a, len(y)-b+1):
            for x, _ in slot(y[i-a:i], y[i:i+b], 0, d, H):
                accepted.append((i, x))
        assert {5+6*j for j in missing} <= {x for _, x in accepted}
        gaps = [j-i for (i, _), (j, _) in zip(accepted, accepted[1:])]
        assert min(gaps) > w and len(accepted)*(w+1) <= len(y)+w
        rows.append(['spacing',a,b,0,d,H,len(y)-a-b+1,len(accepted),w,min(gaps)])
    table('counts.csv', rows)


if __name__ == '__main__':
    main()
