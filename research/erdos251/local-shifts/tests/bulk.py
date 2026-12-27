"""Check the terminal equation and both congruences on actual prime blocks.

The appended terminal is artificial and is chosen to make the displayed
grid exact. This is a control experiment, not a claim about the true tail.
"""
from shifts import word, counts, primes, table
from itertools import combinations
from collections import Counter


def test(labels, end, start, e, g):
    P = word(labels)
    A = 1 << e
    d = A-1
    # Smallest multiple of three making the terminal at least the next prime.
    m = 3*((d*(P+end)+3*A*A-1)//(3*A*A))
    Y = m*A*A-P*d                 # terminal numerator, denominator d
    assert end*d <= Y < end*d+3*A*A
    nums = counts(labels,e)
    relative = counts([p-labels[0] for p in labels],e)
    assert {Z-(A-1)*labels[0]:c for Z,c in nums.items()} == relative
    if e<=7:
        assert Counter(map(word,combinations(labels,e))) == nums
    multiples = hits = aligned = triples = 0
    for Z,count in nums.items():
        delta = Z-P+A*m
        # d*A times the displacement before the guard.
        actual = Z*d+Y-m*A
        assert actual == d*delta and delta > 0
        if delta%(A<<g): continue
        u = delta//(A<<g)
        multiples += count
        assert Z == P+A*((u<<g)-m)
        assert Z%A == P%A
        assert ((Z-P)%(3*A) == 0) == (u%3 == 0)
        if u<=16:
            hits += count
            if u%3 == 0: aligned += count
            if u==3: triples += count
    against = [nums[P+A*((u<<g)-m)] for u in range(1,17)]
    assert sum(against)==hits
    assert sum(against[2::3])==aligned
    assert against[2]==triples
    return [start,e,g,m,Y,d,len(nums),max(nums.values()),multiples,hits,aligned,triples]


def main():
    p = primes(2000000)
    rows = [['start','kept','guard','integer_m','terminal_num','terminal_den',
             'distinct_sums','max_count','integer_masks','first_16_shifts',
             'aligned_among_16','shift_three']]
    for start in [8,32,128,512,2048,8192,32768,65536]:
        for e in range(3,12):
            a = p[start:start+2*e]
            for g in range(4):
                rows.append(test(a,p[start+2*e],start,e,g))
    assert any(row[-1] for row in rows[1:])
    table('bulk.csv',rows)


if __name__=='__main__':
    main()
