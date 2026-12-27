"""Exact inclusive runs of represented odd integers and the finite counting bound."""
from math import comb
from residues import counts, direct, primes, word, table


def longest(output):
    best, a, b = 0, 0, 0
    start = previous = None
    for z in sorted(output):
        assert z%2
        if previous is None or z-previous != 2:
            start = z
        previous = z
        t = 1 + (z-start)//2
        if t > best:
            best, a, b = t, start, z
    assert all(output[x] for x in range(a,b+1,2))
    return best, a, b


def main():
    p = primes(200)
    rows = [['inputs','keeps','occupied_integers','maximum_fiber',
             'run_length','start','end','first_forbidden_bits','lower_endpoint']]
    for n in (8,12,16,20,24,28):
        for m in range(2,min(n,12)+1):
            data = counts(p[:n],m)
            if n <= 16:
                assert data == direct(p[:n],m)
            nrun, low, high = longest(data)
            cutoff = next((l for l in range(1,m+1)
                           if comb(n-m+l,l) < 1 << (l-1)), 0)
            if cutoff:
                assert nrun < 1 << (cutoff-1)
            assert min(data) == word(p[:m])
            assert max(data) == word(p[n-m:n])
            assert len(data) <= (max(data)-min(data))//2+1
            rows.append([n,m,len(data),max(data.values()),nrun,low,high,cutoff,min(data)])
    table('profiles.csv', rows)


if __name__ == '__main__':
    main()
