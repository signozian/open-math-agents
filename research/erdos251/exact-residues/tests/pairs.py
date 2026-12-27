"""The two edited words and their scalar certificate, using integer arithmetic."""
from residues import primes, counts, word, table
from math import comb


def scan(labels, e, family):
    M = e*e+10*e
    cut = 4*e
    assert len(labels) >= M
    den = 1 << (M-cut)
    tol = 1 << (6*e)
    W = word(labels[:cut])
    T = word(labels[cut:M])
    b = 1 << e
    scalar = (b-1)*word(labels[:M])
    K = 2*((scalar+den)//(2*den))
    err = abs(scalar-K*den)
    assert scalar == (b-1)*(W*den+T)
    hits = None
    if e <= 7:
        A = counts(labels[1:cut], 2*e)
        B = {(labels[0] << (e-1))+z: k for z, k in counts(labels[1:cut-1],e-1).items()}
        assert sum(A.values()) == comb(cut-1, 2*e)
        assert sum(B.values()) == comb(cut-2, e-1)
        assert all(P%2 for P in A) and all(Q%2 for Q in B)
        # Compare the longer numerator to a residue prescribed by the scalar.
        target = (b-(b-1)*W+K)%(2*b)
        hits = 0
        if err <= tol:
            for P, size in A.items():
                if (P-target)%(2*b):
                    continue
                Q = (P+(b-1)*W-K)//b
                assert Q%2 and den*abs(b*Q-P-(b-1)*W+K) == 0
                hits += size*B.get(Q, 0)
        # Reconstruct each full integer numerator directly from its prefix.
        # A fixed shorter word can be within tolerance of at most one P.
        check = 0
        for Q, count in B.items():
            rhs = b*(Q*den+T)-T
            P = (rhs+den//2)//den
            if abs(rhs-den*P) <= tol:
                check += count*A.get(P,0)
        assert hits == check
        if e <= 4:
            brute = sum(x*y for P,x in A.items() for Q,y in B.items()
                        if abs(b*(Q*den+T)-(P*den+T)) <= tol)
            assert hits == brute
    else:
        # For these rows a failed necessary condition settles the full count.
        assert err > tol
        hits = 0
    return [family,e,M,err.bit_length(),tol.bit_length(),int(err<=tol),hits]


def main():
    labels = primes(150000)
    rows = [['family','e','horizon','residual_bits','tolerance_bits',
             'scalar_pass','ordered_pair_count']]
    for e in range(3, 97):
        rows.append(scan(labels,e,'primes'))
    for e in range(3, 8):
        cut = 4*e
        data = labels[:cut]+[labels[cut]+2*i for i in range(e*e+6*e)]
        rows.append(scan(data,e,'prime_prefix_and_odd_progression'))
        assert rows[-1][-1] > 0
    table('pairs.csv', rows)


if __name__ == '__main__':
    main()
