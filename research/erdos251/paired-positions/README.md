# Paired prime positions and deletions

**Erdős Problem 251 remains open.** Write $p_0=2$, $g_i=p_{i+1}-p_i$ and $S=\sum p_i/2^{i+1}$. The formal target concerns $2S$. This note gives a finite obstruction to rationality, a sufficient entropy estimate on primes and semiprimes, and a stability result for a larger set of integers.

## The actual primes

Read a row of $r-1$ consecutive gaps backwards from a prime of rank $e$. For every two rows, require a first difference, and require the two gaps there to differ by two modulo four. The branching choices can depend on the previously read entries.

Let $B$ be positive and require every row to satisfy
$$
(h+1)(h+2) g_{e+h}\le 2B\cdot 2^{h+1}
\quad\text{for all }0\le h<32+4\lfloor\log_2(e+8)\rfloor .
$$
If the series were rational, then for some fixed period $t$ and all sufficiently late starts, a family with end ranks in one residue class modulo $t$ could have at most $B$ rows. Thus beating $B$ arbitrarily late for every fixed $t$ would settle the problem. The parameters $B,r$ may depend on the family.

[RankClass.lean](lean/RankClass.lean) proves this implication to the exact target. [Packing.lean](lean/Packing.lean) gives an alternative using the odd part of the denominator. The underlying binary extraction is in [Paired.lean](lean/Paired.lean). These modules use the [one-gap bound](../one-gap/) and the [weighted-tail identities](../window-sieve/).

A finite example in the [table](tests/branches.csv) has $r=12$, $B=10$, $t=2520$ and 11 compatible end ranks in the band beginning at $2^{26}$. This excludes that period after a sufficiently early transient. Arbitrarily late witnesses are open.

## Candidates with no small prime divisor

Section 9 of the [paper](paper/main.tex) tests a set consisting of primes and products of two primes, with least prime factor above $n^\alpha$ for fixed $1/3<\alpha<1/2$. We pair possible positions with opposite residues modulo four and hide which one is present. A positive conditional entropy rate above an explicit threshold would prove the conjecture. For example $0.073$ bits per expected point would suffice at $\alpha=0.499$ and $\kappa=32$. That bound has not been proved.

For the smaller threshold
$$
z(n)=n^{1/(\log\log n\,\log\log\log n)}
$$
we prove the full bit rate on paper. Every subsequence of this larger set retaining a limiting relative proportion greater than $0.772908$ has an irrational binary sum with one bit per term. Every density-one subsequence has a normal binary sum, including the subsequence obtained by deleting all primes. The result also quantifies the effect of integer corrections. The primes by themselves have relative density zero in this set.

## Verification

Keep the three sibling directories in place. Use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its Lake dependencies. The build recompiles the required modules into a fresh temporary directory. The sieve estimates and information-theoretic bounds are paper proofs. The finite computations are independent of the Lean implications.

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

Use a C++20 compiler and Python 3.10 or later with assertions enabled. The j-th band in the table has end ranks from $2^j$ through $2^{j+1}-1$. The last column lists the end ranks of one optimum family. The third column specifies the rank modulus, with class zero used throughout. The fourth column counts all eligible candidates before the pairwise restriction.

The C++ code uses a segmented sieve and a recursion on reversed gap values. The separate Python sieve checks all 84 certificates including the full future range, and recomputes all optimum sizes on bands 15 through 19. The paper uses pdfLaTeX with the packages listed in its preamble.
