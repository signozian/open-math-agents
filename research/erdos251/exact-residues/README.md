# Exact residues of binary prime sums

[Paper](paper/exact-residues.pdf) · [Source](paper/main.tex) · [Scalar equivalence](lean/PeriodicTest.lean) · [Pair comparison](lean/PairFinal.lean)

**Erdős Problem 251 is still open.** The result extends the earlier [77.29% retention threshold](../prime-erasures/) to exact finite integer numerators and distinguishes the unedited residue from its location at zero.

## Prescribing the numerator

Take $m$ primes $q_1<\cdots<q_m$ from the first $N$ primes and put $W=\sum_{j=1}^m 2^{m-j}q_j$. Let $h$ denote binary entropy and $t_*=0.77290780478065\ldots$ the unique solution of $h(t_*)=t_*$ in $(1/2,1)$.

If $m/N\to t\in(0,t_*)$, then **every odd residue modulo $2^m$ occurs**, with at least $2^{N(h(t)-t)-o(N)}$ masks even at one exact integer representative of that class. Above the threshold an exponentially small fraction of odd classes can occur. The maximum multiplicity has rate $h(t)-t$ up to $t=1/2$ and $1-t$ thereafter. The unedited residue always attains the maximum exponential rate.

The paper gives both extremal rates at every positive limiting fraction of low bits. For the longest run of consecutive odd integers in the set of numerators,

$$
\lim_{N\to\infty} \frac{\log_2 L_{N,m}}N
  =\min\left(t,\frac{t_*}{1-t_*}(1-t)\right).
$$

The sparse version applies with $e=N-m=o(N)$ and $e\ge N^{0.525}/(\log N)^B$ for any fixed $B>0$. Sections 14–19 supply the arithmetic argument for the terminal word, using [Alweiss and Luo, Theorem 2.3](https://arxiv.org/pdf/1707.05437#page=8).

## Testing the difference zero

The comparison uses two different masks on the first $4e$ inputs and a common suffix through $e^2+10e$ labels. Neither test word is the full list. For all sufficiently large $e$ the number of pairs passing the comparison is zero or has binary logarithm $(2+4h(1/4))e+o(e)$. Irrationality is equivalent to arbitrarily long runs of zeros. Sections 29–32 give the precise statistic and proof.

The necessary scalar test has no free multiplier. Its Lean equivalence is unconditional. The Lean equivalence for the pair count assumes the finite supply condition defined in [PairPopulation](lean/PairPopulation.lean). The analytic proof of that condition is in the paper. Establishing the required gaps for the actual unedited sequence remains open.

## Verification

The 20 Lean modules cover the suffix projection, interval and residue lifts, the exact grid relation, parity, scalar signal, quadratic gaps and finite multiplicity implications. The prime-distribution estimates and asymptotic exponents are paper proofs. These arguments have not been independently peer reviewed.

The standard-library tests reproduce [378 residue rows](tests/residues.csv), [62 exact integer profiles](tests/profiles.csv), [32 block compositions](tests/lifts.csv) and [99 pair cases](tests/pairs.csv), including five synthetic positive controls. The full prime comparison was checked for $3\le e\le96$. No finite range proves irrationality.

Use Python 3.10 or later with assertions enabled. The Lean 4.33.1 build expects the preceding studies in sibling directories and the [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with FormalConjecturesUtil already built. The last command needs ReportLab and pdfLaTeX.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
./paper/build.sh
~~~
