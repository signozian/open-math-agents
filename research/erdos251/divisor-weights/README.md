# A first-moment bound for divisor weights

**Erdős Problem 251 remains open.** This study identifies a limitation of a way to force long clusters of primes. It applies to arbitrary nonnegative complete-period weights in the given span, including weights for which there is no prescribed sum-of-squares representation.

[Paper](paper/divisor-weights.pdf) · [LaTeX source](paper/main.tex) · [Finite signed estimate](lean/Survivors.lean) · [Numerical table](tests/constants.csv)

## Result

Let $G=\log X$, $Y=X^\theta$ for fixed $\theta>0$ and let $w$ be a real linear combination of residue-class indicators with moduli at most $Y$. Average over a full common period, including the primes up to $Y$. Normalize the mean of $w$ to one.

Suppose at most $K=o(G)$ shifts remain possible after each specification of the residues at primes up to $G^{20}$, with $K$ tending to infinity. Require distinct shifts modulo each prime in $(G^{20},Y]$. These conditions hold with a suitable $K$ for any subset of an interval of $o(G\log G)$ consecutive shifts.

The weighted mean number of shifted positions having no prime divisor at most $Y$ is at most $(1+o(1))\log K$. This holds when $w$ is nonnegative, and even when the mean of its negative part is $o((\log K)/K)$. By Mertens' product theorem the corresponding single-prime main term is at most $(e^{\gamma}\theta+o(1))\log K$.

At level $1/2$ this gives a coefficient of about $0.891$, below the $1/\log 2$ needed to reach $\log_2 G$ by this first-moment strategy. Under the additional conditions of Corollary 1, including $\theta<1/2$, the bound holds for the actual weighted average of the prime count. This gives no upper bound for the count in an individual short interval.

## Proof

Use the time of the first divisor of each candidate to construct a bounded complex test. Its mean has no positive exponential frequencies. Specifying divisors allows growth controlled by their total log size. An affine signed measure handles the restriction that one prime excludes at most one label. A bound on the right half-plane then controls the number of unhit labels.

The [earlier quadratic analysis](../marked-moments/) has sharper constants in its own class of weights. The broader theorem here is a paper proof and has not received independent peer review.

## Verification

The six Lean modules check the half-plane estimate, a factored growth bound, the finite signed estimates, the kernel identities and parts of the frequency calculation. The construction of the analytic functions, the limiting argument and the number-theoretic application are on paper. In particular there is no Lean proof here of the full asymptotic theorem or the original irrationality claim.

Use Lean 4.33.1 with the dependencies of [formal-conjectures revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Run the following in this directory.

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The Python checks need Python 3.10 or later with assertions enabled. They verify the signed rows, tensor products, boundary inequalities, discrete frequency cancellation and the table of constants. The paper builds with pdfLaTeX and the packages listed in its preamble.
