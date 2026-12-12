# A sharp bound for the first sieve moment

**Erdős Problem 251 remains open.** This note determines the leading constant in a complete-residue optimization problem arising from one method of forcing clusters of primes.

[Read the paper](paper/hankel-sieve.pdf) · [LaTeX source](paper/main.tex) · [Finite interpolation](lean/HankelBuild.lean) · [Column bound](lean/HankelTransfer.lean)

## Statement

Let $G=\log X$, $Y=X^\theta$ for fixed $\theta>0$, and $w$ be a mean-one real linear combination of residue-class indicators with moduli at most $Y$. Average over a full common period, including all primes up to $Y$. For each shift $u_i$ let $M_i(w)$ be the mean conditional on $v+u_i$ having no prime divisor at most $Y$.

Suppose at most $K=o(G)$ shifts survive after each specification at primes up to $G^{20}$, where $K$ tends to infinity. Require distinct shifts modulo each prime in $(G^{20},Y]$. For every nonnegative $w$ in this span,

$$
\frac{1}{G}\sum_i M_i(w) \le (\theta/2+o(1))\log K .
$$

The result also permits a negative part of mean $o((\log K)/K)$. For $K=\lfloor G^\alpha\rfloor$ with $0<\alpha<1$, squares attain the leading constant in this model. The [earlier estimate](../divisor-weights/) gave $e^\gamma\theta$ in place of $\theta/2$.

At level $1/2$ the new coefficient is $1/4$. The short-cluster approach in [Binary words in consecutive prime gaps](../stable-words/) would need about $1.443\log\log X$ hits to use an ordinary logarithmic height estimate alone. The bound concerns a first moment. It gives no upper bound for an individual cluster. The application to an actual weighted average uses additional hypotheses set out in Section 19 of the paper.

## Method

The test records which successive ranges of primes contain a divisor. A rational function built from a finite Hankel matrix realizes prescribed positive frequencies and has modulus one on the imaginary axis. An explicit centered correction replaces the quadratic expense of each realization by a conditional mean in a pointwise derivative bound. Taking the limit recovers the factor $e^{-\gamma}$ that cancels Mertens' normalization.

## Verification

Six Lean modules check the finite energy identity, exclusion of roots from the closed unit disk, the coefficient equations, the derivative and a finite transfer statement under explicit growth and expense conditions. The band construction, the asymptotic estimates, the application of the signed measure and the matching lower bound are paper proofs. The work has not received independent peer review.

Use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Keep the sibling [divisor-weights](../divisor-weights/) directory in place. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The Python checks need Python 3.10 or later with assertions enabled and only its standard library. The test enumerates 64 outcomes in three models using exact rational arithmetic, including all subsets of forced bands. The [numerical table](tests/limits.csv) illustrates the limiting calculation. The paper builds with pdfLaTeX.
