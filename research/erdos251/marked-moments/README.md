# Marked sieve estimates and congruent prime runs

**Erdős Problem 251 remains open.** This note continues the [prime-gap and binary-series work](../window-sieve/). The first part identifies a limitation of a particular type of sieve data. The second part gives an unconditional, smaller-scale version of the matching-gap configuration in [R2.H1](https://github.com/lefttosolve2/open-math-agents/blob/c9629e0795124f9b80be6239d42bf7e285a05fa2/reductions/Erdos251.erdos_251.R2.lean).

## What the estimate gives for actual primes

Let $p_0=2$, $g_i=p_{i+1}-p_i$ and $G=\log X$. For fixed $0<\nu<1$ and $0\le\beta<\nu$, put $H=\lfloor G^\nu\rfloor$ and $r=\lfloor\beta\log_2 G\rfloor$. For all sufficiently large $X$ there are $X^{1-o(1)}$ translations $v$ in $(X,2X]$ such that

* the primes in $(v,v+H]$ all belong to one class modulo $2^r$,
* their number is at least $((\nu-\beta)/4-\epsilon)\log G$ for fixed sufficiently small $\epsilon>0$,
* $(v+H,v+5H]$ contains no prime.

The paper proof is in Sections 19–25 of [the manuscript](paper/main.tex). The key step is to collect all contributions of the same low-conductor primitive character before taking absolute values. Nonnegativity on the full residue space controls the resulting coefficient by the principal coefficient. The argument uses Gallagher's prime number theorem and Vaughan's mean-value estimate, with the possible exceptional conductor removed.

Using the last $2r+1$ primes of this interval gives two matching words with all the index, gap, and congruence conditions of R2.H1 and the weaker growth $A(t+1)^\delta<2^r$ for any $\delta<\log(2)/(8+\log(2))$. R2.H1 requires $\delta=2$. This estimate does not close that step. The ordinary prime-gap upper bound R2.H2 is also open.

Sections 27–30 give a consequence for a different range of integer bases. For fixed $B\ge 2^{18000}$, rationality of the corresponding prime series would force at least $X^{1-o(1)}$ gaps of size $\gg_B(\log X)^{0.095+(\log B)/6400}$ on each sufficiently large scale. A Cramér-type bound would therefore suffice at those bases. This gives no such implication for base two.

## How many positions can the quadratic information force?

Let $K$ be the number of candidate labels, $L=\log K$, $\eta$ the support parameter and $q$ the order of the available joint inclusions. The positive operator problem is specified in Section 1. If $q/L\to a$, $q\ge1$, its optimal count threshold divided by $L$ tends to

$$
b(a,\eta)=
\begin{cases}
(\sqrt\eta+\sqrt{a/2})^2 & a\le2\eta,\\
a+2\eta & a\ge2\eta.
\end{cases}
$$

The leading threshold also holds in the categorical residue model of Sections 13–18. At level $1/2$ and near-logarithmic candidate size this gives the coefficient $1-(\log2)/2=0.6534264\ldots$ in the units of the [conditional construction](../window-sieve/paper/packets.tex). The result is a limitation of the stated moment data and a counting objective. It does not bound the true number of primes in an interval from above.

## What Lean checked

| File | Result |
| --- | --- |
| [Arc.lean](lean/Arc.lean) | Maximum-modulus and boundary derivative estimate for an exponential times a polynomial. |
| [PoissonBound.lean](lean/PoissonBound.lean) | Parameterized Poisson first-moment inequality for every polynomial nonnegative on the nonnegative integers. |
| [Quadrature.lean](lean/Quadrature.lean), [Grid.lean](lean/Grid.lean) | Finite-grid positivity by a perturbation argument and the extremal polynomials. |
| [Runs.lean](lean/Runs.lean) | Conversion from a congruent run into the two gap words. The integer example uses $A(t+1)<(2^r)^{13}$. |
| [Nested.lean](lean/Nested.lean) | Exit cost forced by rationality at an integer base, and the conditional implication for the exact base-two target. |

The operator construction, asymptotics, distribution estimates and prime-run existence proof are on paper. The compiled theorems use only the standard axioms printed by the audit.

## Reproduction

Use the [pinned formal-conjectures revision](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) and its Lean 4.33.1 toolchain. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The Python checks need only the standard library, with assertions enabled. The C++20 program uses a segmented sieve and scans primes below 15 billion. It verifies a run beginning at zero-based rank 929038 that is also found by an independent smaller sieve. The `full` column in [runs.txt](tests/runs.txt) records whether the jump reaches four times the entire span of the two words. Rows with `full 0` only pass the test against four times the maximum gap in the second word. The finite computations illustrate the statements and are independent of their asymptotic proofs.

The paper uses pdfLaTeX. Its discrete moment and pair arguments cite the [earlier manuscript](../window-sieve/paper/main.tex). Both sets of files carry the original project [license](LICENSE) and [notice](NOTICE).
