# Predicting clusters of primes

**Erdős Problem 251 remains open.** Write $p_0=2$, $g_i=p_{i+1}-p_i$, $S=\sum_{i\ge0}p_i/2^{i+1}$ and $T_i=\sum_{r\ge0}g_{i+r}/2^{r+1}$. The pinned target asks for the irrationality of $2S$.

## A necessary consequence of rationality

The [paper](paper/main.tex) defines a binary prediction $B(y)$ using the last $k$ primes up to $y$, with $k=\log_2\log X+\log_2\log\log X+O(1)$. Fewer than one in a thousand ordinary origins are flagged for all large $X$. The next observation $W$ uses only small divisors of the integers in $(y,y+h]$ where $h\sim\log X/(10000\log 2)$. The product $P$ of preceding divisor weights uses only positions at most $y$.

Theorem 1 gives a fixed finite mixture of these tests for each prescribed positive total support budget. If $S$ is rational, then

$$
\liminf_X \mathbb E[PWB(y)]\ge0.21,\qquad
\liminf_X \mathbb E[P(W-1)B(y)]>0.20.
$$

The expectation includes the uniform translation and the distribution of paths in Section 3. All weights and paths are specified independently of the flag. The last statistic requires no prime indicators beyond $y$. An upper bound of $0.20$ on an unbounded sequence of $X$ would prove irrationality. This is the missing estimate. The dimensions are fixed before $X$ grows and are far too large for a numerical evaluation of this mixture.

## A second proof of positive lower density

Theorem 4 gives a finite proof of the transfer from weighted configurations to a positive lower proportion of primes with $T_i/\log p_i$ in any fixed positive open interval. One can prescribe small gaps divisible by a fixed integer on both sides. The [earlier paper](../weighted-tails/) uses stationary limits for this step. The new proof uses two distances in a finite tree and estimates the total contribution of exceptionally high points.

## Formal and analytic scope

* [Local](lean/Local.lean) and [Integrate](lean/Integrate.lean) prove the deterministic comparison and its weighted form. [Moments](lean/Moments.lean) derives the averaged conditions from raw moment estimates.
* [Transfer](lean/Transfer.lean), [PrimeCells](lean/PrimeCells.lean) and [Pattern](lean/Pattern.lean) give the lower bound on the number of selected ranks under explicit finite hypotheses, ending in `Cell251.target_frequency`.
* [Forecast](lean/Forecast.lean) proves the prediction inequality under integrality. [Mixture](lean/Mixture.lean) bounds the weighted sum across the tree. [Bias](lean/Bias.lean) proves `Cell251.fixed_rule`, the implication from `Separation` to the exact pinned target.

The analytic specialization of the weights uses [Proposition 5.1 on mixed moments](https://github.com/openai/math/blob/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf) and the calculations in [weighted-tails](../weighted-tails/paper/main.tex). These estimates and the asymptotic centering argument are paper proofs. They have not received independent peer review. The Lean implications rely on the finite hypotheses stated in the files. There is no Lean proof here of `Separation`.

## Verification

Keep [window-sieve](../window-sieve/) and [weighted-tails](../weighted-tails/) in their sibling directories. Use [formal-conjectures revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1, Lake and the pinned dependencies. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The checker builds the dependencies and all twelve modules into a fresh temporary directory. The finite checks use Python 3.10 or later with assertions enabled and only its standard library. The [sample](tests/countdown.csv) uses the rule of Section 1 with $d=2$ and illustrative lengths $h=1,3,7$. At these sizes the asymptotic choice of $h$ is still zero. The [tests](tests/ledger.py) also compare path enumeration and recursion, verify the numerical inequalities and exercise the sliding bound on 12,288 small trajectories. Building the paper requires pdfLaTeX with the packages listed in its preamble.
