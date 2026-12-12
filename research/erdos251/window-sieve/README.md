# Prime gaps and the binary series of Erdős 251

Research results from 12 December 2026. **The unconditional irrationality question remains open.** Write $p_0=2$, $g_n=p_{n+1}-p_n$ and $S=\sum_{n\ge0}p_n/2^{n+1}$. The formal target uses $2S$.

## What would finish the problem?

One way would be to bound a particular prediction made from preceding prime gaps. In the fixed-width test of the manuscript, every integer gets a score between zero and one before its primality is observed. If $S$ were rational, the mean score of the primes would exceed that of all the integers by at least $1/3$ in the limit inferior. A bound uniformly below this threshold on arbitrarily late bands would suffice.

There is also an exact criterion with one certified width per starting rank. At rank $n$, take the factorial multiplier $m_n$ defined in [Alignment.lean](lean/Alignment.lean). A width $k$ and a further length $c$ are valid if
$$
4\frac{W(n+k,c)+100(n+k+c+8)^2}{2^c}
 \le \frac{2^k}{16m_nm_{n+1}},
\qquad
W(n,k)=\sum_{i<k}2^{k-1-i}g_{n+i}.
$$
Each trial uses the predictor of [Predictor.lean](lean/Predictor.lean) with the right side as its scale. Eventually all valid trials give ones under rationality. Irrationality forces arbitrarily late ranks at which all valid trials give zeros. In particular any rule choosing a valid pair per rank gives an equivalence with a zero score at the next prime infinitely often. Certifying a width uses later primes. The fixed-width test and this postselected test are distinct.

## Formal results

| File | Result checked by Lean |
| --- | --- |
| [Dichotomy.lean](lean/Dichotomy.lean) | Existence of valid widths and both implications of the exact test, including `single_trial_iff`. The unresolved part is the occurrence of arbitrarily late zeros. |
| [Signal.lean](lean/Signal.lean), [Predictor.lean](lean/Predictor.lean) | Score bounds, telescoping and the prime-advantage inequality with its finite remainder. The asymptotic specialization uses the prime number theorem on paper. |
| [Response.lean](lean/Response.lean), [Boundary.lean](lean/Boundary.lean) | A different signed score is eventually above every negative tolerance. Rationality forces convergence to zero through nonpositive values. Strict positivity on arbitrarily late bands is still open. |
| [Audit.lean](lean/Audit.lean) | The two hypotheses of [OneWindow.lean](lean/OneWindow.lean) imply the exact pinned declaration via the earlier R3 reduction. |
| [LowerBound.lean](lean/LowerBound.lean), [GrowingBit.lean](lean/GrowingBit.lean) | The deterministic inequalities in the residue estimates and the arithmetic transition in the growing-bit theorem. |
| [Hybrid.lean](lean/Hybrid.lean), [WordCore.lean](lean/WordCore.lean), [Packets.lean](lean/Packets.lean) | Finite configurations imply the stated tail estimates or binary words, with conditional implications to the pinned target. |

## Analytical results

The [manuscript](paper/main.tex) includes the detailed proofs. The sieve arguments have not been formalized in Lean.

* For the unconditioned primes, the first short-window statistic has lower limit at least $1/12$. The target requires values strictly greater than 1 on arbitrarily late bands, together with a separate unbounded reciprocal statistic.
* Write $s=\log_2\log X$ and $b=\lfloor s/10000\rfloor$. Every sufficiently large interval $(X,2X]$ contains at least $X\exp(-O((\log X)^{0.49}))$ primes at which the fold of the preceding $b+1$ gaps gives residue $2^b$ modulo $2^{b+1}$, followed by residue zero one rank later. The constructed runs have a large following gap.
* Two conditional routes use strong progression estimates of level $1/2$. One uses one prescribed family with at most $\lfloor0.83s\rfloor+4$ simultaneous prime positions. The other requires many choices of shifts with size up to $\lfloor0.66s\rfloor$. There is an alternative with no congruences, using a mean-square estimate over one more prime shift. The manuscript specifies the range and required error in each hypothesis. All these inputs are open.
* A positive operator construction explains a limitation of combining the continuum single-prime quadratic estimates, even with access to every test vector.

## Reproduction

Use an existing [formal-conjectures checkout at 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the pinned Lean 4.33.1 toolchain, Lake and its dependencies. The checker uses a temporary output directory and compiles every research module afresh. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The formal check prints the axiom lists. The standalone linter notes that the submitted `OneWindow.lean` begins with ordinary comments. It is intentionally byte-identical to the submission. The finite tests require Python 3.10 or later with its standard library and a C++20 compiler supporting unsigned 128-bit integers. Run Python with assertions enabled. The typesetting script uses pdfLaTeX with the packages listed at the top of `main.tex`. The two passes resolve cross-references.

The [tests](tests/) include finite calculations in the local sieve model, the moment comparison, the Fourier inversion and a matrix completion. These check algebraic identities. The [tables](tests/windows/) concern actual primes. The streaming sieve covers 20 bands, $8\le j\le27$. A direct sieve independently recomputes 13 bands through $j=20$. Columns ending in `1e12` use integer units of $10^{-12}$. The response table gives outward bounds. The forecast table gives floors and an exact comparison. At $j=20$ the selected-width test has 1,016,231 zeros out of 1,048,576 starts. No finite count establishes infinitely many zeros.

## Provenance

The [parent R3 reduction](https://github.com/lefttosolve2/open-math-agents/pull/166525) and the [short-window reduction](https://github.com/lefttosolve2/open-math-agents/pull/260288) are included for reproducibility. The latter is a reduction with two open hypotheses. Its SHA-256 is `e8317e5cd8668d8925600dd5e569f3e8c51870bb1b7315df2d060c20199c40f0`. The earlier remote-block module and the two reduction headers retain their original source credits. See [NOTICE](NOTICE) and [LICENSE](LICENSE).
