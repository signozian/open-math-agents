# Information in prime positions and exact binary carries

[Paper](paper/position-reports.pdf) · [LaTeX source](paper/main.tex) · [Lean correction theorem](lean/UniformMarginals.lean) · [Actual prime criterion](lean/ReportCriterion.lean)

**The irrationality of the prime series at ratio two remains open.** This study determines an information cost in a comparison experiment, gives a bound on genuine prime addresses, and proves a finite theorem about matching joint probabilities.

## The arithmetic experiment

Write $p_0=2$, $G=\log X$ and $s=\lfloor\log_2 G\rfloor$. Start at a uniform prime in $(X,2X]$ and keep $m=s+12+\lceil\log_2 d\rceil$ consecutive primes, with fixed positive integer $d$. The observer gets relative cell indices, residues at an odd modulus, and the same function of the internal address at each position. There are $L\sim s$ internal bits. The stride can make all alternatives agree modulo every prime up to a growing cutoff.

Given a record, compare independent uniform choices in the corresponding lists with choices admitting positive heights $r_j$ such that

$$
2r_j=r_{j+1}+x_{j+1}-x_j,\qquad d r_j\in\mathbb Z,\qquad r_m\le 2G .
$$

A law matches order $q$ when it reproduces every joint probability on up to $q$ exact positions. Let $D_F$ be the first order of failure in the report $F$, with the conventions of Section 3. Let $H(F)$ be the mean log base two of a list size under a single uniform address. Theorem 1 proves

$$
1+\inf_{H(F)\ge h}\mathbb E_{\mathrm{pr}}D_F
 \asymp_d 1+\frac{h}{\log_2(2L/h)},\qquad 0\le h\le L.
$$

The quotient is zero at $h=0$. The lower bound averages over the actual prime records. The upper bound uses a Hamming code and holds on every record with distinct cells. At $h=3\log_2 s$ this gives a bounded order. A separate theorem shows that the actual prime positions retain at least $(2-o(1))m\log_2 s$ bits of joint entropy given this entire relative record.

When a common report discloses at most $s^{1-\delta}$ bits per address on average, Theorem 5 gives exact matching through $(1-o(1))s$ positions with probability tending to one. Section 18 explains how fields chosen differently at different ranks can instead predict one bit on all compatible replacements. The responses of a common menu capable of this robust prediction must carry almost $L$ bits in total.

## A finite result on product spaces

For independent uniform letters, let a nonnegative weight $h$ satisfy $1-h=\operatorname{Re}\sum_t a_t\prod_i \xi_{t,i}$, where each factor is a unit phase of a single letter. Define

$$
\Delta_t=\sum_i(1-|\mathbb E\xi_{t,i}|),\qquad
\epsilon=2\cdot 6^{3q}\sum_t |a_t|\exp(-\Delta_t/4).
$$

For $q\ge1$ and $\epsilon<1$ there exists a probability density $w$ preserving every joint inspection of at most $q$ letters with $|w-h|\le\epsilon h$ pointwise. The constant is independent of the number of letters and their alphabet sizes. The Lean proof includes the interpolation operator, its coefficient sum and the reverse bound needed for positivity.

| Module group | Checked result |
| --- | --- |
| MaskAverage, MaskCylinder, SignedMasks, MaskReverse, MaskLaw | Coordinate averages, signed combinations, reverse inequality and support correction |
| MaskCharacters, MaskBernoulli, ModeLoss, PhaseDeficit | Factorization, two independent masks, Fourier estimates and deficit propagation |
| TensorNoise, MaskInterpolation, ExtrapolationCost, CosineNodes, NodePrice | Polynomial recovery, coefficient signs and the Chebyshev bound |
| ProductCorrection, UniformMarginals, JointTests | Dimension-free correction, exact cylinders and arbitrary joint tests |
| PacketCode, ProductLayers, LayerEstimate, LayerMean | Code cell bijection, elementary symmetric terms, remainder and factorial estimates |
| SparseMajorant, MajorantTest, ReportCriterion | Pointwise majorant, exclusion of matching and a conditional implication to the pinned statement |

## What would finish the prime problem?

The estimator in equation (21) uses the phase at the reported centers and a sum of terms each inspecting a bounded number of exact positions. The independent mean is below 0.5. For the true prime choices the mean must be at least 0.99 asymptotically if $d$ clears the series denominator. Proving (26) for every $d$ would therefore suffice. Neither the entropy bound nor the nearly uniform label law from Theorem 6 proves that estimate. The latter theorem allows an arbitrary message fixed before the labeling table is chosen. The center phase depends on that table.

The number theory and asymptotic results are proved on paper. The Lean implication uses the finite price in equation (27) and requires an explicit successful test for each multiplier.

## Verification

The [correction table](tests/costs.csv) uses exact rational systems for six ternary examples. The verifier also checks 32,906 Hamming cells. The [prime table](tests/scores.csv) contains all 88 integer comparisons on 32,768 consecutive starts, including 58 strict and 30 inconclusive results. The selected parameters are finite illustrations. Extending the same table to more fixed multipliers would still leave the universal estimate open.

Use Python 3.10 or later with assertions enabled for the numerical checks. These require only the standard library. Keep [window-sieve](../window-sieve/), [short-history](../short-history/) and [position-thresholds](../position-thresholds/) as siblings for the Lean check. Use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with built dependencies. The combined check needs all sibling studies.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

Regenerate the numerical tables and rebuild the paper with PDFLaTeX and ReportLab.

~~~sh
python3 -B tests/model.py --write
python3 -B tests/verify.py --write
./paper/build.sh
~~~
