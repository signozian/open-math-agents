# Uniform bounds at zero for the binary prime series

[Paper](paper/average-zero.pdf) · [Lean entry points](lean/) · [Survey output](tests/cover.csv) · [Small exact tests](tests/averages.csv)

This study concerns [Erdős Problem 251](https://www.erdosproblems.com/251). Write $p_0=2,p_1=3,\ldots$ and $S=\sum_{i\ge0}p_i/2^{i+1}$. The pinned problem asks whether $2S$ is irrational. **The irrationality question remains open.**

## The experiment

From the first $2n$ primes, omit any subset $A$ of the first $n$ and close ranks. Write $X_A$ for the resulting finite sum at weights $1/2,1/4,\ldots$. The last $n$ primes are always retained. With $g_i=p_{i+1}-p_i$, let

$$
B_i=\sum_{j<2n-i}2^{-j-1}p_{i+j}-p_i,\qquad
w_n(A)=\prod_{i\in A}\frac{g_i}{g_i+3B_{i+1}}.
$$

All quantities are rational and can be compared with integer arithmetic. Put

$$
Z_n(d)=\sum_{A:\;\|dX_A\|\le2^{-n-3}}w_n(A),\qquad
M_n(D)=D^{-1}\sum_{1\le d\le D} Z_n(d),
$$

where the norm denotes distance to the nearest integer. The sum includes the empty mask with weight one. Under independent omissions with the displayed odds, $Z_n(d)$ equals the probability of hitting zero at the stated tolerance divided by the probability of no omissions.

## What the proofs establish

| Scope | Bound | Verification |
| --- | --- | --- |
| Every $n\ge2^{32}$ and each $1\le d\le 2^{7296}$ | $Z_n(d)<2^{-8192}$ | [IndividualCharge](lean/IndividualCharge.lean) with the survey |
| Every $n\ge2^{32}$ and every $D\ge1$ | $M_n(D)<2^{-7200}$ | [UniformAverage](lean/UniformAverage.lean) with the survey |
| All finite sets of $e\le261843$ omissions in the infinite prime series | $\|2^v b S_A\|>2^{-2^{32}}$ for $1\le b\le2^{7296}$ and $v+14721e\le3858744960$ | [InfiniteSparse](lean/InfiniteSparse.lean) with the survey |
| One common 8192-label run retained, $n\ge42\cdot10^{15}$ and every $D\ge1$ | Restricted mean below $2^{-1024}$ | [ClosedAverage](lean/ClosedAverage.lean), fully checked in Lean |
| No omissions, same large input lengths and all $D$ | Fraction of hitting multipliers at most $1/(2^{1120}+1)$ | [ReservedCriterion](lean/ReservedCriterion.lean), fully checked in Lean |

The first three statements use [Measured](lean/Measurement.lean), an explicit finite hypothesis. It consists of integer comparisons on 262,144 disjoint blocks of 14,720 prime labels, with the first 300 blocks excluded from the lower sum. The computation checks 3,858,759,680 consecutive primes and 13 more for the gap estimates. Two programs perform independent sieves and arithmetic. The Lean implication and the external computation are separate parts of the argument.

[MeanZeroCriterion](lean/MeanZeroCriterion.lean) proves that the pinned target is equivalent to obtaining arbitrarily small positive upper bounds for $M_n(D)$ at arbitrarily late $n$, simultaneously for all $D$. The [same statement](lean/ReservedCriterion.lean) holds with a fixed reserved run. Both equivalences hold without any survey assumption. A fixed positive bound, however small, permits a sufficiently large rational denominator.

## The multiplier range

The paper proves an ordinary limit at the explicit finite scale $D_n=\lfloor2^{n-3}/p_{2n}\rfloor$. The mean on $D_n/2<d\le D_n$ tends to the reciprocal of the full denominator of $S$ if rational, and to zero if irrational. On each compact subinterval of the normalized multiplier range avoiding the breakpoints $2^{-e}$, the local version permits intervals of length at least $n^{1.52}$ and removes at most one specified multiplier. The proof of these limits is in the paper.

[Six finite intervals](tests/local.csv) admit no hits at all. At $n=4096$ this excludes 1,048,575 consecutive multipliers for all $2^{4096}$ masks. The test bounds the number of omissions from the unedited terminal numerator and checks only a suffix of the retained labels. At these lengths the entire mask space is covered by the exclusion.

## Reproduce the checks

Use the repository layout with the studies under one common parent. For Lean, use version 4.33.1 and a built checkout of formal-conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Run these commands from this directory, with the checkout in the environment variable `FC`.

```sh
tests/check-all.sh
tests/check-survey.sh
lean/check-lean.sh "$FC"
python3 ../check-research.py "$FC"
paper/build.sh
```

* The standard checks use Python 3.10 or later. Forward enumeration and a reverse congruence scan are compared on all four inputs. A second local check uses direct products and sets of residues. Keep assertions enabled.
* The large survey needs a C++17 compiler with unsigned 128-bit integers and 64-bit GMP with C++ support. Set `GMP_PREFIX` if the compiler needs explicit library and header paths. The temporary 239,075,328-byte stream is regenerated. The second checker reads every entry, recomputes the price sum, compares the cumulative records and checks a deliberately changed input. The expected SHA-256 is `bf1fd2a731f761f3e0a011da0148a1c9d7b4bd0411e64fef11e386aa7cc6bf29`.
* The study checker rebuilds the required earlier modules, then all 49 new modules. The joint checker builds the pinned statement and all 506 research modules together. The verification uses only the standard Lean axioms reported by the checkers.
* The paper build uses Python with ReportLab and a TeX installation with pdfLaTeX, New TX, tcolorbox and the packages in [the source](paper/main.tex). Set `PYTHON` to choose the interpreter.
