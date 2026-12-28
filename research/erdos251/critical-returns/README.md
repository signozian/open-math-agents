# Critical radii for the binary prime series

[35-page paper](paper/critical-returns.pdf) · [Fixed-radius equivalences](lean/PinnedArc.lean) · [Exact rational optimum](lean/FareyOptimum.lean) · [Jump ratios](lean/TrueRatios.lean) · [Finite observations](tests/probes.csv)

**Erdős Problem 251 remains open.** Let $S=\sum_{i\ge0}p_i2^{-i-1}$ with $p_0=2$. The [question](https://www.erdosproblems.com/251) concerns $S$, and the [pinned formal statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/251.lean) concerns $X=2S$. All rotations here use the original unedited series.

## One fixed radius

For a step $x$, let $H(M,r)$ and $O(M,r)$ count $1\le m\le M$ whose distance from $mx$ to the nearest integer is at most $r$ or strictly below $r$, respectively. Take a reduced $p/q$ with $\delta=|qx-p|$ and $0<2q\delta<1$. Lean checks the following statements.

* The integer $H(M,\delta)-\lfloor 2M\delta\rfloor$ belongs to $\{0,1\}$ at every positive length exactly when $x$ is irrational. For rational $x$ with reduced denominator $d$, the [first excess of two](lean/FirstExcess.lean) occurs at $M=d+q$.
* Every [open count](lean/StrictOpen.lean) is strictly below $2M\delta$. Its frequency has supremum $2\delta$ exactly in the irrational case. In the rational case a smaller maximum is attained. The [nonterminal formula](lean/FareyOptimum.lean) determines it and every maximizing length from one Farey neighbor.
* For an explicit fraction with a 40,990-bit denominator $q$ and step $X$, the two-value rule holds through $2^{40993}+q$. The [new denominator bound](lean/IntervalOptimum.lean) for each normalization exceeds $2^{40993}$ and is optimal for the retained interval of uncertainty. A larger survey from [the preceding study](../principal-quotients/README.md) is separate.

## What changes at the endpoints?

A common 28,306-bit denominator $b$ yields the two critical radii $r=a-bS$ and $2r$ for $S$ and $X$. In each case the maximum closed frequency is $1/b$, attained only at length $b$. The ratio of that maximum to the open supremum begins with

| Step | Closed maximum divided by open supremum |
|---|---:|
| $S$ | [486960.081235285618791555…](tests/standard.txt) |
| $X$ | [243480.040617642809395777…](tests/pinned.txt) |

The [formal calculation](lean/DecimalData.lean) checks 3,800 fractional places of each ratio, including the bound over **every positive length**. It uses the kernel-verified prime word and separation estimates through 82,025 primes. No external numerical hypothesis is needed. Whether the ratio for $X$ is irrational is equivalent to the pinned question.

For every positive radius the count admits a strict bound $H(M,r)<C M r(1+\lfloor\log_2 M\rfloor)$. The best positive integers are 35 up to $2^{40990}$ for $S$ and 18 up to $2^{40989}$ for $X$. The [all-length version](lean/EveryLength.lean) has a residual term depending on the first untested denominator. The extended ranges at $2^{2^{31}}$ still require the finite integer conditions of the preceding study. The underlying [three-hit estimate](lean/OriginEnvelope.lean) also works in arbitrary dimension for simultaneous returns.

## What the finite prime tests measure

Sections 19–32 of the paper derive separate results from finite initial prime lists. For each sufficiently large prime label $P$, the first observation uses $5(1+\lfloor\log_2 P\rfloor)$ terms. A pair of adjacent labels eventually gives the exact denominator if the sum is rational and a diverging lower bound if it is irrational. The two orientations give different asymptotic formulas for the irrationality exponent on the irrational branch.

The programs check 82,019 prime labels, 4,572 small rational controls and 60 dyadic rows. The limiting arguments are mathematical proofs on paper. No unbounded growth claim for the actual sum follows from these finite calculations.

## Reproduction

Use Python 3.10 or newer with assertions enabled. All tests use the standard library. The individual driver takes the path of the formal-conjectures checkout with dependencies built. Use Lean 4.33.1 and keep the previous study directories as siblings. Rebuilding the paper requires ReportLab and pdfLaTeX.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
./paper/build.sh
~~~

The individual check rebuilds 115 prerequisites, 47 new Lean modules and 177 selected axiom reports. The joint driver checks the pinned declaration and 693 research modules. The article has not undergone external peer review.
