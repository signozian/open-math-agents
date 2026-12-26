# How many exact prime positions can a binary carry conceal?

**Erdős Problem 251 remains open.** This study proves a sharp observation threshold for a specified comparison experiment, gives a separate bound on guessing the actual primes, and states a sufficient empirical estimate in Section 20.

[Research paper](paper/position-thresholds.pdf) · [Source](paper/main.tex) · [Finite estimate](lean/PriceComparison.lean) · [Conditional Lean implication](lean/ProfileCriterion.lean)

## The threshold

Put $G=\log X$ and $s=\lfloor\log_2 G\rfloor$. Take the first $m$ primes in a window of length $\lceil 8mG\rceil$ at a uniform integer start between $X$ and $2X$. Reveal their occupied cells of width about $G/s^5$. In each such cell reveal the entire list of sites surviving the primes through $X^{1/s^{a+5}}$, for fixed $a>0$. Typically these lists have size $s^{a+o(1)}$.

Compare independent uniform choices from the lists with choices allowing a path of positive heights. On a row $x_1<\cdots<x_m$ these satisfy $2r_j=r_{j+1}+x_{j+1}-x_j$, $d r_j\in\mathbb Z$ for fixed $d>0$ integral, and $r_m\le G^3$. A law matches order $q$ when every joint marginal on at most $q$ exact positions agrees with the independent law. All tests may use the revealed information.

On good records occurring with probability bounded below, for $m=\lceil c s\log_2 s\rceil$ and fixed $c>0$ the largest matching order has

$$
\frac{q}{s}=\max\left(\frac12,1-\frac{2c}{a}\right)+o(1).
$$

For $m=6s$ this ratio tends to one. The statements use fixed margins on either side of the limit. At the lower orders we can put positive mass on every choice in an entire prescribed dyadic interval of residues of the position fold. For a suitable interval the heights are even integers with final value at most $2G$. At higher orders a sum of bounded tests separates the laws.

The product of modulated coordinate projections counts every repeated average. A finite shift filter isolates a node and cancels all older spacing factors on each branch of the expansion. The resulting reciprocal distance sum determines the sloping part of the threshold. A separate frequency count by binary digits gives the half-order range. In the other direction the phase test uses a common odd multiplier, a partition of the ranks and a weighted expansion of the small tail factors.

## What is known about the true positions

The occupied cells and the lists are genuine. A replacement can be composite. The paper makes no assumption of uniformity on the true prime positions. For $a>1$ Theorem 3 gives an unconditional lower bound of $(a-1-o(1))m\log s$ in natural units on their conditional entropy given the record, under the count and singleton requirements. The loss exceeds the size of the remaining binary constraint. Theorem 4 concerns a complete residue period with another cutoff and preserves additional congruence tests there.

For every fixed $d$ with $dS$ integral the genuine prime statistic in Theorem 2 must have normalized discrepancy tending to one. A strict improvement along a sequence of scales for each $d$ would prove irrationality. This estimate is open. The proof charges all terminal heights by their sum over translations.

## Finite verification

The asymptotic arguments are on paper. Fifteen Lean files verify the following ingredients.

| Files | Scope |
| --- | --- |
| WeightedExtension, ExactMarginal, ProfileLaw | Weighted real Hahn–Banach correction, matching positive law and the score obstruction given finite bounds |
| BucketLift, GroupCount | Backward integer path and number of successive overlaps |
| ShiftFilter, FilterBranch | Prescribed spectral zeros, spacing product and cancellation of previous spacings |
| RankMultiplier, TailSelection, FewPositions | Common multiplier from two moments, weighted truncation, order of each retained term |
| AlignedScore, SiteFactors, RowCharge | Real comparison, decomposition of a prime word, sum over repeated endpoints |
| PriceComparison, ProfileCriterion | Finite test on true prime positions and its implication to the exact pinned declaration under an explicit hypothesis |

[Eight small profiles](tests/patterns.csv) were selected by a numerical search. The verifier reconstructs the true primes and rough lists and uses positive integer weights to check 394 paths and 966 cylinder probabilities. Each profile has a missing pattern one order higher. Three use nonconstant weights where uniform weights fail. Weight order is lexicographic over the permitted assignments. The last position corresponds to the low bit in the mask.

[The score table](tests/scores.csv) records 48 comparisons on 4,096 consecutive translations. It includes 26 positive lower margins and 22 inconclusive tests. The parameters were selected during exploration. The numerical verifiers use only Python 3.10 or later with the standard library and assertions enabled. All verifications use exact integers.

## Reproduction

For the local Lean check, keep the [window-sieve](../window-sieve/) and [short-history](../short-history/) directories beside this study. Use Lean 4.33.1 and the [pinned checkout of formal-conjectures](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its dependencies built. The joint check requires all sibling studies.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

Regenerate the score table with the first command below. The second rebuilds the figures and paper with ReportLab and pdfLaTeX.

~~~sh
python3 tests/verify.py --write
./paper/build.sh
~~~
