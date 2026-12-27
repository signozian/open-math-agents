# Empty multiplier intervals for the binary prime series

[49-page paper](paper/empty-intervals.pdf) · [Formal dichotomy](lean/Saturation.lean) · [Survey implications](lean/SurveyFloor.lean) · [Positive witnesses](tests/prefix.csv)

**Erdős Problem 251 remains open.** Write $S=\sum_{i\ge0}p_i2^{-i-1}$ with $p_0=2$. The [pinned declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/251.lean) asks for the irrationality of $2S$.

## The finite record

Take the first $2n$ primes. Omit any subset of the first $n$ and reindex the remaining terms from one. Let $X_A$ be the resulting finite sum, in the one-based normalization. Count a multiplier $m$ once if $mX_A$ lies within $2^{-n-3}$ of an integer for at least one mask. The empty mask is included.

For $t\ge64$ set $n=251t$ and $V_{2n}=\sum_{j<2n} p_{2n+j}/2^{j+1}$. Take $2^{250t}$ consecutive multipliers beginning at $\lceil2^n/(12V_{2n})\rceil$. Write $G_t$ for the longest consecutive interval on which every mask misses. Define

$$
R_t=\min(2^{55t-1},\max(G_t,G_{t+1})).
$$

* [Monotonicity](lean/GapRecord.lean) holds for every $t\ge64$. The definition uses only the two indicated scales.
* [A rise from below the cap](lean/JumpLaw.lean) at $t\ge256$ forces the cap to be attained for every $u$ between $t+3$ and $8(t+3)$.
* If $S$ is rational with reduced denominator $d$, the record equals $d-1$ as soon as the cap reaches $d$. If $S$ is irrational, the record attains its cap on arbitrarily late intervals $[J,8J]$. Both equivalences to the pinned type are in [Saturation](lean/Saturation.lean).

These statements are closed Lean proofs. Their key estimate [counts distinct multipliers](lean/UnionEstimate.lean) simultaneously over all masks outside one possible divisibility progression. Positive-order exceptions in the critical interval have successive scale ratios greater than $7/5$. The paper gives a matching growth exponent of $0.77290780478\ldots$ in the upper dyadic half outside logarithmically many input lengths, using the earlier [odd-residue theorem](../exact-residues/README.md).

## Arithmetic scope

[PairedGaps](lean/PairedGaps.lean) gives the closed lower bound $2^{1120}$ whenever $251t\ge42\cdot10^{15}$, and a second result with the earlier measured input. The new [57 integer inequalities](lean/RowCover.lean) have the following consequences in Lean.

* For every $64\le t\le20\,971\,520$ there is a simultaneous empty interval of length $2^{55t}$ at that very scale.
* For every $t\ge64$ the lower bound for $R_t$ is the smaller of its cap and $2^{1\,195\,376\,640}$.
* For $0\le v\le5\,263\,851\,520$ and $1\le b\le2^{1\,195\,376\,640}$, the distance of $2^vbS$ to the integers exceeds $2^{-7\,654\,605\,056}$.

The [computation](tests/range.csv) uses two programs with independent sieves and different word assemblies. Both use GMP for large products. The first produces candidate multipliers. The second checks the strict inequalities directly. A separate Python check verifies the first 15 rows. The 57 checks are external hypotheses in Lean. The kernel does not run a sieve of more than seven billion primes.

## Other tests

The positive tests, the asymptotic results and the irrationality exponent formulas are proofs on paper. They have not been externally peer reviewed. Seven [explicit odd multipliers](tests/witness.csv) meet the even-integer test of Theorem 4. Another [28 witnesses](tests/prefix.csv) use actual deletions among just the first $\lceil2\log_2 n\rceil$ primes, with $n$ up to 27,878. Each can be rechecked by literal deletion and a single modular product. Unbounded occurrence is the missing assertion.

## Reproduction

Use Python 3.10 or newer with assertions enabled. The small checks use only the standard library. The full survey requires a 64-bit GMP installation with the C++ interface, a C++17 compiler, several GB of working memory and a temporary stream of 717,225,528 bytes. Set GMP_PREFIX if the compiler needs an explicit prefix. Section 47 of the paper gives the stream digest.

Use Lean 4.33.1 with the pinned formal-conjectures revision and its dependencies already built. Keep the preceding research directories as siblings. The individual driver checks 41 new files and 175 selected axiom reports. The parent driver checks the pinned target and 547 research modules together. The paper build needs ReportLab and pdfLaTeX.

~~~sh
./tests/check-all.sh
./tests/check-range.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
./paper/build.sh
~~~
