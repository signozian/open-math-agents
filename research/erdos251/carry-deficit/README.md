# Exact zero counts for the binary prime series

[Paper, 38 pages](paper/carry-deficit.pdf) · [Source](paper/main.tex) · [Unconditional criterion](lean/FixedZeroRatio.lean) · [Certified common window](lean/CertifiedHalf.lean)

**[Erdős Problem 251](https://www.erdosproblems.com/251) remains open.** Let $p_0=2,p_1=3,\ldots$ be the consecutive primes and $S=\sum_{i\ge0}p_i2^{-i-1}$. The pinned Formal Conjectures assertion uses $2S$. The question is whether this real number is irrational.

## Finite theorem

For **each integer** $3\cdot10^{15}\le Q\le16\cdot10^{15}$ there is an interval of $Q$ consecutive starting ranks that works simultaneously for **every** integer base multiplier $1\le a\le2^{1000}$. The proportion of the exact upper count attained in that interval differs from one half by less than $1/(2\cdot10^9)$.

This is the closed Lean theorem [Carry251.certified_half](lean/CertifiedHalf.lean). The input uses the [earlier run of 2,304 consecutive primes](../positive-collisions/lean/LongRun.lean), including the certificates of primality and of every intervening composite. See [RemoteVisits](lean/RemoteVisits.lean) for the finite visits, [CommonWindow](lean/CommonWindow.lean) for the pointwise arithmetic estimate and [BalancedTotal](lean/BalancedTotal.lean) for the weighted total. A separate [finite result](lean/CertifiedDrop.lean) allows all $a\le2^{1120}$, with an interval depending on $a$ and an upper fraction of $15/16$.

## The exact zero being counted

Write $g_i=p_{i+1}-p_i$ and define $W(i,k)$ by reading $k$ consecutive gaps from rank $i$, starting at zero and replacing $v$ by $2v+g$ at each gap. For $Q\ge32$ put $K=6Q$, $V=2^K$, $M=4\cdot2^Q$. Choose $1\le a\le2^{3Q}$, and for each $1\le t\le M$ use $m=at$. Compute

$$
z_i=\left\lfloor\frac{4mW(i,K)+V}{2V}\right\rfloor,\qquad R_i=2mW(i,K)-Vz_i,\qquad D_i=R_{i+1}-2R_i .
$$

In $I=[r,r+Q)$ with $0\le r\le15Q$, let $B$ count ordered pairs $(i,j)\in I^2$ such that $g_{i+K}=g_{j+K}$. Let $C_t$ count ordered pairs satisfying the integer test

$$
D_i-2m g_{j+K}=0.
$$

[CarryMatch](lean/CarryMatch.lean) proves that these are exactly the reference pairs with $z_{i+1}$ even. Thus $C_t\le B$. The observed proportion is $\sum_t C_t/(MB)$.

Use $f(Q)$ for the greatest factorial at most $1+\lfloor\log_2 Q\rfloor$. The following conditions are equivalent to the pinned assertion.

* Some $a$ divisible by $f(Q)$ has one strict loss $C_t<B$ on some interval at arbitrarily large $Q$.
* The single prescribed base $a=f(Q)$ gives $16C_t\le15B$ for one multiplier on some interval at arbitrarily large $Q$.
* On arbitrarily late dyadic scales, every base through $2^{3Q}$ admits an interval with at least one sixteenth of the multipliers losing every reference match separately at each left rank.

These are [drop_iff and gain_iff](lean/FixedZeroRatio.lean) and [strict_iff](lean/OneMultiplier.lean). The missing step is unbounded occurrence on the unedited prime list. A rational series would attain the upper count exactly on every sufficiently late window at the denominator-clearing bases.

## Further results

* The paper gives a second short average of bases with lower limit exactly one for a rational input and one half for an irrational input. For any fixed accuracy it also constructs a deterministic list of $O(Q)$ multipliers for a uniform rotation test, with a matching linear lower bound on universal lists.
* A separate [guarded parity test](lean/ParityCriterion.lean) has a closed Lean equivalence. Its unguarded version uses one signed residue at an odd prime modulus. The paper gives a fixed positive relative loss at nine tenths of the prime moduli on a sequence of scales under irrationality.
* The last comparison in the paper uses two lengths of the same input word. Its collision count is bounded by the raw gap collision count. Under irrationality the only surviving pairs on certain long windows are diagonal.

## Reproduction

Use Lean 4.33.1 and a built checkout of [Formal Conjectures at revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Keep the sibling research directories in their original locations. From this directory run

~~~sh
lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

The local check builds the prerequisites and 33 modules with 129 selected axiom reports. The combined audit builds all 457 research modules and the pinned declaration. Only propositional extensionality, classical choice and quotient soundness are allowed. Sections 36 and 37 of the paper distinguish the formal statements from the analytic arguments and the external computations.

The standard checks use Python 3.10 or later with assertions enabled. The full prime-modulus check requires a C++17 compiler.

~~~sh
tests/check-all.sh
tests/check-prime.sh
~~~

[Full multiplier counts](tests/scales.csv) use integer floor sums across 25,689 windows. [Prime-modulus results](tests/prime.csv) cover 11,687 prime moduli and 7,633,317,287 starts with a specified modulus. [Common-endpoint counts](tests/anchor.csv) cover six scales and five lengths per scale. The finite tests include a constant-gap control. Use `paper/build.sh` to regenerate the figures and PDF with Python, ReportLab and pdfLaTeX. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
