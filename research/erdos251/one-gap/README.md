# A single future prime gap and Erdős Problem 251

**The original irrationality question remains open.** Write $p_0=2$, $g_i=p_{i+1}-p_i$ and $S=\sum_{i\ge0}p_i/2^{i+1}$. The formal target uses $2S$. The results in this directory build on the [window-sieve study](../window-sieve/).

## A finite comparison equivalent to the original problem

At prime $p_e$ the rule fixes a multiplier $d_e$, a width $K_e$ and a positive prediction $U_e$ using only the preceding gaps. Each later gap $g_{e+h}$ can meet the prediction on its own if

$$
\frac{(h+1)(h+2)}{2^{h+1}}g_{e+h}\ge U_e.
$$

Only $0\le h<32+4\lfloor\log_2(e+8)\rfloor$ are tested. If $S$ is rational, then for every sufficiently late $e$ some gap meets the prediction. Irrationality is equivalent to having arbitrarily late ranks at which **all** the displayed values are strictly below $U_e/d_e$. This stronger failure is called a strict miss in [the paper](paper/main.tex).

The rule is in Section 1. Its key property is in Section 3. From any start, take the last gap satisfying a size condition, then the last gap satisfying a second condition with a smaller threshold. At this endpoint the past window reaches the original start and the discounted future gaps are all small enough. This remains true when the start is close to an unusually large gap.

* [OneGap.lean](lean/OneGap.lean) contains the natural-number comparison and both directions of the equivalence in `OneGap251.pinned_iff`.
* [Past.lean](lean/Past.lean) contains the past-only choice of width and the coverage lemma.
* [Future.lean](lean/Future.lean) proves that the finite maximum bounds the complete infinite gap tail.

The width differs from $\log_2\log X+\log_2 C_e$ by a bounded amount in mean on $X<p_e\le2X$, where $C_e$ is the slowly growing allowance in the paper. A separate fixed-denominator version has a bounded mean error from $\log_2\log X$ itself. These length estimates are paper arguments using a prime-pair upper sieve. The question of arbitrarily late strict misses remains unresolved.

## A second test on the unmodified series

For each fixed $C>0$ the exponential rule in Section 11 assigns a score in $[0,1]$ to each integer before its primality is observed. Let $P$ and $M$ be the mean scores on primes and all integers in the same interval. [Advantage.lean](lean/Advantage.lean) proves that rationality would force $P>C M+\exp(-2160 C)/2$ on all sufficiently late dyadic rank bands. One $C$ for which this fails on arbitrarily late bands would suffice. [Intensity.lean](lean/Intensity.lean) proves the finite inequality for any positive slope. [BandLength.lean](lean/BandLength.lean) proves the elementary lower bound for the span.

## A different series with every prime coefficient

Sections 14–23 prove irrationality when each prime is inserted after $\lceil\log_2(6\log\log(n+16))\rceil$ bits. They also give normality at larger spacings, and two sparse constructions where nearly all the widths remain one. One of these changes the cumulative exponent by $n^{o(1)}$ using intervals chosen by prime counts. The sieve estimates and normality arguments are on paper. [ClockCode.lean](lean/ClockCode.lean) checks the finite code transfer and the congruence for a gap when recovering the word backwards. The argument still requires increased widths on the selected intervals.

## Reproduction

Keep the sibling directory [window-sieve](../window-sieve/) in place. Use the existing [formal-conjectures revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1, Lake and the pinned dependencies. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The formal check compiles the necessary sibling modules and the seven modules here in a fresh temporary directory. The analytic proofs are outside the Lean audit. The finite test suite needs a C++20 compiler and Python 3.10 or later with assertions enabled. The typesetting script uses pdfLaTeX with the packages listed in the preamble.

The [one-gap table](tests/one-gap.csv) records 518,571,979 strict misses in 536,870,656 trials. Only the multipliers one and two occur in that finite sample. Each row for $j$ covers $2^j\le e<2^{j+1}$. The segmented sieve covers 21 bands. An independent direct sieve recomputes 11 of them with the complete horizon. The column `miss` uses the ordinary threshold, while `strict_miss` uses the stronger test. The last six columns give the sum and maximum of the width, the selected past lag and the first maximizing future offset.

The [geometric score table](tests/scores.csv) is a finite illustration with $\exp(-t)=j/(j+c)$. These slopes make the scores rational in the observed range. All numerical columns ending in `1e12` are floors after multiplication by $10^{12}$. The [count file](tests/score-counts.txt) records $j,k$, the physical span, and for each integer argument in order the number of prime endpoints with this nonnegative argument, the count of endpoints with the argument clipped at zero, and the count of initial arguments. The resulting sums are evaluated with integer arithmetic. The [clock test](tests/clock.py) checks the transfer on finite rational examples and exhausts small residue lifts.
