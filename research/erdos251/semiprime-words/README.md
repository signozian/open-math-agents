# Binary words in the prime and semiprime series

The paper gives a proof of disjunctivity for the infinite series of primes and semiprimes. **Erdős Problem 251 remains open.** Its series uses the primes alone.

[Paper](paper/semiprime-words.pdf) · [LaTeX source](paper/main.tex) · [Lean criterion](lean/LayoutCriterion.lean) · [Checked examples](tests/witnesses.csv)

## Result

Let $a_0<a_1<\cdots$ enumerate all integers $m\ge 2$ with at most $R$ prime factors counted with multiplicity. Set $U=\sum_{n\ge0}a_n/2^{n+1}$.

For each fixed integer $R\ge 2$ the paper proves that every finite binary word occurs infinitely often in $U$. More precisely, put $G=\log X$ and $r=\lfloor 0.01\log_2 G\rfloor$. For every sufficiently large $X$ and each $0\le h<2^r$, there are at least $X\exp(-G^{0.99})$ ranks with $X<a_n\le 2X$ and

$$
h+1/4\le 2^r\{2^n U\}\le h+3/4.
$$

The braces denote fractional part. This accounts for all terms after the chosen word. It implies irrationality. The bound allows the frequency to tend to zero.

The paper also treats a set containing all primes with additional two-prime products in a thinning progression. The primes have relative density one in that example. The last part shows that one can force disjunctivity with selected semiprime additions whose count grows arbitrarily slowly. A limiting frequency argument would need more information to apply to the prime series.

## Reading the proof

* Sections 3–5 give a finite arrangement of entries that certifies a word with its full infinite carry.
* Sections 6–19 use a sieve weight on ten groups. A prime distribution estimate applied to the large factor of each marked product gives two successful groups on a positive fraction of the weighted rows.
* Sections 20–26 give a signed lower bound for the later sites. The integral in Greaves' weighted sieve is bounded using upper rectangles with integer arithmetic.
* Sections 27–33 use the Bettin–Chandee trilinear estimate to handle two shifted divisors up to $X^{0.5149}$ each. Concentration in both later intervals completes the proof.
* Sections 34–37 examine sparse changes of the list. Sections 38–39 describe verification.

The two-factor assumption is used both in the early count and in the later lower bound. A corresponding estimate for actual prime entries is missing.

## Verification

The asymptotic arguments are on paper. Ten Lean files check deterministic, finite and conditional implications. In particular [Semi251.prime_pinned](lean/LayoutCriterion.lean) proves the original declaration under an explicit hypothesis of arbitrarily long zero layouts on primes. [RowSelection](lean/RowSelection.lean) selects the two successful groups and both later counts on one row. [SingleInsertion](lean/SingleInsertion.lean) checks the constraint on two choices of an inserted value. [FoldedLayout](lean/FoldedLayout.lean) gives the less restrictive rule used by the finite examples.

Use Python 3.10+ for the arithmetic checks. From this directory run

~~~sh
./tests/check-all.sh
~~~

The scripts use only the Python standard library and must be run with assertions enabled. They verify the sieve margin, the trilinear exponents, the ten groups and 124 finite certificates using exact arithmetic. The examples cover every word of lengths one through five on the primes and on the combined list. These are finite illustrations.

Keep the sibling directory [window-sieve](../window-sieve/) in place. For the proof checks use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with built dependencies.

~~~sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

Rebuild the manuscript with pdfLaTeX, the packages listed in the preamble and Python with ReportLab.

~~~sh
./paper/build.sh
~~~

This research note builds on the [cluster estimates](../cluster-density/) and the [earlier finite word argument](../stable-words/). The paper cites the external sieve and character estimates where they are used.
