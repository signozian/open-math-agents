# Exact returns at zero for the binary prime series

[34-page paper](paper/principal-quotients.pdf) · [Return criterion](lean/ReturnCriterion.lean) · [Kernel verification](lean/ExactZero.lean) · [Larger integer checks](lean/ArithmeticInput.lean)

**Erdős Problem 251 remains open.** Write $S=\sum_{i\ge0}p_i2^{-i-1}$, with $p_0=2$, and $X=2S$. The [original question](https://www.erdosproblems.com/251) concerns $S$. The [pinned Lean declaration](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/251.lean) concerns $X$. All the bounds in this study are for the infinite sums.

## How often can a multiple be close to an integer?

Let $H_x(M,r)$ count $1\le b\le M$ with $\|bx\|\le r$, where the norm denotes distance to the nearest integer. The pinned assertion is equivalent to obtaining arbitrarily small upper bounds for $H_X(M,r)/M$ simultaneously at every positive length $M$, with the positive radius allowed to depend on the bound.

* At $r=2^{-40992}$ there is an integer $Q$ with $2^{40989}<Q<2^{40990}$. For $X$ the maximum frequency over all positive lengths is $1/Q$, attained precisely at $Q$ and $2Q$. For $S$ it is $1/(2Q)$, attained precisely at $2Q$ and $4Q$. The [full proof](lean/ExactZero.lean) includes the prime sieve, the finite continued fractions, the bound on the remaining infinite series and the equality cases.
* Put $K=2^{31}$ and $B=2^K$. At $r=1/B$, both sums have the same odd first return $q$, with $14q<B<15q$. The maximum frequency is $1/q$. For $S$ it occurs at $q,2q,\ldots,37q$, and for $X$ at $q,2q,\ldots,18q$. **There are exactly 14 hits in $[1,B]$ for each sum.** This result uses the external integer input [PeakCheck](lean/ArithmeticInput.lean). Two continued fractions supply the same 2,147,483,645-bit denominator, and a [separate direct reader](tests/direct_return.cpp) checks it using only the prime word and that denominator.

These maxima hold at two fixed radii. The required extension to unbounded savings is missing.

## Sharp logarithmic bounds

Set $\ell(b)=1+\lfloor\log_2 b\rfloor$. On each indicated range, for $1\le b,M\le L$, one has

$$
b\|bx\|>\frac{1}{C\ell(b)},\qquad
\left|\#\{1\le i\le M:\|ix+t\|\le r\}-2rM\right|<D\ell(M)
$$

simultaneously for every real $t$ and $0\le r\le1/2$. The phase includes all translated integer intervals and arc centers. Both columns give the smallest positive integers possible.

| Series | $L$ | $C$ | $D$ | Arithmetic |
|---|---:|---:|---:|---|
| $S$ | $2^{40990}$ | 35 | 11 | Lean kernel |
| $X$ | $2^{40989}$ | 18 | 7 | Lean kernel |
| $S$ | $B$ | 35 | 11 | StandardCheck |
| $X$ | $B$ | 18 | 7 | PinnedCheck |

See the [unimodular estimate](lean/ShortFraction.lean), [centered reciprocity](lean/ReciprocalSaw.lean), [reverse construction](lean/ReverseRun.lean), [closed counts](lean/ClosedCounts.lean) and [sharpness witnesses](lean/SharpCounts.lean). The exact arithmetic conditions for the two large rows are stated in the [large-range interface](lean/ArithmeticInput.lean). The paper also determines the smallest products and the optimal real thresholds to 48 decimal places using the measured streams.

For the [earlier two-scale gap record](../empty-intervals/README.md), the [new floor](lean/RecordPrice.lean) is the smaller of the cap and $2^{40990}$ at every $t\ge64$. With StandardCheck the second entry is $B$. These give maximal records through $745$ and $39\,045\,157$, respectively.

## Reproduction

Use Python 3.10 or newer with assertions enabled. The small checks use the standard library. They include exact floor sums at two 28,000-bit lengths, so they may take several minutes. The full survey requires C++17, GMP with its C++ interface and 64-bit unsigned long, several GB of temporary space and a machine with at least 16 GB of available memory. Set GMP_PREFIX if needed. The survey rebuilds the 4,294,967,552-prime input in opposite directions. It checks both digit streams, the common return and the checksums in [arithmetic.py](tests/arithmetic.py). The multi-gigabyte intermediate files are temporary. The mode DEMO_ONLY=1 exercises the small examples and rejection tests.

Use Lean 4.33.1 with the pinned formal-conjectures checkout and its dependencies built. Keep earlier research directories as siblings. The individual driver builds 268 prerequisites and 54 new modules with 188 selected axiom reports. The joint driver checks the pinned target and all 646 research modules. The paper build needs ReportLab and pdfLaTeX.

~~~sh
./tests/check-all.sh
DEMO_ONLY=1 ./tests/check-survey.sh
./tests/check-survey.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
./paper/build.sh
~~~

The external checks are reproducible computer calculations. No numerical hypothesis is added to Lean as an axiom. The paper has not undergone external peer review.
