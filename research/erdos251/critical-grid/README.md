# Prime tails on dyadic grids

[Paper](paper/critical-grid.pdf) · [Source](paper/main.tex) · [Problem 251](https://www.erdosproblems.com/251)

**The full prime problem remains open.** This study gives bounds at the fixed center zero and at arbitrary shifts. It also proves a sharp threshold for eventual agreement of sparse rational representations on prime sublists. The starting point is the [fixed-grid study](../fixed-zero/).

## Main estimates

Take the first $2n$ primes, starting at $p_0=2$. A mask omits a subset of the first $n$ ranks. All remaining primes in the list are retained and assigned consecutive binary weights starting at $1/2$. Use the original omission weights from the preceding study with no additional damping by the cardinality. A hit at denominator $D$ and shift $u$ means that $D$ times the finite value is within $2^{-n-3}$ of $u$ modulo one.

* For $D=2^v d$ with $d$ odd, the total hit weight is bounded by a constant depending on $\varepsilon$ times $2^{v(\sigma+\varepsilon)} (\log(2D))^{41/59+\varepsilon}$, uniformly in $n$ and $u$ when the terminal height is at least $1/4$. In particular the odd case is sublogarithmic.
* The exponent $0<\sigma<\log_2(4/3)$ is defined by the prime gap products in Section 5. It is sharp for arbitrary shifts. The [finite product table](tests/profile.csv) encloses 13 roots using rigorous bounds on the infinite prime tails.
* A comparison across five consecutive input lengths is equivalent to the original irrationality assertion. [Amplification.lean](lean/Amplification.lean) proves the equivalence. We still need to prove the strict saving in equation (9) at zero for every base denominator.
* The endpoint mass in Sections 15–19 is described by a countable family of exact paths. The transition rules also admit a sharp first-order optimization over normalized local potentials in Sections 26–30.

## Sharpness on sublists

If two sparse omissions give rational values and the ratios $G_{i+1}/(2G_i)$ at omitted sites are eventually at most $1/3$, the masks must agree eventually. Here sparse means $o(N/\log N)$ omissions through rank $N$, and $G_i$ is the unedited normalized tail less the current label.

The constant is sharp even on increasing lists of actual primes with any prescribed relative density in $(0,\rho_*]$, where $\rho_*$ is the [earlier retention threshold](../prime-erasures/) of about 77.29%. For any fixed rational $x$ above the full sum and cap $c>1/3$, such a list can have an irrational value yet admit continuum many arbitrarily sparse deletion patterns giving exactly $x$, with ratios below $c$ and pairwise differences at infinitely many sites. The ambient list here is a proper sublist. The construction requires room between selected labels and gives no such representation for the complete primes.

## Verification

The 21 Lean modules verify the stronger square potential, the integer-grid bound, the order-wise removal of the odd factor, prefix inequalities, the five-length criterion, deterministic coalescence and switch identities. See Section 32 for the exact scope. The infinite-product estimates, arithmetic sieve, weak limits, local optimization over functions, prime construction and finite computations have separate arguments outside Lean. The study has not received external peer review.

The standard-library tests include [72 exact shifted-grid scans](tests/weights.csv), [maxima over all odd denominators](tests/odd.csv), [dyadic benchmark sums](tests/dyadic.csv), [finite root enclosures](tests/profile.csv) and [14 prime switches](tests/switches.csv). Columns measured in millionths are rounded down. The switch tests check every label by trial division and verify the two extreme terminal values exactly.

Use Python 3.10 or later with assertions enabled. The Lean 4.33.1 checks require [window-sieve](../window-sieve/), [prime-erasures](../prime-erasures/) and [fixed-zero](../fixed-zero/) as sibling directories. Use a [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with FormalConjecturesUtil available. The joint verifier uses the whole research tree.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

Build the paper with PDFLaTeX and a Python interpreter with ReportLab. The build writes paper/main.pdf.

~~~sh
./paper/build.sh
~~~
