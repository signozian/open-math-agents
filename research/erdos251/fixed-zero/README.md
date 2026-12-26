# Weighted prime sums at a fixed grid

[Paper](paper/fixed-zero.pdf) · [Source](paper/main.tex) · [Problem 251](https://www.erdosproblems.com/251)

**The irrationality of the full prime sum remains open.** This study gives a sharp concentration bound, three equivalent tests at a fixed rational grid and exact finite exclusions. It uses $p_0=2$ and $S=\sum_{i\ge0}p_i/2^{i+1}$. The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/251.lean) asks about $2S$.

## A bound for every interval

Take the first $2n$ primes. Omit any subset $A$ of the first $n$, then close ranks to get a finite sum $X_A$. Write $B_i$ for the finite tail starting at $p_i/2$ and ending at input rank $2n-1$, minus $p_i$. If $B_n\ge1/4$, put

$$
w_{i,n}=\frac{p_{i+1}-p_i}{p_{i+1}-p_i+3B_{i+1}},\qquad
w_n(A)=\prod_{i\in A}w_{i,n}.
$$

Every closed interval of length $2^{-n-2}$ captures total weight at most one, and the interval ending at the unedited value attains one. The coefficient is optimal for the local potential in [OmissionWeight.lean](lean/OmissionWeight.lean).

Fix $0<r<1$. The original problem is equivalent to the following strict estimate. For every integer $d\ge1$ and $a\in\mathbb Z$, some positive $n$ with $16d\cdot100(2n+2)^2\le 2^n$ must satisfy

$$
\sum_{\substack{\varnothing\ne A\subseteq\{0,\ldots,n-1\}\\
|dX_A-a|\le 2^{-n-3}}}
r^{|A|}w_n(A)<r/2600.
$$

In particular $r=1/2$ gives a rational test. [WeightCriterion.lean](lean/WeightCriterion.lean) proves the equivalence. Obtaining the strict bound for every required center is the missing step.

## Two further tests

* [NaturalCount.lean](lean/NaturalCount.lean) uses uniform counts at fixed omission size. It requires at least one omission before rank $n$ and allows arbitrary late completions. The comparison uses integer remainders.
* [PressureEquivalence.lean](lean/PressureEquivalence.lean) uses a finite array of lower bounds on integer paths. [MovingCut.lean](lean/MovingCut.lean) stops when the number of retained labels first reaches $n$.

## Exact computations

At $n=1,048,576$ the following allowances exclude every hit within $2^{-n-3}$ after multiplication by $d$, with omissions allowed **anywhere** among the $2n$ inputs. No early omission is required. A larger omission allowance could still be valid.

| Denominators | Maximum omissions certified |
|---|---:|
| 1 and 2 | 411,339 |
| 3 | 400,708 |
| 5 | 400,125 |
| 7 | 399,312 |
| 11 | 400,428 |
| 31 | 398,559 |
| All integers through $10^{13}$ | 8,191 |
| All integers through $10^{2461}$ | 63 |
| All integers through $10^{9859}$ | 15 |

The [variable-cut table](tests/pressure.csv) is recomputed by forward and backward minimization using separate sieves. The [simultaneous ranges](tests/strips.csv) use disjoint blocks and strict Farey enclosures. The other tables cover [full weighted trees](tests/weights.csv), [small prime masks](tests/counts.csv) and [integral controls](tests/control.csv).

## Verification

The 34 Lean modules check the interval theorem, all three equivalences and the certificate implications. The paper also proves an analytic limit over omission orders, a positive average omission fraction and a larger unweighted asymptotic. These parts and the computational runs are outside the formal verification. The study has not received external peer review.

Use Python 3.10 or later with assertions enabled and a C++17 compiler. Set CXX if the compiler command differs from c++. The largest test processes billions of integer transitions and may take several minutes. The tests create executables in a temporary directory. For Lean 4.33.1 keep [window-sieve](../window-sieve/) and [prime-erasures](../prime-erasures/) as siblings. Use a built [pinned checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with FormalConjecturesUtil available.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

The joint check requires all study directories. For the paper, use PDFLaTeX and Python with ReportLab. The build writes paper/main.pdf.

~~~sh
./paper/build.sh
~~~
