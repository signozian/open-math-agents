# Prime gaps and Cantor series with increasing ratios

This paper treats all the primes in their original order, with an integer ratio $q_i$ at each rank. **Erdős Problem 251 remains open for the constant choice two.**

[Paper](paper/prime-cantor.pdf) · [LaTeX source](paper/main.tex) · [Finite Lean test](lean/FinitePlateau.lean) · [Weighted criterion](lean/SurplusCriterion.lean) · [Examples](tests/bands.csv)

## Result on increasing ratios

Use $p_0=2$ and define

$$
S(q)=\sum_{i\ge0}\frac{p_i}{q_0q_1\cdots q_i},\qquad J_n=\log\log n.
$$

Let the integers $q_i\ge2$ be eventually nondecreasing. The paper proves that if $S(q)$ is rational then one of the following holds.

1. There is a positive integer $a$ with $q_i=1+a p_i$ eventually. In this case the sum telescopes on a tail and is rational.
2. The ratios satisfy
$$
\limsup_{n\to\infty}\frac{q_n-2eJ_n}{\sqrt{J_n\log J_n}}\le-\sqrt{2}\,e.
$$

In particular the ratios $q_n=\max(2,\lceil 2e\log\log n\rceil)$ for large $n$ give an irrational sum. The fast-growth case was studied previously in [On the irrationality of Cantor series](https://doi.org/10.1515/crll.2004.038). The argument here uses monotonicity, including in the choice of long intervals of equal ratios.

## The arithmetic comparison

Section 6 gives a short description of a block of consecutive gaps whenever the initial sum has a fixed denominator. A growing-dimensional upper sieve counts possible starts. The factorial in the sieve cancels against a simplex volume because only the first remainder in the description is free.

Theorem 2 is an unconditional lower bound on the frequency of intervals with more primes than the state count allows at the indicated ratios. It is proved using a square with restrictions on both the product of the divisors and the number of active sites. Theorem 3 gives a sharp upper bound for a complete-period comparison of nonnegative congruence weights at a specified second-moment cost. This describes a limitation of the method. Actual intervals can have larger counts.

For $q_i=2$, Section 31 isolates a simultaneous small residue and short span that rationality would force on many blocks. A sufficiently small upper bound for this count is missing. The growing-ratio estimate does not supply it.

## Formal and finite checks

The asymptotic sieve estimates are paper proofs. Thirteen Lean modules prove the exact recurrences, positivity on a sufficiently long constant interval, reconstruction of all the offsets, a finite weighted-count comparison, the rational telescoping case and the stabilization step. The implications to the pinned declaration require an explicit family of finite obstructions.

The sample scripts count 7,750,406 translations over ten rank bands. After exploratory scans, the final parameters give 45 strict comparisons for the five fixed denominators 1, 3, 5, 7 and 19. The first band has no high intervals. [Individual examples](tests/witnesses.csv) record the starting rank and terminal residue needed for independent checks. Changing the finite settings or scanning more denominators would still leave the general case open.

To verify, keep the [window-sieve](../window-sieve/) and [semiprime-words](../semiprime-words/) sibling directories. Use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with built dependencies. The numerical scripts need Python 3.10+ with assertions enabled and use only the standard library.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

The finite checks include the recurrence for variable ratios, a complete small sieve square, a four-band interpolation, signed measures and the two truncation constraints. The prime tables can be regenerated with the following command.

~~~sh
python3 tests/verify.py --write
~~~

Use pdfLaTeX and Python with ReportLab to rebuild the paper.

~~~sh
./paper/build.sh
~~~
