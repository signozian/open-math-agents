# Short histories and the binary prime series

**Erdős Problem 251 remains open.** This study proves a conditional test for the original series, a matching limit on what the test length can guarantee for general integer sequences, and a version using sparse observations.

[Paper](paper/short-history.pdf) · [Source](paper/main.tex) · [Lean criterion](lean/PhaseCriterion.lean) · [Numerical data](tests/prime-bands.csv)

## The consecutive test

Index the primes from $p_0=2$. Take $N=2^j$, $G=(p_{2N}-p_N)/N$, and $L=\log_2 G$. On a completed band compute a score using the distances from an integer $m$ to the $k$ primes strictly below it. Compare its mean at the primes with its mean at all integers in $(p_N,p_{2N}]$. The parameters are common to the two samples.

For fixed $0<c<\sqrt2$, use $k=\lfloor L-c\sqrt L\rfloor$. If the prime series is rational, the explicit test in Section 4 has discrepancy asymptotic to a specified complex number. After normalization the score is bounded, and the predicted magnitude is $G^{-c^2/2+o(1)}$. With $k=\lfloor L-L^{1/3}\rfloor$ the predicted magnitude is larger than any fixed inverse power of $G$ eventually.

An upper bound less than half the predicted magnitude on arbitrarily late bands would prove irrationality, using the factorial multiplier in Section 2. **This arithmetic bound is the missing step.** The band comparison is exact up to the explicit allowance in Section 5, and the asymptotic estimates use the prime number theorem.

## Two distinctions

The integer example is an increasing sequence $x_n\sim n\log n$ with an integral binary sum. Even the largest discrepancy among all bounded rules reading only those $k$ previous offsets has the same order as the guaranteed signal for multiplier one. The construction uses integer gaps, with no claim that the entries are primes.

The sparse version reads at most $\lfloor\beta L\rfloor$ specified previous positions per rule for any $2/3<\beta<1$. These positions can lie anywhere among the last $\lceil2L^2\rceil$ prime ranks. The entire mixture can involve the whole longer range. The lower bound on the average discrepancy is smaller in this version.

## Verification

The eleven new Lean modules verify the finite identities, error estimates, and conditional implication to the pinned declaration. They also check the integer update, geometric comparison and sparse product bound. The limiting estimates, probability construction and assembly of the sparse mixture are paper proofs. They have not received independent peer review.

The tests check 9,330 reverse-path probabilities exactly, direct integer-by-integer comparisons against endpoint formulas, the geometric identity and the sparse truncation. The scale table uses integer and rational inequalities under stated size hypotheses. The 40 numerical cases on the actual primes include all-integer and odd-integer samples. They do not establish a limiting estimate.

## Reproduction

Keep [window-sieve](../window-sieve/) as a sibling. Use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with its dependencies installed. From this directory run

~~~sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
~~~

The numerical tests use Python 3.10 or newer with assertions enabled and only the standard library. The paper requires pdfLaTeX, the packages in its preamble, and Python with ReportLab for the chart. The PYTHON environment variable may select that interpreter.
