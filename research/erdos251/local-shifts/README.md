# Local shifts of the binary prime series

[Paper](paper/local-shifts.pdf) · [LaTeX source](paper/main.tex) · [Unconditional Lean equivalences](lean/AverageCriterion.lean) · [Billion-period calculation](tests/billion.csv)

**Erdős Problem 251 remains open.** Write $p_0=2,p_1=3,\ldots$ for all primes in increasing order and $S=\sum_{i\ge0}p_i2^{-i-1}$. The pinned Lean statement uses $2S$. For a finite deletion set $E$, close up the ranks and write $S(E)$ for the new sum, keeping every later prime.

## How many deletions can produce a small shift?

For ranks $R<r\le 2R$ let $s=\lfloor\log_2\log R\rfloor$. Ask for a nonempty set of deletions at or after rank $r$ giving

$$
S(E)-S=u2^{-r}, \qquad 1\le u\le s,\quad u\in\mathbb Z.
$$

* Below $(1-\epsilon)s$ deletions almost every starting rank has no such mask, with no restriction on the final deletion. This upper bound is unconditional.
* A single exact positive shift would force rationality. Conversely, under rationality the minimum cost divided by $s$ tends to one in probability. In a window of $s+2m$ letters with $m=\lfloor\lambda s\rfloor$ and fixed $\lambda>1$, the log count in bits is $m-s+o(s)$ in probability.
* Under the same hypothesis the one fixed shift **3** attains the lower exponential rate on at least $7/200$ of the starts. Using shifts 1, 2 and 3 together recovers the admissible deletion counts across any fixed compact range of $e/s>1$ on that proportion of starts. Their least positive difference is the order of two modulo the reduced odd denominator. Theorem 4 gives the precise support and multiplicity bounds.

The first deleted prime can be reconstructed from a suffix mask, a shift and later prime offsets. Reading the labels from right to left lets one test many predictions in the same block. The supply argument constructs an interval of exact integer numerators while preserving a prescribed odd congruence. The fixed-three estimate uses the two-shift divisor calculation in Sections 35–40 of the paper.

## What would settle the original problem?

Take the first $11r$ prime labels and use the integer inequality (2) in the paper. The width parameter is $w=r$. Keep the first $r$ labels. With $s_r=\lfloor\log_2\log r\rfloor$, allow up to $m_r=\lfloor\lambda s_r\rfloor$ deletions among the next $s_r+2m_r$ labels. For any fixed $\lambda>1$, arbitrarily late entire bands $R<r\le2R$ without a single hit at shift 3 are equivalent to irrationality. Proving those empty bands for the actual primes is unresolved.

[PulseGaps](lean/PulseGaps.lean) proves the unconditional scalar gap criterion, including shorter regular widths. [AverageCriterion](lean/AverageCriterion.lean) proves the exact equivalence for a larger menu whose size depends on the observable average prime spacing. Its deletion budget can diverge arbitrarily slowly. [FixedThree](lean/FixedThree.lean) isolates the analytic supply hypothesis for the fixed-three converse. No formalization of the asymptotic sieve or harmonic estimates is claimed.

## A verified finite range

Two independent scans on the primes in $(10^{18},10^{18}+46\cdot10^9)$ compare a common reference tail with its billion predecessors. The closest predecessor is 242,619,236 ranks away. Even after rounding allowances all the distances modulo one exceed $2^{-32}$.

Hence a rational $S$ would need a binary preperiod longer than $22\cdot10^{15}$ or a period longer than $10^9$. For any $n\le11\cdot10^{15}$ and any two deletion masks among the first $n$ primes whose deletion counts differ by between one and a billion inclusive, $2^n(S(E)-S(F))$ cannot be an integer.

**One entire empty band.** Every integer $5\cdot10^{15}<r\le10^{16}$ fails the finite test (2) for every nonempty mask with at most a billion deletions among the first $2r$ primes, for every integer shift. Section 58 gives the two-mask extension. Proving the requisite absence on arbitrarily late bands is still open.

[PrimeAccumulator](lean/PrimeAccumulator.lean) bounds the error of the integer updates. [BillionWindow](lean/BillionWindow.lean) takes the code comparisons and anchor bounds as inputs and proves the implication with preperiod threshold $16\cdot10^{15}$. The stronger rank estimate via a factorial ratio is checked in [periods.py](tests/periods.py). [RemoteOrder](lean/RemoteOrder.lean) and [RemoteMasks](lean/RemoteMasks.lean) give the consequences of the rank and separation hypotheses. The sieves and the numerical comparisons are external to Lean.

## Reproduction

Run these from this directory. The ordinary checks use Python 3.10 or later with assertions enabled and no third-party packages.

~~~sh
./tests/check-all.sh
./tests/check-billion.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

The first command verifies 1,177 table records and the arithmetic of the remote summaries. The second command repeats both large sieves, comparing all 101 summary rows byte for byte. It requires a 64-bit C++17 compiler supporting unsigned 128-bit integers and a count-trailing-zeros intrinsic, such as GCC or Clang. Run with assertions enabled. The two programs run sequentially and each needs under 1 GiB of working memory. The first one enumerates primes downwards, the second upwards with a separate sieve and a different accumulator implementation. The reported controls with periodic gaps or adjusted terminals are identified explicitly in the paper.

The pinned Formal Conjectures revision is `9097e2f90e66d2f6244209cb1c07f7120d17ec53` with Lean 4.33.1. Keep the preceding studies alongside this directory and build the pinned checkout with its dependencies. The standalone driver checks 30 new modules and 98 selected declarations. The joint driver also rebuilds the pinned target and imports all research modules together.

Use `./paper/build.sh` with PDFLaTeX and ReportLab to regenerate the paper as `paper/main.pdf`. The ordinary tables can be regenerated by passing `--write` to the corresponding Python files.
