# Four prime prefixes and a test at zero

[41-page paper](paper/projective-bands.pdf) · [Zero test](lean/BandCriterion.lean) · [All centers](lean/SweepCriterion.lean) · [Finite counts](lean/MeasuredRate.lean) · [Sample counts](tests/signals.csv)

**Erdős Problem 251 remains open.** Let $p_0=2,p_1=3,\ldots$ be the increasing list of primes, $S=\sum_{i\ge0}p_i2^{-i-1}$ and $X_n=\sum_{i<2n}p_i2^{-i-1}$. The [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/251.lean) asks for the irrationality of $2S$. All tests here use the original sequence without deletions.

## The test

Set $h_n=p_{2n+6}$, $M_n=2^n h_n^4$ and $\eta_n=2^{-n-3}$. Write $\|x\|$ for distance to the nearest integer. The following three statements are equivalent, with closed Lean proofs.

1. The pinned assertion holds.
2. For arbitrarily large $n$, there is an integer $M_n\le m<2M_n$ with $\|m X_n\|\le\eta_n$.
3. For arbitrarily large $n$, in every interval of $2M_n$ consecutive nonnegative integers and for every real center $v$ and prescribed parity there is an $m$ of that parity with $\|m X_n-v\|\le\eta_n$.

If the second test fails from $n$ through $j$, every index $i$ in that interval has a rational witness $a_i/q_i$ with $1\le q_i\le16\cdot2^i$ and $|q_iX_i-a_i|\le1/M_i$. The [four-row determinant](lean/FourRows.lean) forces exact preservation of a cross ratio. The odd numerators of the $X_i$ then limit how long the witnesses can keep changing.

More precisely, if $10^{12}\le n$ and $n+3\le j$, either all the interior fractions agree or $4^{j-n-2}\le385^2h_n h_{j-1}$. See [SharpDuration](lean/SharpDuration.lean). The remaining obstruction is the possibility that a single rational value persists at every sufficiently large index.

## Counting at every measured index

The external [block lists](tests/arcs.csv) and [lattice bounds](tests/bases.csv) support a stronger finite assertion. At **every** $64\le n\le2^{24}$, take any $M_n$ consecutive integers and any center $v$. For either parity separately, let $N$ count the multipliers of that parity with $\|mX_n-v\|\le\eta_n$. Then

$$
2^{26}|8N-h_n^4|<h_n^4.
$$

The two-parameter uniformity in the starting position and center is proved in Lean under the explicit integer hypotheses [RateChecks](lean/MeasuredRate.lean). All 16,777,153 indices are covered. The C++ programs generate and verify the large certificates outside the kernel. A separate comparison using a list with rational sum gives zero hits in all 203 example rows.

A second survey finds the least positive multiplier $m_n$ meeting the zero test with no lower endpoint. With $C=(9/2)^{1/3}$ the strict inequality $m_n>2^{n-C(\log_2 n)^{2/3}}$ holds at 16,776,869 indices and fails at 284. Replacing $C$ by 6 gives a strict inequality at all the measured indices. The [integer comparisons](tests/least.py), the corresponding asymptotic criteria and the recovery of the irrationality exponent are separate paper and computational results. The paper has not been externally peer reviewed.

## Reproduction

Use Python 3.10 or newer with assertions enabled. The short tests use the standard library. The full check requires a C++17 compiler, 64-bit unsigned long, GMP with its C++ interface, and space for two temporary streams of 1,252,237,661 and 323,708,846 bytes. Set GMP_PREFIX if needed. Section 39 of the paper gives the stream digests. The full check also rejects a zero matrix.

Use Lean 4.33.1 with the pinned revision of formal-conjectures and its dependencies built. Keep the earlier research directories as siblings. The individual check rebuilds 248 prerequisites and 45 new modules with 178 selected axiom reports. The joint driver checks the target and 592 research modules. The paper build uses ReportLab and pdfLaTeX.

~~~sh
./tests/check-all.sh
./tests/check-bases.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
./paper/build.sh
~~~
