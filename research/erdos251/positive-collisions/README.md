# Positive collisions for the binary prime series

[31-page paper](paper/positive-collisions.pdf) · [Source](paper/main.tex) · [Unconditional criterion](lean/ShortReturnTest.lean) · [Closed denominator proof](lean/ClosedBound.lean) · [Finite occurrences](lean/CertifiedHit.lean)

**Erdős Problem 251 remains open.** Let $p_0=2,p_1=3,\ldots$ be all primes in increasing order. Write $S=\sum_{i\ge0}p_i/2^{i+1}$. The pinned statement asks whether $2S$ is irrational.

## A closed theorem in Lean

For every integer $u$, nonnegative integer $e$ and positive integer $d$,

$$
S=\frac{u}{2^e d}
\quad\Longrightarrow\quad
e>16\cdot10^{15}\quad\text{or}\quad d>2^{1120}.
$$

Consequently, if either $S$ or $2S$ is rational then its reduced denominator exceeds $2^{1120}$. See `Collision251.denominator_split`, `conventional_denominator` and `pinned_denominator`. Both normalization statements are closed proofs, including the finite prime data. On paper the first threshold can be raised to $22\cdot10^{15}$ by an additional elementary factorial calculation.

The proof uses the 2,304 consecutive primes starting at 1000000029292284271. At their initial rank $i$ it certifies $0<c-a(2^i S-P_i)<2^{-1120}$ with $P_i$ the integer numerator of the preceding prime prefix. Only the local block enters the computation. The other three blocks of 256 labels are used in the short tests below.

* [PrimeTrees](lean/PrimeTrees.lean) proves the correctness of the Lucas checker. Recursive factor trees certify 13,341 distinct primes above two, including auxiliary primes.
* [PrimeTrail](lean/PrimeTrail.lean) checks all integers between the listed primes with 122,856 proper divisors in total, including the block joins.
* [LongRun](lean/LongRun.lean) concatenates the nine blocks in the long word. [EndpointCeiling](lean/EndpointCeiling.lean) controls the unobserved tail. [UpperMultiple](lean/UpperMultiple.lean) gives the rational exclusion.

## A positive finite condition for irrationality

Write $W(i,k)=\sum_{0\le j<k}2^{k-1-j}p_{i+j}$. Put $w=4(\lfloor\log_2 n\rfloor+1)$ and $Q=2^w$. Test ordered pairs of distinct ranks $i,j$ with $\max(i,j)=n$ and $2\min(i,j)\ge n$. Use least nonnegative residues.

$$
Q\le 2n\big((W(i,w)-W(j,w))\bmod Q\big)\le 9Q.
$$

[Theorem `Collision251.short_test`](lean/ShortReturnTest.lean) proves that the pinned target is equivalent to having passing pairs at arbitrarily large $n$. The proof uses the strict positive lower threshold. Equal phases alone do not count. [Theorem `short_occurrence`](lean/CertifiedHit.lean) proves a genuine hit with $16\cdot 10^{15}\le n\le41125901746842624$. A second example, `outer_occurrence`, gives a related three-prime identity with two unequal word lengths and the same rank bracket.

The [paper](paper/positive-collisions.pdf) supplies the general proof for the second test by the prime number theorem and a ternary circle-method estimate. Those two inputs remain hypotheses in [the Lean version](lean/PrimeIntervalTest.lean). The paper also proves that many partners can share one reference rank and gives a test of exact equality modulo one between two dyadic defects from finite deletions. For that test the counts vanish eventually when $S$ is rational. When $S$ is irrational, the limit superior of the logarithm in bits of one plus the count, divided by $n$, equals three.

## Independent computations

[Ten dyads](tests/distribution.csv) cover $1024\le n<1048576$ in the short test. On the last dyad there are 2,097,507 successful ordered pairs, with at least one at 514,797 of 524,288 ranks. The metric calculation in the paper gives a Poisson law of mean four for almost every real input to the corresponding doubling problem. Membership of this particular prime series in that full-measure set remains unproved.

Use Python 3.10 or newer with assertions enabled. The ordinary checks use the standard library. Run from this directory.

~~~sh
tests/check-all.sh
python3 -B tests/dual.py
~~~

The first command verifies the stored primality data, the long and short certificates, all generated Lean input files and the complete finite count table. The second prints the long multiplier and upper integer. The optional additional rank-offset computation uses a C++17 compiler.

~~~sh
tests/check-ranks.sh
~~~

Exact absolute ranks additionally use the [Fungrim table of prime counts](https://www.fungrim.org/topic/Prime_numbers/) at $10^{18}$. No global table is an input to the Lean proofs.

## Rebuilding the proofs

Use Lean 4.33.1 and a built checkout of [Formal Conjectures at revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). Keep the sibling research directories in their original relative locations.

~~~sh
lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

The first command builds the prerequisites and 54 local modules with 112 selected axiom reports. The second checks all 424 research modules together with the pinned statement. Accepted axiom names are `propext`, `Classical.choice` and `Quot.sound`. All input certificates are included. Neither external primality software nor native proof evaluation is required.

## Optional regeneration

Use a disposable copy to regenerate the numerical data with SymPy. The two auxiliary inputs [additional.json](tests/additional.json) and [divisors.json](tests/divisors.json) are already provided. Their factors and divisors are independently checked.

~~~sh
python3 tests/generate.py short
python3 tests/generate.py middle
python3 tests/extend.py
python3 tests/materialize.py
~~~

The last command compares the generated proofs with the sources. Pass `--write` to replace generated sources in the copy. For the paper, use pdfLaTeX with the packages listed in [main.tex](paper/main.tex), plus Python with ReportLab. Run `paper/build.sh`. See [LICENSE](LICENSE) and [NOTICE](NOTICE).
