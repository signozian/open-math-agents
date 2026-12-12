# A two-bit test for the prime binary series

**Erdős Problem 251 remains open.** This note gives a sufficient condition involving two proportions. [Read the paper](paper/two-samples.pdf) · [LaTeX source](paper/main.tex) · [Direct Lean statement](lean/TopBits.lean)

## Main result

Write $p_0=2$, $S=\sum_{i\ge0}p_i/2^{i+1}$ and $N=2^j$. The first sample contains all integers in $I=(p_N,p_{2N}]$. For the second, remove multiples of successive small primes until at most $1.09N$ integers remain. All $N$ primes in $I$ survive.

If $S$ is rational, then on **every sufficiently late band** the fraction of yes answers to the test below must be **more than six percentage points higher** among the survivors than on all integers. An unbounded sequence of bands with a difference of six points or less would prove irrationality. This is the missing assertion.

### How to compute the bit

Set $u=\lfloor\log_2 j\rfloor$, $k=u+\lfloor\log_2(u+1)\rfloor+4$, $Q=2^k$ and $\Delta=p_{2N}-p_N$. Take the largest factorial $d$ whose square is at most $u+1$ and let

$$
b=d\left\lfloor\frac{50QN}{219\Delta d}\right\rfloor .
$$

At an integer $n$ take the last $k$ primes **strictly below** it, starting with $p_e$ where $e=\pi(n-1)-1$. Compute

$$
Z=\left(-b\left(n+\sum_{i=0}^{k-1}2^i p_{e-i}\right)\right)\bmod Q .
$$

Answer yes if $Z<Q/4$. Equivalently, the two highest bits of the $k$-bit word are zero. The test only reads $k=(1+o(1))\log_2\log N$ previous prime positions. Its calibration uses the length of the band. Section 7 gives parameters fixed before the first observation.

| Observation | Maximum number of survivors | Required increase under rationality |
| --- | ---: | ---: |
| Two leading bits are zero | $1.09N$ | 6 percentage points |
| Three leading bits are zero, with one more previous prime and modulus $2Q$ | $1.41N$ | 2.5 percentage points |
| A deadline test at one width | $1.50N$ | 2 percentage points |
| Mean of the deadline tests at two other widths | $1.50N$ | 8 percentage points |

All four inequalities are strict on sufficiently late bands. Each sample can be constructed from the least prime factors. A different sample containing all the primes and meeting the same size bound works as well.

## Proof and scope

[Periodic](lean/Periodic.lean) and [ArcBound](lean/ArcBound.lean) use a bounded periodic function to control the number of returns to the selected arc. The comparison still holds when one gap crosses many periods. [ArcEstimate](lean/ArcEstimate.lean) gives the finite advantage. [Leading](lean/Leading.lean), [Tuning](lean/Tuning.lean) and [EarlierPositions](lean/EarlierPositions.lean) specialize it and recover the displayed integer formula. [TopBits](lean/TopBits.lean) ends with `Boolean251.direct_pinned`, which proves the implication to the exact declaration of the original problem.

The main adaptive theorem uses elementary estimates and is verified in Lean. In particular no asymptotic distribution hypothesis for prime tuples or true tails is needed. The use of the prime number theorem for the preset cutoffs in Sections 7–8 and the consequence about finitely many harmonics in Sections 9–10 are paper arguments. The analytic portions have not received independent peer review.

## Numerical examples

At $j=28$ the two-bit adaptive rule gives 1,535,397,482 yes answers among 6,141,189,330 integers and 73,155,260 among 292,590,488 survivors. The difference is approximately **0.000980 percentage points**. The tested bands are too early for the theorem. In particular $d=2$ throughout and the physical arc length is below the lower bound used in the proof. A small difference on these finite examples does not prove the cofinal condition.

The [leading-bit counts](tests/prefix.csv) and [deadline counts](tests/samples.csv) cover 21 bands, $8\le j\le28$. The numerical examples extend the actual stopping rule to $j<32$, where the Lean definition uses a dummy cutoff. The [difference table](tests/differences.csv) gives floors in units of $10^{-12}$ of a proportion. Rows with zero width are omitted from this last table. The `true` columns evaluate a separate comparison using future gaps, with certified enclosures.

## Reproduction

Keep the sibling directories [window-sieve](../window-sieve/), [one-gap](../one-gap/) and [divisor-spectrum](../divisor-spectrum/) in place. Use [formal-conjectures revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1, Lake and the pinned dependencies. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The checker rebuilds twenty modules and their prerequisites into a temporary directory. There are 69 axiom reports. The finite checks require Python 3.10 or later with assertions enabled and a C++20 compiler supporting unsigned 128-bit integers. Two streaming computations are compared with independent Python sieves for the first nine bands. The typesetting script creates `paper/main.pdf` using pdfLaTeX.
