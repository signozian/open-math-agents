# Small divisors and the prime binary series

**Erdős Problem 251 remains open.** This study reduces the problem to a one-sided estimate for a single explicit sum. The implication uses elementary estimates and is verified in Lean. The [paper](paper/small-divisors.pdf) also gives an analytic result about the Fourier spectrum of the same score. [LaTeX source](paper/main.tex)

## The single estimate

Write $p_0=2$, $S=\sum_{i\ge0}p_i/2^{i+1}$ and $N=2^j$. The target in formal-conjectures uses $2S$. For $p_N<n\le p_{2N}$ form a score $b_j(n)$ from the primes strictly below $n$. Multiply it by a centered test $V_j(n)$ of the small divisors of $n$ itself. Set

$$
A_j=\frac1N\sum_{p_N<n\le p_{2N}}b_j(n)V_j(n).
$$

If $S$ is rational then $A_j>j^{-c}$ eventually for **every** $c>0$. An upper bound $A_j\le Cj^{-c}$ for **one** pair of positive constants $C,c$ on arbitrarily late bands would prove irrationality. This is the open step. The test only uses rational arithmetic.

### Input at an integer

Let $u=\lfloor\log_2 j\rfloor$, $v=\lfloor\sqrt u\rfloor$, $a=\lfloor j/(8v)\rfloor$, $k=u+\lfloor\log_2(u+1)\rfloor+1920v+9$, $Q=2^k$. Use the largest factorial $d$ whose square is at most $u+1$. The schedule is intended for large $j$. For $e=\pi(n-1)-1$ set

$$
W_e=\sum_{i=1}^{k} 2^{i-1}(p_{e-i+1}-p_{e-i}),\qquad
D_e=\left\lfloor\frac{2(Q-(dW_e\bmod Q))}{d}\right\rfloor .
$$

With $h=n-p_e$ and $z=a/(a+1)$, the score is $z^{D_e-h}$ if $h\le D_e$ and zero otherwise. The last $k=(1+o(1))\log_2\log N$ gaps suffice. The score for a prime is assigned before that prime enters the history.

### Divisor test

Set $D=2^{8a}$, $c_t(n)=\sum_{x\mid\gcd(t,n)}x\mu(t/x)$ and

$$
R(n)=\sum_{t\le D}\frac{\mu(t)c_t(n)}t,\quad
J=\sum_{t\le D}\frac{\mu(t)^2}t,\quad
M=\sum_{t\le D}\frac{\mu(t)^2\varphi(t)}{t^2}.
$$

Then $V_j(n)=(R(n)^2-M)/J^2$. Expanding the square gives a signed sum of $l\mathbf1_{l\mid n}-1$ with $l\le D^2\le N^{2/v}$. These moduli are eventually smaller than every prescribed positive power of $N$. The test has exact mean zero over a complete period. Its value requires no primality indicator at $n$.

## Formal results

* [Online.lean](lean/Online.lean) contains `Spectrum251.online_pinned`. It expresses the statistic as a sum over integer observations and proves the implication to the exact pinned declaration.
* [Subpower.lean](lean/Subpower.lean) proves the size bounds and the necessary lower estimates. [PowerLevel.lean](lean/PowerLevel.lean) allows both widths to vary in a finite test.
* [Ramanujan.lean](lean/Ramanujan.lean), [SquareTest.lean](lean/SquareTest.lean) and [Centering.lean](lean/Centering.lean) verify the diagonal formula, sign bounds and exact centering. [SquareMass.lean](lean/SquareMass.lean) retains the source credits from the LTS wiki.
* [ClockPulse.lean](lean/ClockPulse.lean) and [Progressions.lean](lean/Progressions.lean) prove the gap identity and lower bounds.
* [Density.lean](lean/Density.lean) and [LogLevel.lean](lean/LogLevel.lean) allow a shorter divisor cutoff under the explicit input `Spectrum251.Abundant`. Its paper proof uses [the lower density result](../finite-transfer/README.md). The main theorem `online_pinned` has no such input.

## Fourier consequence

Sections 8–16 of the paper treat a sum of squares of Fourier coefficients of $b_j$. The rational frequencies lie close to scale $1/j$ and have squarefree denominators at most $D^2$ with a prime factor exceeding $\exp(j^{1-\epsilon})$. For every fixed $0<\epsilon<1$ the energy is $O(1/\sqrt{\log j})$. Under rationality it must eventually exceed $j^{-c}$ for every $c>0$. These bounds are compatible. A power saving in $j$ remains open. The Fourier argument is on paper and has not received independent peer review.

## Reproduction

Keep [window-sieve](../window-sieve/) and [one-gap](../one-gap/) as sibling directories. Use [formal-conjectures revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1, Lake and the pinned dependencies. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The checker rebuilds eleven modules and their prerequisites into a temporary directory, prints the axiom lists and checks the principal declarations. The tests use Python 3.10 or later with assertions enabled and only its standard library. The [table](tests/bands.csv) gives short-width examples on ten bands and longer-width checks at $j=16,17$. The three columns ending in `1e12` use floors in units of $10^{-12}$. Section 17 specifies the finite parameters. The numerical examples do not test an unbounded sequence of bands. The typesetting script creates `paper/main.pdf` using pdfLaTeX with the packages listed in the preamble.
