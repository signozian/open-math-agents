# Joint sieve data and binary carries

**Erdős Problem 251 remains open.** The paper gives a threshold in a complete residue model and a separate sufficient condition for the actual primes. The model permits different signed weights for different tuples.

[Paper](paper/joint-sieve.pdf) · [Source](paper/main.tex) · [Finite probability law](lean/JointTable.lean) · [Conditional Lean implication](lean/Aggregate251.lean)

## Which data determine a large cluster?

Write $G=\log X$, $s=\log_2 G$, $Y=X^\theta$, and $V(Y)=\prod_{p\le Y}(1-1/p)$. Assume $0<\theta<e^{-\gamma}$ with Euler's constant $\gamma$. Work on an interval of $H=G^{\alpha+o(1)}=o(G\log G)$ shifts with $0<\alpha\le1$. A row is a residue $v$ modulo the least common multiple of the integers through $Y$. Mark only sites $i$ at which $v+i$ has no prime factor through $Y$. Denote the set of such available sites by $A(v)$ and the marked subset by $T$.

For each $j$-site set $J$ with $0\le j\le q$, impose the exact observations

$$
\mathbb E[f(v)\mathbf 1_{J\subseteq T}]=(GV(Y))^{-j}\prod_{p>Y}\frac{1-j/p}{(1-1/p)^j}
  \;\mathbb E_0[f(v)\mathbf 1_{J\subseteq A(v)}].
$$

Here $\mathbb E_0$ denotes uniform averaging over residues and $f$ is any linear combination of congruence indicators of moduli at most $Y$. The unobserved joint distribution of the residue coordinates may vary. A representative in the integer sample near $X$ need not exist.

For $q\ge1$, $q/s\to a$ and $x=\alpha\theta\log(2)/2$, the smallest possible almost-sure upper bound on $|T|$, divided by $s$, tends to

$$
b(a,x)=\begin{cases}
(\sqrt{x}+\sqrt{a/2})^2 & a\le 2x,\\
a+2x & a\ge2x.
\end{cases}
$$

The upper bound uses a single probability law for all the tests. It still holds when the observer sees the entire small-prime specification defined in Section 1. This extends the [operator comparison](../marked-moments/) and the [first-moment estimate](../hankel-sieve/). The matching bound uses a preliminary inclusion-exclusion weight, a divisor square and a truncated product of centered Bernoulli variables.

## The consequences for carries

With $\theta=1/2$ and $H=\lfloor G\rfloor$ the critical coefficient is $1-\log(2)/2=0.6534264097\ldots$.

* Below it a law exists for which every supported finite list of consecutive marks admits bounded integral carry paths for every denominator and starting phase. One can even fix a positive fraction of the preceding bits.
* Above it a signed test has positive expectation and its positive outcomes rule out every such path with small denominator and logarithmic endpoint height.

Both assertions use fixed slack. The constants and the general height version appear in Theorem 2. A local path may depend on the observed list. No one path through infinitely many intervals is constructed.

## A remaining arithmetic estimate

For the actual primes, Theorem 3 needs one signed binomial moment at each order on arbitrarily large common scales. The observation sums over translations and over all tuples of that size before the error is measured. The loss is quadratic in observed counts and uses two additional prime indicators. At level one half, order $0.66s$ with rounding slack and error $G^{-1+o(1)}$ in the normalization of equation (17) would suffice. This estimate is unproved.

The sixteen Lean files check the finite representation and interpolation arguments, the endpoint criterion and obstruction, Bernoulli orthogonality, the square estimate, and the implication of finite comparisons at unbounded precision to the pinned target. The asymptotic estimates are paper proofs and have not received independent peer review. See [LocalBarrier](lean/LocalBarrier.lean), [LocalPacket](lean/LocalPacket.lean) and [Aggregate251](lean/Aggregate251.lean).

## Reproduction

Keep [marked-moments](../marked-moments/) and [window-sieve](../window-sieve/) as siblings. Use Lean 4.33.1 and the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with the dependencies installed. Run the following from this directory.

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The finite tests need Python 3.10 or newer with assertions enabled. They use only its standard library. The paper needs pdfLaTeX with the packages in its preamble and Python with ReportLab for the figure. Set the PYTHON environment variable to choose an interpreter. The figure and two-pass PDF build are local.
