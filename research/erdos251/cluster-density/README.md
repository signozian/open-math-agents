# Frequencies of binary words in prime gaps

The paper gives lower bounds for genuine consecutive primes. **Erdős Problem 251 remains open.** A word in a finite sum can change when the remaining prime gaps are included.

[Paper](paper/cluster-density.pdf) · [Source](paper/main.tex) · [Finite word transfer](lean/CodedRows.lean) · [Prime examples](tests/examples.json)

## Results on actual primes

Let $p_0=2$, $g_n=p_{n+1}-p_n$ and $G=\log X$. For a window of $b$ gaps set

$$
W(n,b)=\sum_{j=0}^{b-1}2^{b-1-j}g_{n+j}.
$$

Fix $\epsilon>0$. There is a $\gamma>0$ such that if $b\to\infty$ and $2^b\exp((4+\epsilon)b)\le H\le G$, then every $r$-bit word $h$ with $r=\lfloor\gamma b\rfloor$ occurs at a fraction at least

$$
\exp\left(-(1+\log(G/H))\exp((4+\epsilon)b)\right)
$$

of starting ranks with $X<p_n\le 2X$. Here occurrence means the low $b$ bits of $W(n,b)$ are the word followed by zeros, the next $r$ gaps are divisible by $2^b$, and the $b+r$ gaps together have span at most $H$. The last prime lies in the same interval $(X,2X]$. Each word has its own set of ranks.

If $\exp((4+\epsilon)m)\le H\le G$, the same lower bound with $m$ in place of $b$ applies to the fraction of translations $X<v\le2X$ with at least $m$ primes in $(v,v+H]$. Both estimates allow arbitrarily slow growth of the width parameter.

The [earlier word theorem](../stable-words/) gave a count of size $X^{1-o(1)}$ in a proportional-width regime. The present bound tracks the width and physical span separately. It becomes more informative for slowly growing widths.

## How costly is a successful tilt?

For the complete congruence and mark model of [joint-sieve](../joint-sieve/), use a budget $E$ for relative entropy or the logarithm of the second moment. The effective parameter is

$$
M=\min\left(H,\frac{E}{1+\log(G/H)}\right).
$$

Theorem 4 determines the asymptotic optimum for positive weighted counts and for signed tests with a guaranteed count on every positive outcome. For unmarked nonnegative weights with the transfer conditions in Section 18, the first-moment optimum on real integers at modulus level $\theta<1/2$ has leading term $(\theta/2)\log M$.

The lower construction chooses a random candidate list after small-prime sieving, then uses positive inclusion-exclusion truncations on intermediate bands. Averaging before taking the second moment charges the overlap between two lists. The remaining large primes give the main density gain from the divisor square.

## Verification

The paper contains the asymptotic arguments, which have not received independent peer review. The nine Lean modules verify finite exponential and entropy estimates, positive and signed projections under explicit hypotheses, the two-list cost, and conversion of weighted group counts into frequent unweighted word occurrences. The estimates on the actual primes are on paper.

The tests include four blocks near $10^{23}$, one for each two-bit word at width three. The verifier checks 177 recursive primality certificates, 150 intervening composite witnesses, the residue and span conditions, and several finite combinatorial inequalities. The numeric examples do not establish the asymptotic statements.

Keep [marked-moments](../marked-moments/), [window-sieve](../window-sieve/), [stable-words](../stable-words/) and [joint-sieve](../joint-sieve/) as siblings. Use Lean 4.33.1 and [the pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with dependencies installed. Run from this directory.

~~~sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
~~~

The tests use only the Python standard library with assertions enabled. Rebuilding the paper needs pdfLaTeX, the packages in the preamble, and Python with ReportLab for the diagram. The PYTHON environment variable can select that interpreter.
