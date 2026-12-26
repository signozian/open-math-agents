# Zero tests with a missing label

[Paper](paper/punctured-zero.pdf) · [Source](paper/main.tex) · [Finite equivalence](lean/ReturnLaw.lean) · [Threshold in a prime gap](lean/GapThreshold.lean)

**Erdős Problem 251 remains open.** We study the complete ordered primes and two finite tests at zero. With $p_0=2$ write $S=\sum p_i/2^{i+1}$ and $T_i=\sum_{r\ge0}p_{i+r}/2^{r+1}$.

## A finite test for exact equality

Keep the first $i$ primes. Replace the next $h+1$ primes by one integer $z$, keep another $2i$ primes and stop. Let $B$ be the integer numerator built by updating $w$ to $2w+x$ at each retained label $x$. For $q\ge1$ test

$$
\min_{v\in\mathbb Z}|qB-2^{3i+1}v|\le 100q(6i+2)^2.
$$

For each fixed $q$ this is eventually equivalent to **both** $qS\in\mathbb Z$ and $z=2T_i-T_{i+1+h}$, uniformly for $0\le h\le i$ and $|z|\le 300(6i+2)^2$. If $S$ is rational and $D$ is the odd part of its reduced denominator, the replacement is integral precisely when $D\mid 2^h-1$ at every sufficiently late position.

The [Lean equivalence](lean/ReturnLaw.lean) uses any prescribed relative interval $((1-\eta)p_i,p_i)$ with $0<\eta\le1$. The stricter open gap $(p_{i-1},p_i)$ yields a composite replacement that preserves order. The [individual gap test](lean/GapThreshold.lean) is formalized. The density statement uses the [earlier paper on weighted gaps](../weighted-tails/paper/additions.tex).

## A test using only the surrounding marks

Present the signed distances from an integer to its nearest neighbors, omitting all information at the center itself. A test allows some neighbor omissions and asks whether the center can be inserted with a sufficiently small integer-grid error. The paper proves the following bounds.

* Without omissions, the slots of the accepted external integers have [deterministic separation](lean/OutsideCount.lean).
* With $m\ge1$ fixed omissions and $10(m+1)s$ neighbors on each side, a list of integers free of prime factors up to $X^{0.4}$ gives at most $O_{m,q}((X/\log X)(\log s)^{2m-2})$ external hits. Here $s=\lfloor\log_2\log X\rfloor$.
* For the true list, rationality would give a sharp change at $1+\operatorname{ord}_D(2)$ allowable omissions at every multiplier divisible by $D$, using order one for $D=1$.
* A shorter test uses $s+o(s)$ positions. With a single supplemented sieve it would distinguish true primes from balanced semiprimes under rationality. Section 21 states the remaining overlap question.

## Verification

The 24 Lean modules include the arithmetic identities, finite equivalences, deterministic spacing, common trajectory comparison, column bounds and finite selection argument. The square sieve, asymptotic estimates and analytic prime inputs are paper arguments. Section 34 describes the scope. The paper has not received independent external peer review.

The tests include [prime scans](tests/windows.csv), [640 rational examples](tests/witnesses.csv), [comparison with literal enumeration](tests/counts.csv) and [finite coordinate selection](tests/thinning.csv). The scan on the dyad starting at 65,536 considers only complete prime gaps. A finite count at fixed multipliers makes no claim about all denominators.

Use Python 3.10 or later with assertions enabled. The Lean 4.33.1 checks require the sibling folders [window-sieve](../window-sieve/), [prime-erasures](../prime-erasures/), [fixed-zero](../fixed-zero/) and [critical-grid](../critical-grid/). Use the [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with FormalConjecturesUtil built. Run the following from this directory.

```sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
./paper/build.sh
```

The last command needs ReportLab, pdfLaTeX and the packages in the preamble of the TeX source.
