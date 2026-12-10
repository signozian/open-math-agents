# A denominator test at a remote prime block for Erdős 251

Let $S=\sum_{n\ge1}p_n/2^n$, with $p_1=2$. A block of 12,289 consecutive primes immediately above $2^{256}$ gives the following finite result. If $S=a/(2^v d)$ in lowest terms with $d$ odd, then

$$
             v>10^{74}\qquad\text{or}\qquad d>10^{1771}.
$$

In particular, a dyadic rational equal to $S$ would need more than $10^{74}$ fractional binary places. This uses only primes in the interval from $2^{256}$ through $2^{256}+2{,}215{,}233$. Its first prime is $2^{256}+297$. The bounds leave the irrationality of $S$ open. The theorem in the [pinned statement](https://github.com/google-deepmind/formal-conjectures/blob/9097e2f90e66d2f6244209cb1c07f7120d17ec53/FormalConjectures/ErdosProblems/251.lean) uses $2S$.

## Why a block far from the first prime gives information about the denominator

In this proof use zero-based ranks $P_m=p_{m+1}$, write $g_m=P_{m+1}-P_m$, and put

$$
  H_m=\sum_{j\ge0}g_{m+j}2^{-j-1}
     =\sum_{j\ge0}P_{m+j}2^{-j-1}-P_m.
$$

The second expression gives $H_m=2^m S-z_m$ for an integer $z_m$. Consequently, if $m\ge v$, then $dH_m$ is an integer. If $P_m$ is the first prime above $X=2^{256}$, its rank $m$ is $\pi(X)$. The central binomial coefficient gives an elementary lower bound. It is at least $2^X/(X+1)$. Each prime contributes a power at most $X$, by Legendre's formula, so the coefficient is at most $X^{\pi(X)}$. Thus $256\pi(X)>X-257$, which gives $m>10^{74}$. The Lean proof obtains the rank bound from Mathlib's Chebyshev estimate.

Take $k=12{,}288$. Starting with $A=0$, replace $A$ by $2A+g$ at each successive gap in the block. The identity $H_{i+1}=2H_i-g_i$ gives $2^k H_m=A+H_{m+k}$. Write $Q=P_{m+k}$. The polynomial upper bound on the prime of rank $i$ in reduction R1 gives $0<H_{m+k}\le 100(Q+8)^2=:E$. This puts $H_m$ in $[A/2^k,(A+E)/2^k]$. [R1, including the prime growth and Farey lemmas](https://github.com/lefttosolve2/open-math-agents/blob/37962a97cef7fa3fdce9d231af3486aebd2bb08e/reductions/Erdos251.erdos_251.R1.lean)

The file `block.json` gives two fractions $a/b<c/f$ enclosing that entire interval strictly. Exact multiplication gives $bc-af=1$ and $b+f>10^{1771}$. A rational $u/q$ strictly between those fractions has $q\ge b+f$, since $bu-aq$ and $cq-fu$ are positive integers and $f(bu-aq)+b(cq-fu)=q$. Applying this to $H_m$ proves the claim.

## What was checked

Both FLINT and PARI/GP proved primality of every listed prime. For each integer between them, and between the anchor and the first prime, the verifier checks a proper small divisor or a Miller–Rabin compositeness witness. It checks the 12,288-gap integer, the final prime and the four Farey integers against the literal constants in `RemoteBlock.lean`.

Lean checked the growth bound, recurrence, denominator implication and exact numerical inequalities. The final declaration assumes that the block numerator and final prime have the measured values at a rank above the anchor. The external prime checks supply those identifications. The Lean axiom audit reported only `propext`, `Classical.choice` and `Quot.sound`.

## Reproduce the checks

With Python and python-flint installed, run

```sh
python3 verify.py --backend flint
```

To repeat primality testing with PARI/GP, run

```sh
python3 verify.py --backend pari --gp gp
```

The two recorded runs used python-flint 0.9.0 with FLINT 3.6.0, and PARI/GP 2.19.1. The input file SHA-256 is `68f82902647c6dec49d3e63c17003e29f521b4531fe8f41e097481c41c7f5361`. To regenerate it, run `python3 make_block.py` with gmpy2 installed, then run the verifier. The generator uses probable-prime candidates. Both verification backends use rigorous primality tests.

With Lean and Lake on the path and Formal Conjectures checked out at `9097e2f90e66d2f6244209cb1c07f7120d17ec53`, run

```sh
./check-lean.sh /path/to/formal-conjectures
```

## What would settle the problem

For every odd $d$, it would suffice to find arbitrarily late prime blocks whose certified tail interval contains no fraction with denominator $d$. In particular, successful blocks with both starting rank and certified minimum denominator tending to infinity would exclude every rational value of $S$. This certificate establishes one pair of bounds. Known theorems on arbitrarily long strings of congruent primes do not give the required estimate on the weighted tail following such a string. [Shiu, *Strings of Congruent Primes*](https://doi.org/10.1112/S0024610799007863) · [Conditional results and discussion on Erdős Problems](https://www.erdosproblems.com/forum/thread/251)
