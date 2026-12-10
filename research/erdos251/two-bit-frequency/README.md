# A two-bit frequency test for Erdős 251

Let $P_0=2,P_1=3,\ldots$ and $S=\sum_{n\ge0}P_n/2^{n+1}$. In a complete interval $X<P_n\le2X$, we measure how well two consecutive binary digits of a finite sum of preceding prime gaps can be predicted from the rank class. The test uses four counters per class. A uniform outcome on the four codes gives a score of $1/2$.

At one prescribed depth, a rational value of $S$ would force the limiting upper score to be at most $\log(2)/8<0.087$. The measured score was $491014/985818$ on the interval $(2^{24},2^{25}]$. To prove irrationality it would suffice to exceed $1/4$ on infinitely many of the prescribed intervals. A sieve estimate proves that the score exceeds or equals $1/4$ at some smaller depths on every sufficiently late interval. The assertion at the prescribed depth remains open.

## The statistic

Take $X=2^s$ with $s$ a positive integer. Partition the endpoints $P_n\in(X,2X]$ by the residue of their rank modulo
$$T_s=\operatorname{lcm}(1,\ldots,\lfloor\log_2 s\rfloor).$$
Numbering the endpoints starting at zero inside the interval gives the same score, since this just permutes the classes. For $i\ge1$ set $h_i=(P_{i+1}-P_i)/2$. At bit position $j\ge0$ and endpoint $n$, compute the last $j+2$ half-gaps as an integer
$$W=\sum_{i=1}^{j+2}2^{i-1}h_{n-i},\qquad B_j(n)=\lfloor W/2^j\rfloor\bmod4.$$
All uses below have $n-j-2\ge1$. In each class choose the adjacent pair modulo four covering the most endpoints. Count the endpoints left outside, sum over the classes, and divide by the total number of endpoints. Call the resulting fraction $A_{s,j}$. The wraparound pair $\{3,0\}$ is also allowed.

## What rationality forces

Write $H_n=\sum_{i\ge0}h_{n+i}/2^{i+1}$. Then $H_{n+1}=2H_n-h_n$ and
$$W+H_n=2^{j+2}H_{n-j-2}.$$
Summation by parts gives $2H_n=\sum_{i\ge0}P_{n+i}/2^{i+1}-P_n$. If $S$ is rational, then $H_1$ is rational. The fractional parts of $H_n$ thereafter follow the doubling map, so they are eventually periodic with some fixed period $t$. Eventually $t\mid T_s$. At every fixed $s,j$ under consideration, all the starting ranks $n-j-2$ in a given class have the same fractional part $\theta$ of their height once those ranks are beyond the preperiod.

If $H_n\le 2^j$, then
$$B_j(n)\in\{\lfloor4\theta\rfloor-1,\ \lfloor4\theta\rfloor\}\pmod4.$$
This follows by dividing the identity by $2^j$ and taking floors. It includes equality at either end. Thus on every sufficiently late dyad, for $j=O(\log s)$, $A_{s,j}\le \Pr(H_n>2^j)\le 2^{-j}\mathbb EH_n$. Here the endpoints are sampled uniformly, without any assumption on the distribution of primes among the rank classes.

In fact $\mathbb EH_n\sim(\log X)/2$. To check it, the prime number theorem gives $P_{n+i}/P_n\to1$ for each fixed $i$, with a uniform majorant $O((1+i)^2)$ for all large $n$. The displayed expression for $2H_n$ now gives $H_n=o(P_n)$ by dominated convergence. For the first and last ranks $u,v$ in the interval, the recurrence gives
$$\sum_{n=u}^v H_n=(P_{v+1}-P_u)/2+H_{v+1}-H_u.$$
The right side is $(1+o(1))X/2$ and the number of summands is $(1+o(1))X/\log X$. In particular, with $j_s=\lceil\log_2 s\rceil+2$, rationality implies
$$\limsup_{s\to\infty} A_{s,j_s}\le \frac{\log2}{8}.$$

## How far an unconditional sieve bound reaches

Use natural logarithms in all entropies. Write $G=\log X$, $L=\log G$, $b=\lfloor\log_2 G\rfloor$, $q=2^b$ and $m=\lceil L\rceil$. Define $R_{n,b}=\sum_{i=1}^b2^{i-1}h_{n-i}\pmod q$. Let $C=n\bmod T_s$. Then
$$H(R_{n,b}\mid C)\ge b\log2-O(\log L). \tag{1}$$
This extends the usual entropy count for consecutive gap words to the growing rank modulus in the test. Here are the details.

1. A prescribed word of $m$ half-gaps with every half-gap at most $G^2$ requires $m+1$ specified prime translates at offsets in $[0,2mG^2]$. One can add 1 to every offset and subtract 1 from the base point. Kuperberg's unconditional upper sieve bounds the probability of each such word by
   $$G^{-m} C_1^{m+1}(m+1)!\,(C_2\log L)^{m+1}.$$
   Indeed the product $D$ of the nonzero pair differences satisfies $\log(3+|D|)=O(m^2 L)$. For primes not dividing $D$ the singular-series factor is at most one. For primes dividing $D$, the whole product is bounded by $(|D|/\varphi(|D|))^{m+1}\le (C_2\log L)^{m+1}$ by the classical bound for $D/\varphi(D)$. Inadmissible tuples give no occurrences at these large base points. The relative error in Theorem 4.1 is $o(1)$ for $m=\lceil L\rceil$. We have divided the count by the number of prime roots, of order $X/G$. [Vivian Kuperberg, Theorem 4.1](https://arxiv.org/pdf/2210.09775)
2. Each of the $m$ gaps has mean $O(G)$ over the sampled ranks, by telescoping and the prime number theorem. Shifting both endpoint ranks by $O(m)$ keeps their primes in a fixed multiple of the original dyad, also by the prime number theorem. The per-gap cutoff in step 1 therefore discards probability $O(m/G)$. Its complement gives a lower bound $m[L-\log m-\log\log L-O(1)]$ on the raw word entropy, using the upper bound on each point mass. Passing to gaps modulo $q$ costs only $O(m)$ entropy: each quotient $\lfloor h_i/q\rfloor$ has bounded mean, hence bounded entropy by comparison with a geometric law.
3. The recurrence $R_{n+1,b}=2R_{n,b}+h_n\bmod q$ recovers those $m$ residues from $m+1$ states. Conditioning the gap word on $C$ costs at most $\log T_s=O(L)$, by the Chebyshev bound on $\log\operatorname{lcm}(1,\ldots,z)$. Shifting the sampled ranks by at most $m$ permutes the color labels and replaces at most $m$ out of $N\asymp X/G$ observations. The joint and marginal entropies change by $o(1)$, by total variation $O(m/N)$ on at most $2N$ observed pairs. Conditional subadditivity therefore bounds the word entropy given $C$ by $(m+1)(H(R_{n,b}\mid C)+o(1))$. Dividing the preceding lower bound by $m+1$ proves (1).
4. For $0\le j\le b-2$, $B_j$ consists of bits $j,j+1$ of $R_{n,b}$. Choosing a pair of adjacent residues is equivalent to predicting bit $j+1$ from bit $j$: every such pair contains one even and one odd residue, and each of the four predictors occurs. Thus $A_{s,j}$ is precisely the minimum prediction error using the rank class and bit $j$. For $h_2(u)=-u\log u-(1-u)\log(1-u)$, the binary error bound and the entropy chain rule give
   $$\sum_{j=0}^{b-2}[\log 2-h_2(A_{s,j})]\le b\log2-H(R_{n,b}\mid C)=O(\log L).$$
   The error bound follows because the predicted bit together with the error indicator determines the actual bit. Each position with $A_{s,j}<1/4$ costs at least $\log2-h_2(1/4)>0$. All but $O(\log L)$ positions below $b-1$ therefore have $A_{s,j}\ge1/4$. In particular some such $j$ satisfies $j\ge b-O(\log L)$.

The sieve bound applies on every sufficiently late dyad. It leaves an $O(\log\log\log X)$ gap in bit position up to the prescribed depth; the location of exceptions matters. The frequency assertion needed there is an additional estimate about the actual ordered primes.

## A criterion using two individual windows

The Lean hypothesis `PrimeArc.OppositeWindows` asks for the following witnesses for every proposed period $T>0$ and every late cutoff $N$. There are two starts $m,m+Tk$ at or past the cutoff, and two lengths $j_1+2,j_2+2$, such that their codes differ by two modulo four and their terminal heights are at most $2^{j_1},2^{j_2}$, respectively. The phases would agree under rationality and the two codes would then belong to the same adjacent pair. Lean proves that these witnesses imply the exact pinned conclusion in `PrimeArc.pinned_irrational_of_opposite`. Establishing existence of the witnesses for the primes remains open.

For unrestricted lengths the witness condition is also necessary for irrationality. Here is a paper proof of that direction. If $S$ is irrational, each $H_m$ is irrational. At a fixed start $m$, polynomial prime growth makes $2^{-j}H_{m+j+2}$ tend to zero. The terminal height test eventually holds and the code stabilizes at $\lfloor4H_m\rfloor\bmod4$. This is a pair of successive binary digits of the fractional-part doubling orbit. If some period and late cutoff had no opposite stabilized codes, the digit pairs in each rank class would belong to an adjacent pair modulo four. For the four possible adjacent pairs, the constraint either fixes the first digit, or says that the next digit equals the current digit or its complement. If any class fixes a digit, propagating backwards across the intervening equality or complement constraints fixes all classes. Otherwise propagating once around the period copies or complements the starting digit, so propagating twice copies it. Either way the digits would be eventually periodic, which would make $H_m$ rational. Thus some rank class contains two opposite stabilized codes. Sufficiently long windows at those starts give the witnesses. This argument does not prescribe the shorter depth or a positive frequency in the preceding sections.

## Reproduction

Run either command and compare stdout with `counts.csv`. The Python version sieves the dyad and checks each rolling word against a direct sum. The PARI/GP version enumerates primes independently and computes the number outside the best adjacent pair by summing the smaller count in each opposite pair.

```sh
python3 measure.py --direct
gp -q -f measure.gp
```

The Lean declaration `PrimeArc.rational_prime_arc` proves eventual periodically repeated phase classes and the two-code bound for the actual half-gaps, with the terminal height condition. The accompanying check script compiles both files and the previously published prime-tail lemmas against Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53`. Run `./check-lean.sh /path/to/formal-conjectures` with Lean and Lake on the path.

The numerical table covers the thirteen complete dyads from $s=12$ through $s=24$. All denominators in the table count actual prime endpoints. The numerical checks are finite. The entropy and prime-number-theorem arguments above are mathematical proofs on paper; the Lean files cover the exact residue arithmetic stated in their declarations.
