# A sharp obstruction to averaging shifted least quadratic nonresidues

Let $p_1=2,p_2=3,\ldots$ and $S=\sum_{n\ge1}p_n2^{-n}$. Erdős identified $S$ with the mean of the least positive quadratic nonresidue as the modulus runs over odd primes. Could integer combinations of equally distributed versions of that observation produce an integer close to a multiple of $S$ with arbitrarily small mean absolute error? For the finite sign changes defined below, the precise answer is given by an absolute lower bound, sharp over all choices of combinations and centers. It leaves the irrationality of $S$ open. [Erdős, equation (3)](https://www.renyi.hu/~p_erdos/1961-23.pdf)

## The lower bound

For an odd prime $P$, write $\mathcal N(P)$ for the set of primes which are quadratic nonresidues modulo $P$. For a fixed finite set of primes $F$, let $L_F(P)=\min(\mathcal N(P)\mathbin{\triangle}F)$, where $\triangle$ denotes symmetric difference. The finitely many moduli belonging to any of the chosen $F$ have no effect on a limit.

Choose finitely many sets $F_i$, integer weights $w_i$ with $M=\sum_i w_i\ne0$, and any real center $a$. Put $Z(P)=\sum_i w_iL_{F_i}(P)$. The weights and center are fixed independently of $P$. The mean of $Z$ over the odd prime moduli equals $MS$ and
$$
\lim_{x\to\infty}\frac{1}{\pi(x)-1}
 \sum_{2<P\le x}|Z(P)-a|\ \ge\ S-2.
$$
The constant is attained by $F_1=\varnothing,\ w_1=1,\ a=2$. For nonzero even $M$ there is the stronger lower bound $2$. In particular, signed weights or a center chosen to minimize the absolute error cannot make the unscaled error tend to zero in the mean as the combination varies. The theorem concerns the error averaged over moduli for each fixed combination. It does not exclude individual moduli, selected subsequences, nonlinear predictors, or simultaneous limits in the moduli and the sign changes.

## Passage from actual primes to independent signs

Let $n_j(P)$ be the $j$-th prime quadratic nonresidue and $K=1+\max_i |F_i|$. At least one of the first $K$ nonresidues lies outside each $F_i$. Thus $L_{F_i}(P)$ is exactly the minimum of $F_i\triangle\{n_1(P),\ldots,n_K(P)\}$ and is at most $n_K(P)$. Both $Z(P)$ and $|Z(P)-a|$ are functions of this same fixed tuple with at most linear growth in its largest entry. The squares of these observations have at most quadratic growth. Sofos's joint-mean theorem identifies their limiting means with the corresponding expectations when each prime independently carries a fair sign and $n_1,\ldots,n_K$ record the first $K$ negative signs. In particular a finite change of target signs preserves the distribution of the first mismatch and its mean $S$. This step addresses the unbounded observations; convergence of the frequencies of finite sign patterns alone would not imply convergence of their means. [Sofos, Theorem 3.1 in the preprint](https://arxiv.org/pdf/2212.14816) · [Published version, Theorem 5](https://seminariomatematico.polito.it/rendiconti/80-1/Sofos.pdf)

## First prefix with unequal weights

View each $F_i$ as a target sign string, negative precisely on $F_i$. At a prefix of length $j-1$, sum the weights of the targets matching that prefix. Denote the totals in its two children by $u,v$. Starting at the root, stop on a branch at the first prefix for which $u\ne v$. Until that point the parent weight halves at every step. Each branch must therefore stop by the split at $j=1+v_2(|M|)$, since an odd integer cannot split into two equal integers. The stopping prefixes partition the probability space.

Fix one stopping prefix. All targets that already disagreed with the observations contribute the same fixed quantities on both children. A matching target pays $p_j$ if it next disagrees, and has conditional expected value
$$T_{j+1}=\sum_{t\ge1}p_{j+t}2^{-t}$$
if it next agrees. The two child means of $Z$ therefore differ in absolute value by $|u-v|(T_{j+1}-p_j)$. Jensen's inequality in the two children and the triangle inequality give, for every $a$,
$$
\mathbb E\bigl(|Z-a|\mid\text{stopping prefix}\bigr)
  \ \ge\ |u-v|\,G_j,\qquad G_j=(T_{j+1}-p_j)/2 .
$$
At $j=1$, $G_1=S-2$. At $j\ge2$, $p_{j+t}-p_j\ge 2t$ and hence $G_j\ge2$. The elementary bound $3<S<4$ orders these constants. For example, summing the first 16 primes gives the lower bound, while the estimate $p_n\le17(n+1)^2$ gives a remaining error at most $17(17^2+4\cdot17+6)/2^{16}$, still below the distance to 4. The growth estimate is available in the accepted first reduction. When $M$ is even and the first split is at the root, $|u-v|\ge2$, so this case also gives a bound of at least 2. Averaging over the stopping prefixes proves the theorem. [Accepted growth estimate](https://github.com/lefttosolve2/open-math-agents/blob/37962a97cef7fa3fdce9d231af3486aebd2bb08e/reductions/Erdos251.erdos_251.R1.lean)

## A second check using variance

For a finite nonempty set of sign coordinates whose largest index is $j$, the coefficient of the unshifted observation against their product is
$$c_j=\sum_{t>j}p_t2^{-t}-p_j2^{-j}=2^{1-j}G_j.$$
Indeed the last sign is free if the first mismatch occurs before $j$, negative at $j$, and positive thereafter. These coefficients are positive and strictly decreasing, since $c_j-c_{j+1}=2^{-j}(p_{j+1}-p_j)$.

Let $m_\sigma$ be the total weight in prefix $\sigma$ at depth $j$, and write $D_j=2^j\sum_{\sigma}(m_\sigma-M/2^j)^2$. Character orthogonality on the finite sign cube gives $D_j$ as the sum of the squared nonconstant character sums of the weighted target set through level $j$. Therefore
$$\operatorname{Var} Z=\sum_{j\ge1}(c_j^2-c_{j+1}^2)D_j.$$
The identity follows from Parseval and nonnegative summation. With $j=1+v_2(|M|)$, every $m_\sigma$ is an integer at distance at least $1/2$ from $M/2^j$. Restricting Parseval to characters through that level gives $\operatorname{Var} Z\ge c_j^2D_j\ge G_j^2$.

There is also an exact minimum variance for prescribed $M$. If $r_j$ is the residue of $M$ in $[0,2^j)$, balancing integer prefix masses as evenly as possible gives $D_j\ge r_j(2^j-r_j)$. Equality can hold at every level at once: use targets whose finite negative coordinates are the set bits of the integers $0,\ldots,|M|-1$, read least significant bit first, with each weight equal to the sign of $M$. Consequently replacing $D_j$ in the variance identity by $r_j(2^j-r_j)$ gives the exact minimum over all integer-weight configurations with that total.

## The original ordered average

Let $P_i$ be the successive odd primes, $A_n=\sum_{i\le n}L_\varnothing(P_i)$ and $E_n=A_n-nS$. A bound $A_n/n-S=o(1/n)$, uniform in $n$, is impossible. In fact departures from any fixed bounded interval occur in whole blocks with positive lower density.

Fix $c\in\mathbb R$, a radius $B\ge0$ and a length $l\ge1$. Choose $y\ge S+2B+2(l-1)(S-2)$. For a proportion $2^{-\pi(y)}$ of the odd primes $P_n$, all primes up to $y$ have positive quadratic sign, so $L_\varnothing(P_n)>y$. The jump $E_n-E_{n-1}$ then exceeds $2B+2(l-1)(S-2)$. All downward increments have magnitude at most $S-2$. Thus either the $l$ errors beginning at $n$ all exceed $c+B$, or the $l$ errors ending at $n-1$ are all below $c-B$. Assign one such block to the jump. Its start determines the jump uniquely: the two possible assignments to the same block would require it to lie on opposite sides. The lower density of qualifying starts is therefore at least $2^{-\pi(y)}$, with endpoint losses of at most $O(l)$ in a finite rank interval. The sign density follows from quadratic reciprocity and the prime number theorem in fixed arithmetic progressions.

These results exclude uniform accuracy at the rational lattice scale from this averaging method. To use occasional particularly accurate averages instead, one still has to prove their occurrence with a numerator or rank condition that excludes a putative rational value. None of the mean or discrepancy bounds here supplies that step.

The companion program `python3 check.py` verifies the finite-cube variance identity, minimum construction and first-split absolute-deviation bound in exact arithmetic. These checks use a finite cutoff and the first prime beyond it as the terminal payoff. The infinite prime-modulus statements follow from the proofs above.
