# A recurring block of prime gaps with an unbounded next gap

Let $p_0=2,p_1=3,\ldots$ list the primes in increasing order and put $g_n=p_{n+1}-p_n$. A finite list of consecutive gaps can recur even when the gap immediately after it grows without bound. This matters for Erdős 251 because the first term of its remaining weighted tail already sees that next gap.

**Claim.** Fix integers $m,q\ge1$ and a reduced residue $a\bmod q$. There is a single word $(d_1,\ldots,d_m)$ of positive multiples of $q$ such that for every $N,R\ge0$ some $n\ge N$ satisfies
$$
 p_n\equiv a\pmod q,\qquad
 g_{n+i}=d_{i+1}\quad(0\le i<m),\qquad g_{n+m}>R.
$$
The word depends on $m,q,a$. It is fixed before the bounds $N,R$ are chosen. The conclusion concerns some occurrences of that word. Other occurrences may have a small next gap.

Pintz's construction already places bounded blocks of consecutive primes between two large gaps and gives quantitative estimates for those gaps. The qualitative claim here uses a fixed congruence class and follows by extending the Chinese remainder construction in the proof of the consecutive-primes theorem of Banks, Freiberg and Turnage-Butterbaugh. [Pintz, §4, equations (4.1)–(4.7) and (4.50)](https://arxiv.org/pdf/1406.2658) · [Banks, Freiberg and Turnage-Butterbaugh, Theorem 1 and §2](https://doi.org/10.4064/aa167-3-4)

## Proof

Choose $k$ large enough for Theorem 1 with $m+1$ primes. Put $D=q\,k!$, $H=\{0,D,\ldots,(k-1)D\}$ and $L=(k-1)D$. Every prime at most $k$ divides $D$, so all offsets lie in its zero class. For a larger prime there are fewer offsets than residue classes. Thus $H$ is admissible.

Fix $R$. For every integer $t\in[0,L+R]\setminus H$ choose a distinct prime $r_t>\max(q,L+R)$. By the Chinese remainder theorem choose a positive $b$ with
$$
 b\equiv a\pmod q,\qquad b\equiv-t\pmod{r_t}
      \quad(t\in[0,L+R]\setminus H).
$$
Write $Q=q\prod_t r_t$. For $h\in H$ the offset $b+h$ is coprime to $q$, and $b+h\equiv h-t\not\equiv0\pmod{r_t}$ since $0<|h-t|<r_t$. Therefore every $b+h$ is coprime to $Q$. The translated tuple $b+H$ is still admissible. Theorem 1 applied with coefficient $Q$ gives infinitely many $u$ for which at least $m+1$ numbers $Qu+b+h$, $h\in H$, are prime.

Write $z=Qu+b$ and take $z$ larger than every auxiliary prime. Each $z+t$ with $t\in[0,L+R]\setminus H$ is composite, since it has the proper divisor $r_t$. Take the **last $m+1$ actually prime candidates** in $z+H$. They are consecutive primes and all lie in the class $a\bmod q$. There are no more primes between the last one and $z+L+R$, inclusive. Its next gap is therefore greater than $R$.

Only finitely many ordered words can occur among these candidates. For each integer $R$, some word occurs at arbitrarily large ranks with next gap greater than $R$. One of the words is selected for an unbounded set of $R$. Choosing such an $R$ above any requested threshold proves the claim.

## Consequence for the weighted tail

At rank $n$, define the weighted half-gap height
$$H_n=\sum_{j\ge0}\frac{g_{n+j}}{2^{j+2}}.$$
At the last prime of the block, $H_{n+m}>g_{n+m}/4$. More generally,
$$
 H_{n+i}>\frac{g_{n+m}}{2^{m-i+2}}\qquad(0\le i\le m).
$$
The term on the right is one summand and the later summands are positive. Along the occurrences in the claim, all $m+1$ heights can therefore exceed any prescribed bound simultaneously. To use a recurring word to *upper*-bound the weighted tail, an argument must identify occurrences with additional control of the following gaps. Whether $\sum_{j\ge0}p_j/2^{j+1}$ is irrational remains open. [Erdős problem 251](https://www.erdosproblems.com/251)

## Lean verification

The analytic input is the bounded-diameter occurrence statement supplied by the Chinese remainder construction and the published prime-tuples theorem above. `GapExit.lean` takes this input as a hypothesis and checks the fixed-word extraction and the inequalities for the actual weighted prime tails. `TargetAudit.lean` separately checks that the previously formalized `PrimeArc.OppositeWindows` hypothesis implies the exact pinned Erdős 251 statement. The existence of those opposite windows remains open.

Run `./check-lean.sh /path/to/formal-conjectures` with the checkout at `9097e2f90e66d2f6244209cb1c07f7120d17ec53` and its pinned Lean toolchain on the path. The script uses the adjacent research directories for the earlier lemmas and prints the axioms of the checked theorems.
