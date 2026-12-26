# Which values can ordered prime subsequences attain?

[Paper](paper/prime-erasures.pdf) · [LaTeX](paper/main.tex) · [Determinant and lattice count](lean/PivotCount.lean) · [Criterion for the original endpoint](lean/SparseRational.lean)

**Erdős Problem 251 remains open.** This research concerns actual prime subsequences in increasing order with consecutive new ranks. Write $p_0=2$, $S_\beta=\sum_{i\ge0} p_i/\beta^{i+1}$ and $X_\beta(q)=\sum_{i\ge0}q_i/\beta^{i+1}$. Relative density $\rho$ means retaining a fraction tending to $\rho$ of the first $N$ primes.

## The sharp threshold

For any fixed real $\beta>1$, let $\rho_*$ be the unique root in $(0,1)$ of

$$
h(\rho_*)=\rho_*\log\beta,\qquad h(t)=-t\log t-(1-t)\log(1-t).
$$

For base two, **$0.772907804780651 < \rho_* < 0.772907804780652$**.

* At each density $0\le\rho\le\rho_*$, the set of convergent values is exactly $(S_\beta,\infty)$. Each target has continuum many representations.
* At $\rho>\rho_*$, the attainable values have Lebesgue measure zero. This does not exclude particular rational values.
* For $0<\rho\le1$, the Hausdorff dimension is $\min(1,h(\rho)/(\rho\log\beta))$. The same expression gives the almost sure local dimension of the value distribution under independent retention. In the range of dimension one these random values are almost surely absolutely normal.

Sections 3–6 prove a bound on how many different initial choices can lie in a short interval. Sections 7–11 combine Fourier estimates on a further group of labels with a reserved position. Sections 12–15 pass intervals backwards through infinitely many blocks and connect a target with three primes. Sections 16–20 prove the dimension formula.

## Supplement on the binary threshold

[Stronger statements for independent selection](paper/bernoulli-endpoint.pdf) · [Supplement source](paper/bernoulli-endpoint.tex)

For binary retention above $(\sqrt{5}-1)/2$, the distribution is purely singular. In particular there is a range of singular laws of dimension one. At the 77.29% boundary the entropy loss in the first $N$ fractional digits is at least a constant times $N/\log\log N$. The supplement also proves a near-grid concentration bound on the actual primes. The bound is sharp for a moving target under rare omissions. A sufficient improvement at the single fixed target zero is still open. The supplement gives paper proofs.

## The original series

Only the full list attains $S_\beta$. At base two, suppose the original and edited sums are rational and infinitely many primes are omitted. With positive relative density of the retained list, the omission count $m(N)$ must satisfy

$$
\liminf_{N\to\infty} \frac{m(N)\log_2\log N}{N}\ge1.
$$

Thus a rational edited list below that bound would imply irrationality of $S_2$. The threshold theorem gives rational sums at a fixed positive fraction of omissions. Finding a suitable sparse witness is open.

## Verification

The 29-page paper contains the mathematical proofs. These results have not received external peer review. The 24 Lean files verify the common-reference minor argument, a volume bound for integer pivots, finite mask counting, the simultaneous-rationality obstruction and a conditional implication to the exact pinned problem. The full sieve, Fourier analysis, infinite interval construction and dimension law are outside the formalization. Section 24 maps the files to the results.

The finite tests use exact arithmetic. They check [six threshold intervals](tests/separation.csv), [279,549 nonempty masks](tests/fibers.csv) and [204 determinant steps](tests/minors.csv). The mask experiment uses a common integer terminal at the end of each finite list. It does not infer an infinite tail from numerical data.

Use Python 3.10 or later with assertions enabled. For Lean 4.33.1 keep [window-sieve](../window-sieve/) and [prime-thinning](../prime-thinning/) as siblings and use a built [pinned Formal Conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53). The joint driver needs the entire research tree.

~~~sh
./tests/check-all.sh
./lean/check-lean.sh /path/to/formal-conjectures
python3 ../check-research.py /path/to/formal-conjectures
~~~

Regenerate tables or rebuild the paper using PDFLaTeX and a Python interpreter with ReportLab.

~~~sh
python3 -B tests/verify.py --write
python3 -B tests/pivots.py --write
./paper/build.sh
(cd paper && pdflatex -halt-on-error bernoulli-endpoint.tex && pdflatex -halt-on-error bernoulli-endpoint.tex)
~~~
