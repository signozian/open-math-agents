# Binary words in consecutive prime gaps

**Erdős Problem 251 remains open.** The paper constructs prescribed finite residues of the genuine consecutive prime gaps. In the second construction the selected digits persist while a growing number of additional gaps are included.

[Paper](paper/stable-words.pdf) · [LaTeX source](paper/main.tex) · [Lean comparison](lean/WordPivot.lean) · [Actual digit examples](tests/checkpoints.csv)

## Results

Index the primes from $p_0=2$ and let $g_i=p_{i+1}-p_i$. Starting at rank $n$, form the integer $W$ by starting at zero and updating $W$ to $2W+g_{n+j}$ for $0\le j<k$. Write $R(n,k)=W\bmod 2^k$ in exactly $k$ bits.

1. For any fixed $0<\beta<\log(2)/(4+\log(2))$, put $s=\log_2\log X$ and $b=\lfloor\beta s\rfloor$. For a sufficiently small fixed $\gamma>0$, every word of length $r=\lfloor\gamma s\rfloor$ occurs as the leading bits of $R(n,b)$ with the other bits zero. There are at least $X^{1-o(1)}$ starting ranks with $X<p_n\le 2X$ for each word. The next $r$ gaps are divisible by $2^b$.
2. With different parameters, the leading bits persist for **all** widths $b,b+1,\ldots,b+t$ and stay in the middle half of the requested binary interval. The next $t$ gaps have total length $o(2^{b-r})$. Here $b$ is chosen from four possibilities, and $b,r,t$ all grow proportionally to $s$ up to rounding. The constants for this result are very small. See Theorem 2.
3. At fixed depth $b>5r$ the requested word with trailing zeros can occur at a positive lower proportion of ranks with a small normalized tail and a large earlier gap. See Theorem 3 and the assumptions on the order of the limits.

The first two results use distribution estimates for one prime and an upper sieve for a second prime. The third uses [weighted tails](../weighted-tails/) and fixed-dimensional smooth divisor sums. The analytic proofs are on paper and have not received independent peer review.

## The remaining comparison

For $S=\sum_{i\ge0}p_i/2^{i+1}$, the true fractional part of $2^n S$ can receive a carry from gaps after the finite word. Let $k=b+t$ in the second result. If $dS$ is integral, $2d\le2^r$ and the requested word is zero, some $0\le i<32+4\lfloor\log_2(n+k+8)\rfloor$ must satisfy

$$
2^k 2^{i+1}<2d(i+1)(i+2)g_{n+k+i}.
$$

One configuration without such a gap for every $d\ge1$ would prove irrationality. This is the missing assertion. For these widths even an ordinary gap of order $\log X$ can satisfy the inequality.

## Verified parts

The nine Lean modules prove the finite selection, placement and extension arguments under explicit hypotheses. See [weighted_code](lean/WordMean.lean), [weighted_stability](lean/FiveIntervals.lean), [true_word](lean/WordExit.lean) and [pivot_pinned](lean/WordPivot.lean). The last theorem gives the implication to the exact pinned declaration. The asymptotic existence of the configurations is separate.

The tests include two actual six-prime examples and 99,940 selected groups in finite integer examples. They certify every eight-bit word in the true series at starting ranks 8192 through 10929 using a finite tail bound and an independent 160-gap enclosure. This finite check has no asymptotic implication.

## Reproduction

Use the [pinned formal-conjectures checkout](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1 and its dependencies. Keep [window-sieve](../window-sieve/) and [one-gap](../one-gap/) as siblings. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

The Python checks need Python 3.10 or later with assertions enabled and only its standard library. The paper uses pdfLaTeX.
