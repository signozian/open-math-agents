# The distribution of weighted prime gaps

**Erdős Problem 251 remains open.** Write $p_0=2$, $g_i=p_{i+1}-p_i$ and $T_i=\sum_{h\ge0}g_{i+h}/2^{h+1}$. These are the tails of the original gap series, with every prime and the original exponents.

## What the manuscript proves

For each fixed open interval inside the positive real axis, a positive lower proportion of the primes in every sufficiently large dyad have $T_i/\log p_i$ in that interval. One can also require any fixed number of adjacent gaps to be small compared with the average gap and divisible by a prescribed integer.

Two further statements concern the binary carry. In the first one, at any fixed width $b\ge4$, the binary fold of the previous $b$ gaps can have residue $2^{b-1}$ modulo $2^b$ followed by residue zero. This happens at a positive lower proportion of ranks with the normalized tail arbitrarily small. In the second one, a gap larger than $C\log X$ can precede a rank $e$ with
$$
\sup_{h\ge0}\frac{(h+1)(h+2)}{2^{h+1}}g_{e+h}<\epsilon\log X
$$
at a positive lower proportion of primes $X<p_e\le 2X$, for each fixed $C,\epsilon>0$.

The asymptotics are **paper proofs** and have not received independent peer review. In particular there is no claimed Lean verification of the full distribution theorem. All real intervals, tolerances, lengths of prescribed runs and moduli are fixed before the prime scale grows. The open problem needs further information on the arithmetic scale of the tails. For instance, getting the nonzero fold together with $T_e/2^b\to0$ and $e-b\to\infty$ would suffice. The fixed-width theorem does not give that.

## How to read the proof

The [manuscript](paper/main.tex) gives precise statements in Section 1. Sections 2–10 explain the change of scale. The key issue is that an unexpectedly large future gap might influence all the tails inside an observed cluster. Two possible translations of a weighted law control how much mass can escape to infinite heights. One of the translations must increase a bounded function of the empty and infinite components.

Sections 11–14 arrange the prime positions. Sections 15–26 construct the weights using the [fixed-dimensional mixed moments for smooth divisor sums](https://github.com/openai/math/blob/main/preprints/Positive-lower-density-of-large-prime-gaps-September-25-2026/main.pdf). The proof uses estimates with at most one marked prime. Sections 27–31 give the strengthened bound with the supremum, a consequence for prediction, finite checks, and the remaining gap to irrationality.

## Verification

The four Lean modules verify separate deterministic steps.

* [Amplify.lean](lean/Amplify.lean) treats the recurrence, including the case of many high points and the normalized prime chain.
* [TwoScales.lean](lean/TwoScales.lean) proves impossibility of the pair of mass transitions when the initial infinite component has zero mass. The paper derives these transitions.
* [Target.lean](lean/Target.lean) shows how the exit of one prime group reaches a specified target unless the final height is exponentially large.
* [Palette.lean](lean/Palette.lean) checks the five residue classes used to obtain a nonzero bit.

Keep the sibling [window-sieve](../window-sieve/) directory in place. Use [formal-conjectures revision 9097e2f90e66](https://github.com/google-deepmind/formal-conjectures/tree/9097e2f90e66d2f6244209cb1c07f7120d17ec53) with Lean 4.33.1, Lake and its pinned dependencies. From this directory run

```sh
./lean/check-lean.sh /path/to/formal-conjectures
./tests/check-all.sh
./paper/build.sh
```

Use Python 3.10 or later with assertions enabled, a C++20 compiler supporting unsigned 128-bit integers and pdfLaTeX with the packages listed in the preamble. The [table](tests/tails.csv) gives counts in the dyads $X=2^j$. The seven cut points are 0.25, 0.5, 1, 2, 3, 4 and 6 for $T_e/\log X$. The two additional tests are specified in Section 30. The sample uses 203,280,326 primes including the continuation. A separate direct sieve checks ten dyads. All 18 dyads have zero ambiguous bin assignments. The finite computations are independent of the asymptotic proofs.
