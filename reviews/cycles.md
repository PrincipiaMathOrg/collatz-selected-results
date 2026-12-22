# Which cycle results stand on their own?

I would develop the denominator estimates into a number theory paper and the two results on return words into a second paper. The first has a clean distinction between two and three valleys. The second rules out an infinite family at **every** period and restricts the words that survive.

Scores run from 1 to 10. Originality is my judgment relative to the sources below, without a claim of priority. Usefulness measures what a proof could reuse today. A theorem about cycles alone earns little for divergence, even if the method might eventually transfer.

| Rank and result | Originality | Surprise | Full Collatz | Cycles | Divergence |
|---|---:|---:|---:|---:|---:|
| 1. Reduced denominators for structured words | 9 | 9 | 5 | 8 | 1 |
| 2. Exclusion by repeated return coding | 9 | 9 | 5 | 9 | 1 |
| 3. Length bound for two repeated blocks | 8 | 8 | 4 | 8 | 1 |
| 4. Reconstruction from widely spaced residues | 8 | 8 | 5 | 7 | 5 |
| 5. Positive mass at prescribed odd endpoints | 8 | 8 | 7 | 6 | 7 |

## What the proof must show

Use the shortcut map with branches $x/2$ and $(3x+1)/2$. For a binary word of length $S$ with $K$ ones at zero-based positions $s_j$, put

$$
D=2^S-3^K,\qquad P=\sum_{j=0}^{K-1}2^{s_j}3^{K-1-j},\qquad
q=\frac{D}{\gcd(D,P)}.
$$

When $D>0$ and $K>0$, the word gives a positive rational periodic point $P/D$. The cycle target requires **$q>1$** on every primitive candidate other than the ordinary loop. Primitive means one least lap. For a hypothetical extra integer cycle, $K<S<2K$.

This framework is classical. See [Halbeisen and Hungerbühler](https://www.math.ch/norbert.hungerbuehler/publications/Optimal_bounds_for_the_length_of_rational_Collatz_cycles.pdf). The campaign's [Lean ledger, rows 31–33 and 91–94](https://github.com/PrincipiaMathOrg/collatz-low-clocks/blob/2d8cad26beeb2b62f22a27d91456a613001bb32a/LEDGER.md) records the denominator formula, rotation invariance, *integralCycleWordExclusion_iff_noNontrivialCycle* and the range, with standard axioms. The Lean version uses positive odd-step gaps. Taking a least period removes repetitions. All five selections below are paper arguments. I reviewed the sources without rerunning Lean or the finite calculations.

## 1. How much of the denominator can cancel?

Assume $D>0$, $K<S<2K$ and $S\to\infty$. For each fixed number $r\ge1$ of cyclic runs of ones, even allowing powers,

$$
\log_2 q\ \ge\ (1/r-o(1))S.
$$

Primitive two-run words satisfy the stronger $\log_2\gcd(D,P)=o(S)$. This breaks at three runs. Set $U=1^{3t}0^{2t}$ and $V=0^{2t}1^{3t}$ for positive integers $t$. The primitive word $UVVU$ has three cyclic one-runs and both $P,D$ are divisible by $2^{5t}+3^{3t}>2^{S/4}$. The unique longest one-run proves primitivity. This answers [the question in §5 of the campaign note](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fa81f5b7d0).

The [moving-block theorem](https://github.com/PrincipiaMathOrg/collatz-theorem-bridges/blob/a5c26350ef82cc318861f40bdbc54402c4ffa091/docs/arguments/moving-blocks.md) gives the same bound with $r$ replaced by fixed $L\ge2$ on a different domain. A primitive word has $L$ pieces each of length at least $\eta S$ for fixed $\eta>0$, separated by arbitrary strings of total length $o(S)$. Each piece has a rational affine fixed point of logarithmic height $o(S)$, allowing either sign or zero. Powers of varying words of length $o(S)$ qualify. This permits linearly many valleys, as in $(110)^{2n}(100)^n$.

Write the normalized denominator and numerator as polynomials in prefix ratios $2^a/3^b$. After resolving exceptional multiplicative relations the denominator has form $ct^d-1$. At its roots one coefficient of the numerator has a nonzero Fourier input with at most $r$ or $L$ entries. Orthogonality forces at least $d/r$ or $d/L$ nonzero outputs. This bounds the degree lost to common polynomial factors. The coprime remainders use [Levin–Wang, Theorem 1.12(a)](https://arxiv.org/pdf/1903.03876v1#page=6) or [Grieve–Wang, Theorem 3.1](https://arxiv.org/pdf/1902.09109v2#page=11). The moving proof absorbs every fixed character of sublinear height before that application. [Lagarias, Lemma 2.2](https://arxiv.org/pdf/math/0512006v4#page=10) gives $\log_2 D=S-O(\log S)$.

Lead with the [fixed-valley proof](https://github.com/PrincipiaMathOrg/collatz-theorem-bridges/blob/a5c26350ef82cc318861f40bdbc54402c4ffa091/docs/arguments/fixed-r-proof.md). [Brox](https://matwbn.icm.edu.pl/ksiazki/aa/aa92/aa9229.pdf#page=1) already gives finiteness for integer cycles at fixed valley count. The contribution is quantitative arithmetic for rational cycles, including the exceptional factors. Have a specialist check the varying coefficients and the two-valley cancellation argument. Neither estimate supplies an effective cutoff or uniformity in the number of pieces.

The [elementary rotated cut](https://github.com/PrincipiaMathOrg/collatz-theorem-bridges/blob/a5c26350ef82cc318861f40bdbc54402c4ffa091/docs/arguments/rotated-cuts.md) complements these results. For any $N\ge2$ nonempty pieces of minimum length $l$, maximum connector length $b$ and maximum **multiplicative** fixed-point height $H$, a primitive word with $D,K>0$ satisfies

$$
q\ge\frac{(1-3^K/2^S)2^l}{3NH^2(3/2)^b}.
$$

Rotate to minimize the prefix slope product. All incoming slope products are then bounded by one. This bounds the accumulated fixed-point errors while divisibility forces a large nonzero deviation. It works with growing $N$ but can lose everything on a short piece.

## 2. A cycle must branch under either choice of return letter

Choose either letter $A$ of a circular binary word. If the numbers of intervening $B$'s between successive $A$'s take exactly two values $a<b$, recode $AB^a,AB^b$ as two letters. Repeat with fresh choices. **No primitive extra positive integer cycle can reach a coding where either letter occurs only once.** One return length would yield a power. Thus every maximal sequence ends with at least three return lengths for each letter.

[Collatz tensors paper 07, §§1–4](https://github.com/PrincipiaMathOrg/collatz-tensors/blob/fe835d0a0d8822e7fd70ec74d913f4715c90dd3d/papers/07-return-incidence.tex#L32-L135) tracks sums of $2^t3^{-J_t}$ at starts of both letters modulo $D$, where $J_t$ counts preceding odd departures. Both sums initially vanish by telescoping. A singleton makes one final sum a unit, forcing $D$ to divide the product of the recoding determinants after clearing powers of two and three. A repeated block bounds the earlier factors. Consecutive copies in the last costly substitution bound its factor by the maximum state. The same repetition limits the rise to that maximum. With $\delta=D/2^S$ the combined constraint is

$$
S/10<K-S/2\le 3\log_2 S-2\log_2\delta .
$$

[Matveev's estimate as stated in Theorem 9.4](https://arxiv.org/pdf/math/0403046#page=16) eliminates $S\ge2^{50}$. The [exact verifier](https://github.com/PrincipiaMathOrg/collatz-tensors/blob/fe835d0a0d8822e7fd70ec74d913f4715c90dd3d/checks/atgd_return_incidence.py) uses rational logarithm bounds, then reports 179 remaining odd counts and a maximum possible minimum of 27,155. Its last loop checks all odd starts through that bound. The [edition check](../EVIDENCE.md) later reproduced these counts. [Paper 08](../output/pdf/08-return-coding.pdf) uses a shorter cutoff from Lagarias.

Substitution depth and the two return lengths are unrestricted. The primitive rational example $11101100$ at $251/13$ blocks both initial choices. Nothing yet excludes all such terminal patterns. The originality claim worth investigating is the determinant estimate across substitutions, beyond classical parity coding.

## 3. Two words cannot cover a cycle with long repeated blocks

In **any** circular parsing of one least extra positive integer lap by two nonempty binary words $A,B$, each used at least twice, their lengths satisfy

$$
|A|+|B|\le167\log_2 m,
$$

where $m$ is the cycle minimum. No return construction or bound on the maximum is assumed. See [paper 07, Two repeated words](https://github.com/PrincipiaMathOrg/collatz-tensors/blob/fe835d0a0d8822e7fd70ec74d913f4715c90dd3d/papers/07-return-incidence.tex#L204-L269).

At the least block boundary the outgoing block raises every boundary value and the incoming one lowers every value. Two different starts sharing $l$ bits differ by a nonzero multiple of $2^l$. Compare the first repeated starts, then control the distance from the actual minimum inside a block to a boundary. The exceptional arrangement $AABB$ needs its own estimate comparing the two additive corrections. The proof uses elementary inequalities and the base through 32. The later numerical corollary uses additional external assumptions.

Pair this with result 2. The final two symbols each occur twice or more, so at least $S/(167\log_2 m)$ occurrences survive. A short alphabet with many occurrences remains possible. The appeal is the arbitrary parsing and dependence on the minimum. The constant has little independent significance.

## 4. Residues in unrelated bases can identify a trajectory

[Spaced residues, §§1–3](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-248a73f7e9) gives a useful general theorem in the campaign note *Widely spaced observations in arbitrary fixed bases*. Take a simple path with floor $2^{N-o(N)}$, $N\to\infty$. Fix $p\ge1$, $C,\eta>0$, $B\ge1$ and a finite prime set. Sample $p$ states of binary log heights $h_i\le BN$ within $CN$ shortcuts, consecutive samples separated by at least $(B+\eta)N$. With positive moduli supported on those primes and $\log_2 M_i=O(N)$, require

$$
\sum_i(\log_2 M_i-h_i+N)\ge (1+\eta)N.
$$

The relative dates and odd counts, integer parts of heights, moduli and residues then identify the tuple among such tuples on that path, for large $N$. Two different occurrences have nonzero coordinate differences at every site. Normalize by inverse slopes. The real values nearly coincide, and spacing separates the 2-adic sizes. This rules out every recurring rational linear relation. The modular savings contradict [Schlickewei's Subspace Theorem, Bilu 2.3](https://arxiv.org/pdf/0907.2098#page=4).

For instance, with $N=\log_2 m$ and fixed $0<\alpha<1/3$, no list of $2^{\alpha N/p}$ residues modulo $5^{\lceil N/(p\log_2 5)\rceil}$ can catch a positive fraction of **all** odd phases at heights $N+o(N)$ on growing primitive laps. Count spaced tuples and apply [Chudnovsky's preprint, Corollary 1.2](https://arxiv.org/pdf/2611.30820#page=2) to get $\log_2 K\ge(1/3-o(1))N$. State this input separately. The proof tolerates arbitrary excursions between samples. Sparse visits near the minimum or dispersed residues evade the test. I would feature reconstruction, whose hypotheses can also hold on an escaping path.

## 5. A positive fraction of prefixes can place any fixed odd endpoint

[Collatz tensors paper 09, pp. 41–45](https://github.com/PrincipiaMathOrg/collatz-tensors/blob/fe835d0a0d8822e7fd70ec74d913f4715c90dd3d/papers/09-inverse-histories.tex#L1259-L1397) takes $k=\lfloor n\log_2 3\rfloor$. Choose uniformly among length-$k$ words with $n$ ones whose every prefix of length $l$ and weight $j$ satisfies $3^j\ge2^l$. For odd integers $3\le y\le n/12$, the probability that this word carries some $u/3^n$ with odd $1\le u\le3^n$ to $y$ lies between $ce^{-Cy}$ and $Ce^{-cy}$ for absolute positive constants and large $n$. The probability of any odd endpoint above $R$ is $O(e^{-cR})$.

The argument combines standard ballot estimates with an exponential moment for visits near the boundary. A prefix of length $O(y)$ adjusts the affine offset. A fixed run of ones suppresses the remaining uncertainty. That uniform placement lemma is my reason for including the paper.

Let $I(P)$ count words placing a positive odd integer whose next $n$ odd gaps total at most $P$. For $J=\lfloor8n/5\rfloor$, vanishing lower limit of the normalized counts $I(k), I(J)-I(k), I(J)$ respectively characterizes boundedness, cycle exclusion and full Collatz. Normalize by the number of eligible prefixes. Each failure would contribute one fixed endpoint of positive mass. The escape argument also uses the reciprocal-sum estimate on simple paths in paper 09. No required upper bound is proved. State the rank interpretation as a corollary since the matrices have at most one entry per row and column.
