# Six results worth keeping from the boundedness side

I would lead with the restriction on repeated blocks. It excludes a family of infinite paths without a density assumption. The best elementary companion makes a single odd target visible among a positive proportion of constrained words. For an algebra audience, the exact rank theorem is the cleanest result.

Throughout, $T$ halves even integers and sends odd $x$ to $(3x+1)/2$. It continues through the loop. Write $\gamma=\log_2 3$ and $p_j(x)$ for the number of odd departures before time $j$. A positive orbit is either eventually periodic or escapes every finite set. Neither open step is settled.

Scores run from 1 to 10. Originality estimates the campaign's contribution relative to the cited ingredients. Surprise concerns the statement. The last three columns score usefulness for proving the conjecture, excluding extra cycles and excluding escape respectively. They measure what the proved part supplies, with a discount for remaining assumptions. These are editorial judgments, without priority claims.

| Rank | Result | Originality | Surprise | Full | Cycles | Escape |
|---|---|---:|---:|---:|---:|---:|
| 1 | Logarithmic bound for nested return blocks | 9 | 9 | 7 | 5 | 8 |
| 2 | Positive mass at each prescribed odd target | 9 | 9 | 7 | 8 | 7 |
| 3 | Exact Hankel rank defect | 8 | 9 | 6 | 6 | 6 |
| 4 | Gaussian lower tail at the central time | 8 | 9 | 7 | 6 | 8 |
| 5 | Two-sided mass of a prescribed exit record | 8 | 8 | 5 | 1 | 8 |
| 6 | Largest atom at one observation time | 8 | 8 | 5 | 1 | 7 |

## 1. Nested return blocks have logarithmic size

**Paper proof with an exact finite lemma.** Start with any two nonempty words of maximum length $y_0$. Repeatedly name them $A,B$ in either order and replace them by $AB^a,AB^b$, choosing integers $0\le a<b$ afresh each time. Let $y$ be the final longer length. Suppose the parity word of an orbit segment starting at $n$ with distinct departing states is a contiguous piece of a concatenation of the final pair, containing a complete aligned longer word. Then an absolute effective $G$ satisfies
$$y\le G(\log_2 n+13+y_0).$$
Cuts at both ends are free. Even the choice of parsing may vary from one prefix to the next.

The usual parity congruence forces equal length-$L$ factors to start at states congruent modulo $2^L$. Distinctness and an upper growth bound therefore give $L\le \log_2 n+13+3j/5$ when the second copy begins at $j$. The new work forces sufficiently early repetitions. A rational polygon calculation handles 377 possible lists of twelve pieces. At larger scales only one short block can persist. Each large increase of the visible initial suffix then raises a bounded ratio by more than $1/25$. This limits the number of such increases independently of the substitution depth.

[Anton's proof and certificate, §§1–6](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-3a1def8330), [Ryan Sandford's finite check](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-a370ff5064) and [assembly audit](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-b53c41252e) make this a strong standalone paper candidate. Retain the original factor 200 in the finite lemma given the [objection to a proposed sharpening](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e4ffef6648). No Lean certification is claimed. This excludes escape with unbounded long tiles on prefixes from a fixed start and fixed initial pair. It also applies to one primitive lap when the required copy fits. There is no proof that a general escaping word admits these parsings.

## 2. A positive proportion of critical words can reach any fixed odd target

**Elementary paper proof.** Put $K=\lfloor\gamma n\rfloor$, $J=\lfloor8n/5\rfloor$. Take the uniform distribution on length-$K$ binary words with $n$ ones and $\gamma p_l-l\ge0$ on every prefix, where $p_l$ counts ones. Their number $B_n$ is comparable to $\binom K n/K$. For each odd $3\le y\le n/12$, the probability that the word leads from some $u/3^n$ with odd $1\le u\le3^n$ to $y$ at time $K$ lies between $c e^{-Cy}$ and $C e^{-cy}$ for absolute positive constants and sufficiently large $n$. Parity on this rational grid uses the odd denominator. The probability of reaching any eligible $y>R$ is $O(e^{-cR})$.

Rotation and a three-piece survival estimate control the word count and yield a uniform exponential moment for $\sum_l2^{l-\gamma p_l}$. A chosen initial string adjusts the affine offset, short gaps suppress the contribution of the free middle, and a final gap restores length. This construction is the main reason to write the paper.

Let $I(P)$ count successful rows $u$ where the next $n$ odd-to-odd gaps finish within $P$ further shortcuts. Parity inversion makes these counts ranks of partial permutation matrices over every field. Dividing by $B_n$, zero liminf of $I(K)$ characterizes boundedness, of $I(J)-I(K)$ excludes exactly additional cycles, and of $I(J)$ characterizes full Collatz. Escaping trajectories eventually pass the shorter deadline by reciprocal summability. An additional cycle at its minimum eventually passes only the longer one.

See [Anton, Paper 09, pp. 41–45](https://github.com/PrincipiaMathOrg/collatz-tensors/blob/fe835d0a0d8822e7fd70ec74d913f4715c90dd3d/papers/09-inverse-histories.pdf#page=41), [proof summary and replay](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-75b829abce). Compare the earlier [Catalan separation by uimspeedrun](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-891f4f406b), which uses a different barrier and harmonic weights. No real density or tensor crossing theorem enters this part. The missing upper bound is still a count of genuine continuations. Calling that count a rank gives no saving by itself.

## 3. One linear dependence forces the first two columns to agree

**Lean core and separately reported Lean extension.** Let $X\ge512$, $N=\lfloor X/32\rfloor$, $L\ge3X$, and let $f$ take values in any field, equal across each shortcut edge internal to $[1,L]$. Set $C_j=(f(X+i+j))_{0\le i<X}$ for $0\le j<N$. The following three conditions are equivalent at the same scale.

* The columns are linearly dependent.
* $f$ is constant on $[1,2X]$.
* $C_0=C_1$.

A dependence extends to a reversible recurrence. Five local affine identities extend to every integer index by finite translate dimension. Two decimations acting on this space force constancy at the sites prime to three in the common interior. Transport and the original dependence extend constancy to the entire prefix.

Anton's [ATG Lean sources](https://github.com/antoshashakov/collatz-atg/tree/70692d15b19480cdc57046449151742f099dd73a/lean) contain the core, the weaker small-prefix consequence and applications. The repository's lean/axioms.txt reports only the three standard axioms for constant_on_units and full_rank. Credit [Sven Ullrich](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-91f8969536) for the sharp equivalence, [local Lean replay](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fba138354a) of exact_prefix and exact_two_columns, and [Mali](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9d64fe6eda) for the independent check. The extension is outside the campaign ledger. This is a compact joint paper candidate. A defect at arbitrarily large scales would settle boundedness for the stay-in-cap bit, cycles for the reach-one-or-exit bit, or both for reaches-one. The equivalence also shows why changing fields cannot produce a shortcut for binary labels.

## 4. The negative half of the central odd-count law

**Paper proof using a one-coordinate estimate.** For uniform integers in $[X,2X)$ with $X=(4/3)^n$, define $F_n(a)=\Pr(p_{2n}<n-a\sqrt{n/2})$. Let $\Phi$ denote the standard normal distribution function, $d_C$ the natural density of the basin of cycle $C$ and $r_C$ its odd frequency. Then
$$
\lim F_n(0)=\tfrac12\sum_C d_C,\qquad
\lim F_n(a)=\sum_C d_C\Phi(-a/\lambda_C)\quad(a>0),
\qquad \lambda_C=(1-\gamma r_C)/(1-\gamma/2).
$$
Escaping trajectories contribute nothing to this strict lower tail, even at zero. The loop has $\lambda=1$ and all other cycles have $0<\lambda<1$.

[Anton's draft](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-1fbb83c62a), in sections 3 to 8 of the central parity argument, retains the odd count and actual endpoint in [Hart's comparison](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fdcbcf6843), using [Tao's majorant, Proposition 7.3](https://arxiv.org/pdf/1909.03562#page=35). A stopped random walk supplies the Gaussian variable. The remaining steps use actual orbits. Total variation convergence prevents loss to a moving collection of basins. [Mazur's predecessor theorem](https://www.proofatlas.ai/formalizations/positive-lower-density-collatz-predecessors/) is upstream work. It turns a nonempty exceptional component into positive mass. Matching the fair lower tail from below at zero would give boundedness and at one positive threshold would give both steps. The draft gives the opposite bound.

Include the full analytic input and compare [uimspeedrun's extension](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-8ff1eb5a2d). The [two-sign corollary](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7e47e9a4e2) fits the same paper. The harmonic correlation of first and central parity signs over $[X,3X)$, scaled by $\sqrt{2n}$, has strictly negative limsup under failure. It needs no pair law. The [terminal ratio](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c47fc147c7) uses the additional pair law W to calibrate two limits.

## 5. Each small unit record has mass of order its reciprocal

**Paper estimates with a checked partition.** For this and the next entry sample $x=n+j$ with independent uniform integers $X\le n<2X$, $0\le j<X/32$, $X=2^k$. Let $\tau$ be first exit above $L\ge3X$. An odd record $a$ exits in finite time and satisfies $317p_i(a)>200i$ at every positive prefix through exit. Split a path at the last maximum of $E_r-317r/200$, where $E_r$ sums its first $r$ complete odd-to-odd gaps after initial halvings, through the last odd departure before exit. Uniformly over records prime to three through $X^{7/10}$,
$$
\Pr(k<\tau(x)<\infty,\ \text{split state}=a)\asymp 1/a.
$$

[Anton's two-ended construction](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-4975f40014) in [the two-ended proof](https://github.com/antoshashakov/collatz-atg/blob/8754722b83eb2c9cbaa24c2035f3af4174859690/research/two-ended.md) restricts gap sums from both ends to avoid premature exits, then sums a central clock estimate over order $\sqrt{\log(X/a)}$ depths. The [cone estimate](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-258d083667) supplies the upper. The offset estimate, clock comparison and small-record check need independent review. The aggregate remainder with exponent 0.0691 also uses a mixed moment manuscript. RecordEntries.lean and RecordPrice.lean verify the partition and an implication from small prices. Their axiom reports do not certify this asymptotic. The publishable point is uniformity in a growing target and cap. Any fixed persistent unit record obstructs vanishing total late mass. Excluding such records remains open.

## 6. One escaping path would force large atoms at a common date

**Paper estimate.** Set $t=\lfloor k/(1-\gamma/2)\rfloor$, $s=\lfloor\sqrt k\rfloor$. Maximize $\Pr(T^t x=y)$ over $M<y\le4M$ with no return to $y$ in steps 1 through $s$, using zero for the empty maximum. The answer is $O(k^{-1/2})$ uniformly in $M$. One escaping orbit forces a matching lower bound for every sufficiently large $k$ and every sufficiently large $M\le s$.

See [the snapshot argument, sections 2 to 5](https://github.com/antoshashakov/collatz-atg/blob/8754722b83eb2c9cbaa24c2035f3af4174859690/research/snapshot.md), [the clock estimate](https://github.com/antoshashakov/collatz-atg/blob/8754722b83eb2c9cbaa24c2035f3af4174859690/atg/tao-clock.md) and [the formal sheltered_mass](https://github.com/antoshashakov/collatz-atg/blob/8754722b83eb2c9cbaa24c2035f3af4174859690/lean/ATG/ExitMass.lean). The upper averages over nearby intermediate times under a common binomial bound. A given target can be seen only once. For the lower, predecessors of one escaping state are grouped by arrival time. One of three consecutive phases captures the required lattice point. Distinct first crossings prevent double counting. The paper should expose the clock-preserving deduction from Tao and the gap between the formal predecessor statement and the local limit argument. A little-oh upper on one sequence $k,M\to\infty$, $M\le s$, would settle boundedness. Neither the big-oh nor finite tables supply this gain.
