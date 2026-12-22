# Global Collatz results worth preserving

**Astra review, 22 December 2026.** My first choice for a general theorem is affine bidirectionality. My first choice for a short self-contained paper is quantitative merger. My first choice for an independently checkable obstruction is local Hankel rigidity. The most ambitious follow-up is adaptive affine rank. Both official questions remain open.

I use the shortcut $T(2x)=x$, $T(2x+1)=3x+2$ and $f(n)=1$ when the orbit of $n$ reaches 1, zero otherwise. An octave is $I_k=[2^k,2^{k+1})$ on integers. Scores run from 1 to 10. Originality estimates the distinctive contribution relative to the cited inputs. Surprise measures how far the conclusion goes beyond the familiar parity calculus. Each usefulness score estimates what the result can actually do towards that goal. None is a probability of success or a claim of literature priority.

| Rank | Result | Originality | Surprise | Full | Cycles | Divergence |
|---|---|---:|---:|---:|---:|---:|
| 1 | Hart's affine bidirectionality | 9 | 10 | 9 | 7 | 7 |
| 2 | Quantitative merger of affine pairs | 8 | 9 | 8 | 5 | 6 |
| 3 | Robust simultaneous affine rank | 9 | 9 | 8 | 6 | 6 |
| 4 | Local Hankel rigidity and exact prefix | 9 | 9 | 6 | 7 | 7 |
| 5 | Growth of the number of normalized forms | 7 | 8 | 6 | 4 | 4 |
| 6 | The low-clock reduction at rank R6 | 8 | 7 | 7 | 5 | 5 |

I checked source statements, project records and paper arguments. I did no new Lean builds or computational searches. Below, **landed** means the Principia ledger file was present with zero placeholders. The ATG and low-clocks repositories give additional evidence where specified. Project notes may need access. Repository paths use the repository name as their first component.

I used `collatz-approach-rating/docs/Best-target.md` to check what a useful merger would have to accomplish in a descent argument. The late parity test in `collatz-theorem-bridges/cards/one-bit.md` depends on additional synchronization and timing laws. The cycle multiplier in `collatz-tensors/papers/11-basin-tensors.tex` applies more narrowly. Both merit discussion, but neither displaced a self-contained global result here.

## 1. A sharp distinction between forced agreement and frequent two-way disagreement

**Landed.** For integral affine forms $P(n)=an+b$ with $a>0$, normalize by applying $T$ exactly $\nu_2(a)$ times. Parities are forced throughout. Take a Boolean label $g$ invariant under $T$ except at finitely many inputs. Equal normalized forms give equal labels eventually. For distinct normalized forms $P^*,Q^*$ there is $B$ depending only on the pair such that, **for every** such label with both colors of positive upper density, each orientation of disagreement between $g(P(n))$ and $g(Q(n))$ occurs more than $2^k/(k\log 2)^B$ times on infinitely many $I_k$. The two subsequences can differ.

The argument transfers odd-modulus discrepancy control to weighted sums of the two orientations. A recurrence across neighboring size intervals upgrades rarity of one direction to rarity of both. Steering the arguments along binary branches then produces summable adjacent changes. Such a sequence cannot support both colors with positive upper density. A separate predecessor-density input supplies both colors for $f$ if Collatz fails.

[Matthew Hart's argument](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-e3606f461d) and the collaborative [AffineCriterion.lean](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FAffineCriterion.lean&raw=1), fingerprint `4c91bf772d42`, give the provenance. See `hart_affine_bidirectionality` and `collatz_of_affine_rare_orientation`. The Lean density hypotheses are the ones stated here. Credit the existing Mazur predecessor theorem separately from the new comparison.

**Paper use.** Present the finite-defect theorem first. One eventually valid implication for a distinct normalized pair would settle both goals. Even an arbitrary fixed power saving in violations suffices. Producing this upper bound remains the problem. A proof using only the abstract finite-defect hypotheses would encounter labels with genuine exceptions.

## 2. Uniform control of the length of a merger

**Landed.** For all $g\ge0$ integral and $c\in\mathbb Z$, there are $s\ge0$ and $r\bmod 2^s$ such that $T^s(x)=T^s(3^g x+c)$ throughout that class and
$$
 s\le 17g/2+4\log_2(1+|c|/3^g).
$$
This is an identity on the integers. An odd leading coefficient lets one pull the class back to an affine parameter. Any prescribed finite binary prefix of that parameter still admits a successful continuation, since the remaining odd slopes still differ by a power of three, possibly after interchange.

At positive exponent, common halvings and occasionally one common odd step leave an odd offset. Choose opposite parities to reduce the exponent. At equal slopes orient an odd difference modulo four and bound the cost of the next excursion by a drop in the logarithm of the difference plus one. Each parity choice fixes one more parameter bit.

See [the length argument](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-d29690bc81), [AffineMergerLength.lean](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FAffineMergerLength.lean&raw=1) and [DeterministicAffineMerger.bounded_merger](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FDeterministicAffineMerger.lean&raw=1). The [paper refinement](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-c25f85d92d) gives $5g+\frac52\log_2\max(3,1+|c|/3^g)+3$. It uses a tighter amortized estimate.

**Paper use.** The quantitative construction deserves a short proof. Distinguish it from [probabilistic estimates of first merger times](https://rstation.ai/problems/collatz/papers/372). It produces a selectable class. It neither controls every continuation nor proves that a smaller merged helper exists at every required parent.

## 3. Every field and every affine test at once

**Landed.** Fix $d$ and a finite nonempty set of addresses $0\le r_i<2^d$ with pairwise distinct normalized forms. Let $g$ be a Boolean predictor of $f$ making $o(2^k/k^b)$ mistakes on $I_k$ for every fixed natural $b$. If Collatz fails, some $B$ and infinitely many common $k$ work simultaneously for every field and every affine functional $c+\sum a_i z_i$ with nonzero linear part. On more than $2^k/k^B$ rows of $I_k$ the functional is nonzero at $z_i=g(2^d n+r_i)$.

A binary refinement that merges some forms while leaving a singleton reduces the number of active coefficients without allowing complete cancellation. Finitely many zero sets on the Boolean cube capture even the choice of field. Transport a forcing pair for each zero set to one common comparison while keeping the tested rows within their octave. Hart supplies frequent failures, and changes to the predictor cost only the affected rows.

Sven Ullrich's [AffineRankRigidity.lean](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FAffineRankRigidity.lean&raw=1) and [AffineRankAdaptive.lean](https://principia-math.com/api/collatz/file?path=Collatz%2FCommunity%2FLedger%2FAffineRankAdaptive.lean&raw=1), `AR.robust_columns` and `open_steps_of_adaptive_rank`, supersede the earlier pending status. The [weighted series extension](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-5f9cd02576) uses an additional paper input.

**Paper use.** Pair with Hart or write as a sequel. Coefficients and field can change on every octave. One needs a nearly vanishing nontrivial functional on every sufficiently late octave with an error smaller than each inverse power of $k$. No such construction is known here.

## 4. A local invariant forces maximal Hankel rank

**Landed core, paper sharpening.** Let $X\ge512$, $N=\lfloor X/32\rfloor$, and let a field-valued label agree across every shortcut edge inside $[1,3X]$. Form the $X$ by $N$ matrix $H_{ij}=g(X+i+j)$ with indices starting at zero. Two different labels through $X/64$ force column rank $N$. In fact dependence is equivalent to constancy through $2X$, equivalently equality of the first two columns.

A dependence would extend the central interval to a reversible linear recurrence. Five affine identities extend to all integer indices by finite-dimensionality. Commuting dilations of the translate space force constancy away from multiples of three. The sharpening moves labels into that interval, then propagates equality by the last nonzero coefficient and doubling.

Anton Shakov's proof appears in `collatz-atg/rigidity/hankel-windows.md` and `lean/ATG/Octaves.lean`, with `full_rank` in `lean/axioms.txt` and the receipt in `lean/landed.json`. See [Ullrich's exact prefix](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-91f8969536) and [Mali's check](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-9d64fe6eda).

**Paper use.** The finite-label theorem stands independently of external tensor inequalities. At caps $L\ge3X$, dependence for the stay-inside label on unbounded scales gives boundedness. For the reaches-1-or-exits label it excludes extra cycles. The equivalence explains why a favorable field cannot make the exact defect easier.

## 5. An inverse dictionary determines column growth

**Paper.** For binary depth $k$ let $N_k$ count distinct normalized forms and $R(k,t)$ count those with $t$ odd steps. Then $\Lambda=\lim N_k^{1/k}=\sup_k(\max_t R(k,t))^{1/k}$. For a base $2^v w$ with $w$ odd, the corresponding rate on any fixed positive integral progression is $w\Lambda^v$.

Concatenation at fixed weights lets the terminal residue identify the chosen suffix and then the prefix. Maximizing over weights is supermultiplicative, while summing loses at most $k+1$. More sharply $\Lambda=\sup_{t\ge1}\lambda_t$, where $\sum_y\lambda_t^{-\ell(y)}=1$ over units modulo $3^t$ and $\ell(y)$ is the shortest admissible inverse word with $t$ odd steps. Decoding successive words gives finite lower certificates. See [the inverse dictionary argument](https://github.com/PrincipiaMathOrg/collatz-theorem-bridges/blob/a5c26350ef82cc318861f40bdbc54402c4ffa091/docs/arguments/column-growth.md).

**Paper use.** Include this in the affine work. [Shakov's entropy transfer](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-348666a593) gives $\Lambda=3^{p_*}$ with binary entropy in nats $h(p_*)=p_*\log 3$ **assuming [Leen's Theorem C](https://doi.org/10.5281/zenodo.23268832)**. The independent dictionary proof does not use that manuscript. The required upper bound on an accurate predictor's width remains open.

## 6. A genuine uniform cutoff on one induction rank

**Verified conditional theorem.** In `collatz-low-clocks/Collatz/LowClocks.lean`, take $R$ to be `TriplingDepthSevenPriceBank.rank extendedTriplingWeight`. For each positive $b=2^du\equiv1\bmod9$, $u$ odd, omit $b\equiv1\bmod4$ and $b\equiv192\bmod512$. Set $D=d+2$ if $3^du\equiv1\bmod4$, otherwise $d+3$. Write $3^Du=1+2^gv$ with $v$ odd. It suffices to prove $f(u)=f(v)$ for $d\le6$, $2\le g\le7$, skipping $g=7$ when $D=3$ or $(d,D)=(2,4)$. One may assume $f(c)=f(9c-1)$ for every positive $c\equiv1\bmod9$ with $R(c)<R(b)$.

Alexander Kolpakov's `TriplingDepthSevenAgreement.funded` uses an initial interval and a residue-specific rank adjustment to fund both labels for every positive multiple of 128 under this induction. The collective reduction preserves the higher-clock comparisons. See `AUTHORS.md`, `Axioms.lean` and `collatz_conjecture_of_remainingLowClocks`.

**Paper use.** Best as a formalization article explaining preservation of earlier comparisons. Seventy profile families in this snapshot still have unrestricted cofactors. The cutoff reduces the induction domain while leaving most parents in play.
