# Which results would most help a proof?

[Read the papers](README.md) · [Full conjecture review](reviews/whole.md) · [Cycle review](reviews/cycles.md) · [Boundedness review](reviews/escape.md) · [Evidence](EVIDENCE.md)

Three Astra reviewers worked independently, each with a different primary question. Their 17 nominations contain 15 distinct entries. The table separates the elementary rotation bound from the cycle review's larger denominator package, giving **16 entries**. The three analytic estimates at the end have provisional scores. They need further proof review before inclusion in the main ranking.

For the **full conjecture**, start with Hart's comparison theorem. For **cycles**, the repeated return theorem rules out an entire class of words, and the denominator theorem explains a change in cancellation at three valleys. For **boundedness**, the logarithmic restriction on nested blocks constrains a single path. For a first short paper, the Hankel theorem has an unusually simple statement and an exact converse.

## Scores on a ten-point scale

**O** measures originality relative to the sources examined. **S** measures how surprising the conclusion or proof is. **F**, **C** and **D** measure usefulness for full Collatz, exclusion of additional cycles and exclusion of divergence, respectively. The high end means a reusable theorem with a direct application to an open step. A utility score of 5 indicates an indirect application, and 1 indicates little current connection. These are editorial judgments. They cannot establish priority or estimate the probability of success.

| Rank | Theorem or result | O | S | F | C | D | Score | Evidence |
|---:|---|---:|---:|---:|---:|---:|---:|---|
| 1 | [Hart's two orientations of affine disagreement](#affine) | 9 | 10 | 9 | 7 | 7 | **9.25** | Lean |
| 2 | [Excluding cycles by repeated return coding](#returns) | 9 | 9 | 5 | 9 | 1 | **9.00** | Paper + exact check |
| 3= | [Nested parity blocks on a nonrepeating path](#nested) | 9 | 9 | 7 | 5 | 8 | **8.50** | Paper + exact check |
| 3= | [Robust simultaneous affine rank](#affine) | 9 | 9 | 8 | 6 | 6 | **8.50** | Lean |
| 3= | [Rational denominators with fixed valleys or long pieces](#denominators) | 9 | 9 | 5 | 8 | 1 | **8.50** | Paper + external theorems |
| 6 | [Quantitative affine mergers](#mergers) | 8 | 9 | 8 | 5 | 6 | **8.25** | Lean core + paper refinement |
| 7 | [Two repeated words in a cycle](#returns) | 8 | 8 | 4 | 8 | 1 | **8.00** | Paper |
| 8 | [Positive bridges and two deadlines](#bridges) | 8.5 | 8.5 | 7 | 7 | 7 | **7.75** | Paper |
| 9 | [Hankel dependence at the same scale](#hankel) | 8.5 | 9 | 6 | 6.5 | 6.5 | **7.63** | Lean core + paper extension |
| 10= | [Reconstruction from spaced residues](#residues) | 8 | 8 | 5 | 7 | 5 | **7.50** | Paper + external theorems |
| 10= | [Effective bound from one rotation](#denominators) | 8 | 8 | 4 | 7 | 1 | **7.50** | Paper |
| 12 | [Low clocks at one induction rank](#rank) | 8 | 7 | 7 | 5 | 5 | **7.25** | Lean implication |
| 13 | [Growth of distinct affine forms](#rank) | 7 | 8 | 6 | 4 | 4 | **6.75** | Paper |

The combined score is $(O+S+2\max(F,C,D))/4$, rounded half up. This gives a cycle-only theorem the same potential score as one useful on all three fronts. When two reviewers nominated the same result, we averaged each dimension before taking the maximum. This affected bridges and Hankel rank. The editorial score for the separately extracted effective bound is ours. Single nominations retain the responsible reviewer's scores. The essays also consider scope, proof maturity and paper potential, so their ordering can differ. No reviewer scored every result.

## What the most useful proofs actually give

<a id="affine"></a>
### One affine implication and many affine columns

Apply the shortcut map to each positive-slope integer affine form as many times as the two-adic valuation of its slope. The parities encountered are forced. Hart's [paper](https://principia-math.com/api/ws/files/675f3d8efa1a9d39537aef4af29cf33b) and the [formal criterion](https://github.com/PrincipiaMathOrg/collatz-lean-ledger-snapshot/blob/d8d5469e940b72efabb9101145b6c523136a0494/Collatz/Community/Ledger/AffineCriterion.lean#L61-L110) make this normalization decisive. For two distinct normalized forms and a binary label invariant except at finitely many inputs, both colors having positive upper density, each orientation of disagreement occurs more than $X/(\log X)^B$ times on infinitely many dyadic intervals $[X,2X)$. The two sequences of intervals can differ.

For the reaches-one label, a sufficiently rare single orientation on one genuinely different pair would settle both problems. A selectable progression of agreement does not show this. [Paper 07](output/pdf/07-affine-rank.pdf) explains the step to many columns. The [adaptive theorem](https://github.com/PrincipiaMathOrg/collatz-lean-ledger-snapshot/blob/d8d5469e940b72efabb9101145b6c523136a0494/Collatz/Community/Ledger/AffineRankAdaptive.lean#L992-L1012) even allows the field and functional to vary. It still needs a sufficiently accurate predictor and a rank defect on all sufficiently large scales.

<a id="returns"></a>
### How a cycle can repeat

[Paper 08](output/pdf/08-return-coding.pdf) rules out a least additional cycle that can be reduced to a letter occurring exactly once by successive two-length return codings. This holds at arbitrary depth and period. A surviving word may stop with at least three return lengths for each choice of letter. The companion [two-word theorem](https://github.com/PrincipiaMathOrg/collatz-tensors/blob/fe835d0a0d8822e7fd70ec74d913f4715c90dd3d/papers/07-return-incidence.tex#L204-L269) bounds $|A|+|B|$ by $167\log_2 m$ for **any** circular parsing of a least extra cycle into two words each used at least twice, where $m$ is its minimum. It leaves short words with many occurrences.

<a id="nested"></a>
### A single escaping path

[Paper 05](output/pdf/05-escape.pdf) controls blocks formed by iterating $(A,B)\mapsto(AB^a,AB^b)$, in either order, $0\le a<b$. If a prefix from $n$ without repeated states contains an aligned complete longer final block and fits the parsing with cuts at both ends, the longer length is $O(\log n+13+y_0)$ for initial maximum $y_0$. The choices can vary with the prefix. To exclude all escape one still needs to force such structure or deal with paths lacking it.

<a id="denominators"></a>
### What remains after cancellation

[Paper 04](output/pdf/04-moving-pieces.pdf) proves a linear lower bound on the logarithm of the reduced denominator with a fixed number of valleys. For primitive words, two valleys allow only sublinear cancellation in bits. Three can lose over a quarter of the length. This is why the cycle reviewer valued the denominator paper even above the more directly applicable coding exclusion. The moving version permits many valleys inside a fixed number of long pieces with small rational fixed points. Its use of moving-polynomial gcd results deserves specialist review.

[Paper 02](output/pdf/02-rotated-cuts.pdf) handles a growing number of pieces with an elementary estimate. One short piece or very large fixed point can destroy the saving. Neither argument supplies a decomposition of every candidate.

<a id="mergers"></a>
### Choosing the missing binary digits

[Paper 06](output/pdf/06-mergers.pdf) gives a uniform logarithmic cost in the scaled offset for merging $x$ and $3^g x+c$ at the same time on an entire residue class. The construction survives any finite prescription of initial bits. A proof still needs control over the remaining continuations of a given positive integer.

<a id="bridges"></a>
### One endpoint can be seen at every large scale

[Paper 03](output/pdf/03-positive-bridges.pdf) puts positive mass at every fixed odd target $y\ge3$ among constrained words starting at suitable rationals. The boundedness and cycle reviewers differed most on its cycle utility, scoring 8 and 6. It detects cycles of every period, yet the required upper bound for a difference of counts remains open. The proof includes an elementary argument for summability of reciprocals along a hypothetical escaping orbit.

<a id="hankel"></a>
### A finite test with a sharp converse

[Paper 01](output/pdf/01-hankel.pdf) shows why the choice of field cannot hide a single discrepancy. A dependence among a linear number of shifts forces equality of the first two columns and constancy through the full interval $[1,2X]$. The exact converse also explains the modest utility score. Proving a defect for the stay-inside label requires the cap to cover every such trajectory.

<a id="residues"></a>
### Reconstruction and dispersion

The [spaced-residue theorem](reviews/cycles.md#4-residues-in-unrelated-bases-can-identify-a-trajectory) uses a fixed number of observations in fixed prime bases. The height, spacing and precision conditions are essential. It excludes excessive concentration of low phases of long primitive laps. It gives no proof that an integer cycle would have that concentration.

<a id="rank"></a>
### Reducing the search space

The [low-clock reduction](https://github.com/PrincipiaMathOrg/collatz-low-clocks/tree/2d8cad26beeb2b62f22a27d91456a613001bb32a) eliminates high clocks and large depths under one induction hypothesis. Seventy profiles with unrestricted cofactors remain in that snapshot. The [inverse dictionary](https://github.com/PrincipiaMathOrg/collatz-theorem-bridges/blob/a5c26350ef82cc318861f40bdbc54402c4ffa091/docs/arguments/column-growth.md) gives the growth rate of distinct normalized columns by a supremum of finite lower certificates. Its explicit entropy evaluation requires an additional input. Counting the columns leaves the upper bound for accurate predictors open.

## Provisional analytic results

These are separate from the main ranking. Their proofs use several analytic estimates whose transfer to the stated observable deserves another check. See the [boundedness review](reviews/escape.md) for the precise statements and dependencies.

| Result | O | S | F | C | D | Score | What to check first |
|---|---:|---:|---:|---:|---:|---:|---|
| Central odd-count law | 8 | 9 | 7 | 6 | 8 | 8.25 | Joint retention of count and endpoint through the stopping comparison |
| Reciprocal mass of exit records | 8 | 8 | 5 | 1 | 8 | 8.00 | Uniformity in a growing target and cap, including early exits |
| Largest atom at one time | 8 | 8 | 5 | 1 | 7 | 7.50 | Clock and lattice effects in the local limit argument |

For example, the fixed-time upper bound is of order $k^{-1/2}$. Boundedness would follow from a little-oh bound along suitable scales. The proved direction and the still needed gain must be kept distinct.
