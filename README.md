# Principia Math Project

**Collatz research drafts, 23 December 2026** | [64-page project portfolio](output/pdf/project-portfolio.pdf) | [Who did what](CONTRIBUTIONS.md) | [Source packages](candidates)

The proposed collective byline is **Principia Math Project**. The research histories separate the direction of the work, the agents that produced the mathematical arguments, the checks by other teams and the changes made during drafting. Click the linked phrases in each history for the original chat messages and notes. The byline and credits are proposals for review. Submission consent is pending.

The [submission plan](PORTFOLIO.md) groups ten original sections into eight research drafts, followed by a companion to Matthew Hart's paper and a methods draft based on Mali's controls. Each of A through J has a PDF and a self-contained source ZIP. The [57-page section edition](output/pdf/selected-collatz-results.pdf) preserves the earlier numbering. See the [evidence audit](AUDIT.md) and [comparison with Mali's shortlist](reviews/mali-dec23.md) before circulation. These are working drafts. No Hexagon submission has been made.

What would one counterexample force? It would leave frequent disagreements between affine progressions, impose rank conditions over every field and constrain the repetitions in its parity word. These papers isolate the arguments behind those statements. **The Collatz conjecture, the exclusion of additional positive cycles and the boundedness of every positive orbit remain open.**

## Where to start

| Question | First reading | What remains |
|---|---|---|
| Could one implication prove Collatz? | [Hart's affine criterion](https://principia-math.com/api/ws/files/675f3d8efa1a9d39537aef4af29cf33b) and [Paper 07](output/pdf/07-affine-rank.pdf) | Prove that one direction of disagreement is sufficiently rare on one genuinely different pair. |
| What cycles have been excluded? | [Paper 08](output/pdf/08-return-coding.pdf) | Handle words where both choices of return letter have at least three distinct return lengths. |
| What structure cannot persist on an escaping orbit? | [Paper 05](output/pdf/05-escape.pdf) | Control paths that avoid the nested repetitions in the theorem. |

For a short, self-contained introduction, start with [Paper 01](output/pdf/01-hankel.pdf). A single linear relation among many overlapping shifts forces the first two columns to agree. The argument works in every characteristic.

## Original sections

Numbers identify papers, independently of the [review scores](RANKINGS.md). Each PDF includes an abstract, mathematical argument, scope and source credits.

| No. | Manuscript | Main result | Source |
|---:|---|---|---|
| 01 | [When a Collatz label has a linear recurrence](output/pdf/01-hankel.pdf) | Exact finite criterion for full Hankel rank over any field. | [TeX](papers/01-hankel.tex) |
| 02 | [A denominator bound from one rotation of a Collatz word](output/pdf/02-rotated-cuts.pdf) | An effective lower bound that works with a growing number of pieces. | [TeX](papers/02-rotated-cuts.tex) |
| 03 | [Two counts of parity words separate Collatz cycles from escape](output/pdf/03-positive-bridges.pdf) | Positive mass at every fixed odd target above one and three exact tests. | [TeX](papers/03-positive-bridges.tex) |
| 04 | [Cancellation in rational Collatz cycles](output/pdf/04-moving-pieces.pdf) | Denominator growth for structured words and a change between two and three valleys. | [TeX](papers/04-moving-pieces.tex) |
| 05 | [A logarithmic bound for nested blocks in Collatz parity words](output/pdf/05-escape.pdf) | A restriction on arbitrarily deep return substitutions along nonrepeating paths. | [TeX](papers/05-escape.tex) |
| 06 | [A short binary extension that merges two Collatz trajectories](output/pdf/06-mergers.pdf) | Explicit bounds on the bits needed to merge affine pairs on a progression. | [TeX](papers/06-mergers.tex) |
| 07 | [Linear independence of Collatz labels on affine progressions](output/pdf/07-affine-rank.pdf) | If Collatz fails, many affine columns resist deletion of sparse sets of rows. | [TeX](papers/07-affine-rank.tex) |
| 08 | [Binary return words in Collatz cycles](output/pdf/08-return-coding.pdf) | A determinant argument rules out reduction to a letter appearing just once. | [TeX](papers/08-return-coding.tex) |
| 09 | [Smaller companions for Collatz orbits](output/pdf/09-companions.pdf) | Two substitutions exclude exponent patterns at a least unbounded start. | [TeX](papers/09-companions.tex) |
| 10 | [Two smaller comparisons on almost every exponent in a Collatz family](output/pdf/10-signed.pdf) | A finite error bound transfers to fixed arithmetic progressions. | [TeX](papers/10-signed.tex) |

## Editorial review

Three Astra reviewers examined the campaign from the perspectives of [full Collatz](reviews/whole.md), [cycles](reviews/cycles.md) and [divergence](reviews/escape.md). The [combined ranking](RANKINGS.md) gives separate 1–10 scores for originality, surprise and usefulness toward each goal. It distinguishes 13 main entries from three analytic candidates needing further review. [Evidence and attribution](EVIDENCE.md) explains the source record, external theorems, exact checks and limits of this assessment.

These are editorial drafts prepared with AI assistance. The source notes and Lean files identify the mathematical contributors. Publication bylines and priority claims are reserved for review with those contributors. No submission to Hexagon is implied.

## Rebuild and check

### Lean proofs

The [Lean guide](lean/README.md) maps 45 checked declarations to Papers 01, 04, 06, 07, 08, 09 and 10. It distinguishes the proofs from their assumptions. Paper 04 includes an unconditional three-valley construction. Its asymptotic results still depend on unproved reductions. Papers 04, 07 and 08 use explicit estimates from the literature.

With [elan](https://github.com/leanprover/elan) and Python 3.10 or later, run the Lean checks separately from the repository root.

```sh
python3 lean/verify.py
```

To check selected papers, append their numbers, for example `python3 lean/verify.py 04 09`. The first run downloads the pinned Lean toolchain and Mathlib dependencies.

### Manuscripts

With Python 3.10 or later and pdfLaTeX including the packages in [selection.sty](papers/selection.sty), run the following from the repository root.

```sh
python history.py
python build.py
python -m pip install pypdf pymupdf reportlab
python assemble.py
python volume.py
python verify.py
```

For one manuscript use `python build.py 5`. Each build takes two passes. The verifier checks the PDFs, local links and scores, and executes the small exact calculations printed in Papers 05 and 08. It also checks the two new control examples, the project bylines, source packages and research-history links. It does not run Lean. Independent Lean sources are linked in the [evidence record](EVIDENCE.md).
