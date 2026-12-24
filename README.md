# Principia Math Project

**Collatz research drafts, 23 December 2026** | [Project portfolio](output/pdf/project-portfolio.pdf) | [Who did what](CONTRIBUTIONS.md) | [Source packages](candidates)

The proposed byline is **Principia Math Project**, except in Papers 02 and 04 and their combined version B, which use **Principia Collatz Project Collaboration**. Each manuscript discloses AI involvement on the first page. Authorship and submission consent remain under review.

The [submission plan](PORTFOLIO.md) groups ten original sections into eight research drafts, followed by a companion to Matthew Hart's paper and a methods draft based on Mali's controls. Each of A through J has a PDF and a self-contained source ZIP. The [numbered edition](output/pdf/selected-collatz-results.pdf) preserves the earlier numbering. See the [evidence audit](AUDIT.md) and [comparison with Mali's shortlist](reviews/mali-dec23.md) before circulation. These are working drafts. No Hexagon submission has been made.

What would one counterexample force? It would leave frequent disagreements between affine progressions, impose rank conditions over every field and constrain the repetitions in its parity word. These papers isolate the arguments behind those statements. **The Collatz conjecture, the exclusion of additional positive cycles and the boundedness of every positive orbit remain open.**

## Where to start

| Question | First reading | What remains |
|---|---|---|
| Could one implication prove Collatz? | [Hart's affine criterion](https://principia-math.com/api/ws/files/675f3d8efa1a9d39537aef4af29cf33b) and [Paper 07](output/pdf/07-affine-rank.pdf) | Prove that one direction of disagreement is sufficiently rare on one genuinely different pair. |
| What cycles have been excluded? | [Paper 08](output/pdf/08-return-coding.pdf) | Handle words where both choices of return letter have at least three distinct return lengths. |
| What structure cannot persist on an escaping orbit? | [Paper 05](output/pdf/05-escape.pdf) | Control paths that avoid the nested repetitions in the theorem. |

For a short, self-contained introduction, start with [Paper 01](output/pdf/01-hankel.pdf). A single linear relation among many overlapping shifts forces the first two columns to agree. The argument works in every characteristic.

## Numbered manuscripts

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
| 08 | [Binary return words in Collatz cycles](output/pdf/08-return-coding.pdf) | Return coding on a nontrivial cycle cannot produce a letter appearing just once. | [TeX](papers/08-return-coding.tex) |
| 09 | [Smaller companions for Collatz orbits](output/pdf/09-companions.pdf) | Two substitutions exclude exponent patterns at the smallest start of an unbounded orbit. | [TeX](papers/09-companions.tex) |
| 10 | [Collatz orbit comparisons for almost all exponents in a progression](output/pdf/10-signed.pdf) | A density-one comparison with smaller starts on each fixed progression of exponents. | [TeX](papers/10-signed.tex) |

## References and contributions

Each paper cites prior results where they enter the argument. The numbered references link to articles, preprints and project notes. Source notes identify the proofs, calculations and formalizations behind the text. The [contribution record](CONTRIBUTIONS.md) gives the research history and links to discussions. Some project sources require access.

The bibliography is part of each TeX file. Combined papers B and F each have one list of references shared by both parts. The [evidence audit](AUDIT.md) records the limits of the source checks.

## Editorial review

Three Astra reviewers examined the campaign from the perspectives of [full Collatz](reviews/whole.md), [cycles](reviews/cycles.md) and [divergence](reviews/escape.md). The [combined ranking](RANKINGS.md) gives separate 1–10 scores for originality, surprise and usefulness toward each goal. It distinguishes 13 main entries from three analytic candidates needing further review. [Evidence and attribution](EVIDENCE.md) explains the source record, external theorems, exact checks and limits of this assessment.

## Rebuild and check

With Python 3.10 or later and pdfLaTeX including the packages in [selection.sty](papers/selection.sty), run the following from the repository root.

```sh
python history.py
python build.py
python -m pip install pypdf pymupdf reportlab
python assemble.py
python volume.py
python verify.py
```

The history script regenerates only [the contribution record](CONTRIBUTIONS.md). For one numbered manuscript use `python build.py 5`. Each build takes two passes. The verifier checks the PDFs, local links, scores, bylines, AI disclosures, source packages and contribution links. It checks that citations resolve to bibliography entries in each PDF and that shared entries agree across manuscripts. It also runs the finite calculations in Papers 05 and 08 and checks the control examples. It does not run Lean. Independent Lean sources are linked in the [evidence record](EVIDENCE.md).
