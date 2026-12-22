# Selected Collatz results

**Eight research papers from the Principia campaign** · 22 December 2026

[Read the 36-page collection](output/pdf/selected-collatz-results.pdf) · [Ranked results](RANKINGS.md) · [Proof status and sources](EVIDENCE.md) · [LaTeX](papers) · [Three independent reviews](reviews)

What would one counterexample force? It would leave frequent disagreements between affine progressions, impose rank conditions over every field and constrain the repetitions in its parity word. These papers isolate the arguments behind those statements. **The Collatz conjecture, the exclusion of additional positive cycles and the boundedness of every positive orbit remain open.**

## Where to start

| Question | First reading | What remains |
|---|---|---|
| Could one implication prove Collatz? | [Hart's affine criterion](https://principia-math.com/api/ws/files/675f3d8efa1a9d39537aef4af29cf33b) and [Paper 07](output/pdf/07-affine-rank.pdf) | Prove that one direction of disagreement is sufficiently rare on one genuinely different pair. |
| What cycles have been excluded? | [Paper 08](output/pdf/08-return-coding.pdf) | Handle words where both choices of return letter have at least three distinct return lengths. |
| What structure cannot persist on an escaping orbit? | [Paper 05](output/pdf/05-escape.pdf) | Control paths that avoid the nested repetitions in the theorem. |

For a short, self-contained introduction, start with [Paper 01](output/pdf/01-hankel.pdf). A single linear relation among many overlapping shifts forces the first two columns to agree. The argument works in every characteristic.

## Papers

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

## Editorial review

Three Astra reviewers examined the campaign from the perspectives of [full Collatz](reviews/whole.md), [cycles](reviews/cycles.md) and [divergence](reviews/escape.md). The [combined ranking](RANKINGS.md) gives separate 1–10 scores for originality, surprise and usefulness toward each goal. It distinguishes 13 main entries from three analytic candidates needing further review. [Evidence and attribution](EVIDENCE.md) explains the source record, external theorems, exact checks and limits of this assessment.

These are editorial drafts prepared with AI assistance. The source notes and Lean files identify the mathematical contributors. Publication bylines and priority claims are reserved for review with those contributors. No submission to Hexagon is implied.

## Rebuild and check

With Python 3.10 or later and pdfLaTeX including the packages in [selection.sty](papers/selection.sty), run the following from the repository root.

```sh
python build.py
python -m pip install pypdf pymupdf reportlab
python volume.py
python verify.py
```

For one manuscript use `python build.py 5`. Each build takes two passes. The verifier checks the PDFs, local links and scores, and executes the small exact calculations printed in Papers 05 and 08. It does not run Lean. Independent Lean sources are linked in the [evidence record](EVIDENCE.md).
