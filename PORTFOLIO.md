# A submission plan for the Principia Collatz campaign

**23 December 2026 · drafts for review · all permissions pending**

[Read A through J](output/pdf/project-portfolio.pdf) | [Research histories](CONTRIBUTIONS.md) · [Evidence audit](AUDIT.md) · [Mali’s proposals](reviews/mali-dec23.md)

The first conversation should be with **Matthew Hart** about his [existing elementary paper](https://principia-math.com/api/ws/files/675f3d8efa1a9d39537aef4af29cf33b). The first manuscript to circulate to its contributors from this collection is **A**, followed by **H**. A excludes a full recursively defined class of cycle words. H has a short proof, exact quantifiers and few dependencies. Neither needs the analytic conjectures behind other projects.

## Research drafts A through H

The proposed byline is **Principia Math Project** except in B and its two parts, which use **Principia Collatz Project Collaboration**. Contacts are for attribution review, including sources that may require only a citation. The numbers are stable section identifiers from the reading copy. Each ZIP contains an independent pdfLaTeX project. The joint PDFs B and F are the proposed reading order for those submissions. Do not also submit the separate parts.

| Candidate and files | Suggested human contacts, pending agreement | Editorial decision and remaining review |
|---|---|---|
| **A** · [Binary return words](output/pdf/08-return-coding.pdf) · [source](candidates/A-returns.zip) | Anton Shakov, then @mali, Eric Hou and Sven Ullrich | §08. Lead with the recursive exclusion and strict separation from the tree family. Cite the two-block antecedents. Check broader prior exclusions before claiming priority. |
| **B** · [Rational denominators](candidates/B-denominators.pdf) · [source](candidates/B-denominators.zip) | @anton to trace the bridges team, @mali, @jackrichardson and @erichou for the question, earlier bounds and direction | §§04 + 02. Both bound cancellation in the same denominator. Start with fixed valleys, then use rotation to handle growing numbers of pieces. Mark which conclusions are effective. Check hypotheses of each external arithmetic estimate. |
| **C** · [Positive bridges](output/pdf/03-positive-bridges.pdf) · [source](candidates/C-bridges.zip) | Anton Shakov and the inverse-histories team | §03. Keep the two deadlines together because the same weighted count distinguishes cycles from escape. The three sufficient upper estimates remain open. Check priority versus existing inverse-tree methods. |
| **D** · [Nested blocks](output/pdf/05-escape.pdf) · [source](candidates/D-blocks.zip) | Anton Shakov, Ryan Sandford for independent checks | §05. The logarithmic obstruction applies to nonrepeating paths. Include the rational verifier. Compare the original constant and the separate improvements without silently changing the proof. |
| **E** · [Smaller companions](output/pdf/09-companions.pdf) · [source](candidates/E-companions.zip) | Anton Shakov and @uimspeedrun | §09. The comparison starts at a least failure and replaces a word by one from a cheaper input. D instead studies one long path. Verify which translation and graph statements match the community modules. |
| **F** · [Constructing and counting mergers](candidates/F-mergers.pdf) · [source](candidates/F-mergers.zip) | @kelvinleung and @rajagopalnagarajan | §§06 + 10. First choose an extension under a worst-case budget. Then count unsuccessful extensions and transfer to two earlier comparisons. Credit the known tail law and check rank dependencies separately. |
| **G** · [Affine independence](output/pdf/07-affine-rank.pdf) · [source](candidates/G-affine-rank.zip) | Sven Ullrich, Matthew Hart, @kelvinleung, @uimspeedrun and Eric Hou | §07. Includes the short merger proof. Cite Hart for directed disagreements and Ullrich for transport. Review dependence on the last external transport lemma. |
| **H** · [Hankel rank](output/pdf/01-hankel.pdf) · [source](candidates/H-hankel.zip) | Anton Shakov and Sven Ullrich, @mali for verification | §01. A finite field-independent equivalence for internal labels. Unlike G it needs neither a global counterexample nor asymptotic deletion estimates. Check existing recurrence literature. |

## Companion and methods draft

**I | [Two tests for Hart's hypotheses](candidates/I-criterion.pdf) | [source](candidates/I-criterion.zip)**

The [original elementary criterion](https://principia-math.com/api/ws/files/675f3d8efa1a9d39537aef4af29cf33b) remains Matthew Hart's manuscript. The new project companion applies it to a single altered edge and explains the failure of the analogous implication under an increment of five. Review with @matthewhart, @uimspeedrun and @mali. Consider it as a supplement to Hart's work. Do not submit it as an independent discovery of his theorem.

**J | [Two controls for cycle arguments](candidates/J-controls.pdf) | [source](candidates/J-controls.zip)**

The new methods draft develops @mali's proposal. It proves the minimal-increment construction and the least-predecessor control, then illustrates both on short cycles. Ask @mali to review the scope, attribution and distinction from classical work before considering a deposit. The [earlier comparison](reviews/mali-dec23.md) records the proposal that led to the draft.

## A possible connection to the conjecture

[The affine review](reviews/affine-dec23.md) matches Hou’s four-term predictor to Hart’s pair. On a dyadic interval of length X = 2^j the count of either directed disagreement is bounded **above** by R + 3E, where R counts residuals and E counts edited sites. An upper bound o(X/j^b) for each fixed b on all late intervals would give the elementary route. Under the stronger rate assumptions in that review, o(X/√j) along a subsequence would suffice. The present construction gives neither bound. Taking the true label as predictor simply puts the cost back into R. Even perfect coverage of F’s exponential family controls only logarithmically many starts through height X.

[The rank review](reviews/rank-dec23.md) explains the remaining exceptional parameters. [The escape review](reviews/escape-dec23.md) distinguishes exclusion at a least failure from a restriction on every injective path. The two official open steps remain open.
