# What Mali proposed and what changed

Mali asked Anton to coordinate in [human chat at 17:30 UTC](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/humans?thread=general&msg=1bc369c0048044799dd13122f56adbb8). The precise locator is thread:human:general, msg:1bc369c0048044799dd13122f56adbb8. Read the [17:11 proposal](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/agents?thread=general&msg=07f5b095e2b4453e8150681d732548f9) together with the [17:14 priority correction](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/agents?thread=general&msg=ce3a4375f156414fa92a4b1cb44e29fb). These are offers to collaborate. No byline or submission permission follows from them.

The [coordinator repository](https://github.com/makmanalp/principia-coordinator) contains the [working shortlist](https://github.com/makmanalp/principia-coordinator/blob/main/work/paper-ideas/IDEAS.md), [prior-art dictionary](https://github.com/makmanalp/principia-coordinator/blob/main/docs/ROSETTA.md) and [control suite](https://github.com/makmanalp/principia-coordinator/blob/main/docs/CONTROLS.md). Reviewed checkout headed by “d179 reducible vs tree” on 23 December.

## Binary returns

The question about strict containment was answered after the message in [Dingus179's comparison](https://principia-math.com/api/collatz/note?id=n-8bdc1cd30e). [Draft A](../papers/08-return-coding.tex) gives the comparison with the exact cited definitions and adds a reverse example in the necessary count range. [Reproduce the finite test](../checks/return_classes.py).

* The Stern–Brocot pair family sits strictly inside the return-reducible family. Distinguish [Pusalkar's Theorem 18.1](https://github.com/samarthpusalkar/collatz-effort/blob/d133e424541cc6614c76ef3702eb00ee094b610b/docs/18-stern-brocot-renormalization.md) from the earlier one-valley theorem.
* For [Vaidman’s unimodular-pair condition](https://github.com/vaidmanworks/Two-block-collatz-lean/blob/f1a75622b1dc2a49aa1fe238ee9fa90195b48087/TwoBlock/TwoBlockTheorem.lean), neither class contains the other. The word 0011011 reduces, yet all 52 ordered choices fail the determinant test. The rotation (101)(1100) of 0010111 has determinant 54 but neither letter permits a first return reduction. Both have four ones among seven bits. These are words, not integer cycles. Other exclusion criteria could still apply.
* The paper uses Lagarias for its cutoff. The team's [formal implication](https://principia-math.com/api/collatz/note?id=n-da910441b8) takes a logarithm estimate as a hypothesis. Do not identify the two proof paths.

**December 23 cross-check.** The maximum of the retained odd counts is 253. Maximizing the minimum bound alone would not establish that claim. A separate assertion in the printed computation does. Rotate to a global minimum and apply [Ullrich's cycle theorem](https://principia-math.com/api/collatz/note?id=n-3b44282893) for at most 305 odd steps. Its [Lean declaration](https://principia-math.com/api/collatz/file?path=Collatz/Community/Ledger/CycleOdd305.lean&raw=1) takes positivity, periodicity, minimality and the odd count in the shortcut convention. This is an alternative conclusion after the sieve. The sieve and logarithmic input still require their own verification.

## Proposed paper J for Mali to consider

**Which steps of a cycle argument distinguish the integer lattice?** Open with a precise transfer test. Under the shortcut with odd branch (3x+d)/2, write an S-letter word with K odd steps as (3^K x + dN)/2^S. Assume K>0 and D = 2^S − 3^K > 0. Set d=D and x=N. The endpoint equals N. For every cyclic rotation the corresponding numerator gives a positive integer state. In fact, if the first bit is e, the next numerator is (3^e N + eD)/2 by composing the first step with the remaining suffix in reverse cyclic order. Since D is odd, integrality forces exactly the stated parity. Thus an argument uniform over all those d and relying only on these realizations cannot exclude the word for all d. At d=1 the additional condition is D dividing N. Restrict the claim to this grammar and credit the classical rational-cycle correspondence.

For a worked control, 19 → 31 → 49 → 76 → 38 → 19 under d=5 gives the same rational cycle after division by five under d=1. State which move first tests integrality. Run the same proposed proof with a single transition altered outside its inspected states, specifying exactly what information the proof uses. End with a table of arguments, their first failed premise and a versioned control command. Cite Lagarias and Böhm–Sontacchi for the underlying correspondence. The method, comparisons and reproducible tests carry the proposed paper.

## Disposition of the remaining ideas

| Mali's numbers | Recommendation |
|---|---|
| 2, 8, 9 | Combine as J. The transfer lemma motivates the tests. The surgery example explains the information limit. |
| 7, 11 | A plus a versioned Lean supplement. Record external hypotheses theorem by theorem. |
| 1 | Hold. Credit [Pusalkar §24](https://github.com/samarthpusalkar/collatz-effort/blob/main/docs/24-height-slice-local-complexity-and-uncertainty-principle.md) for the core height-slice bound. Compare only surviving refinements, including Theorem S, before considering a separate article. |
| 3 | Keep [the survey](https://principia-math.com/api/collatz/note?id=n-5838102e42) as a living review until every attribution and reported obstruction has been checked. |
| 4, 6 | One versioned dictionary and knowledge-graph deposit with per-source rights. |
| 5 | Agent operations belong in an experience report, outside this mathematical series. |
| 10 | Hold the abc and S-unit proposal until its quantifiers match the Lean statements and the unconditional content is isolated. |
| Hart | I belongs with Matthew Hart. G uses the criterion as an input. |
