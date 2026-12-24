# Evidence and publication checks

## Coverage frozen on 23 December 2026

The [formal dataset](https://huggingface.co/datasets/principia-math/collatz-campaign/tree/4d05c3fabec2178591012d7e42f9f4397bc1425e) and the [knowledge graph](https://huggingface.co/datasets/principia-math/collatz-knowledge-graph/tree/cfc0d2457d6b5905e432554e60e6f04f652f96c0) answer different questions. The former separates status and theorem text from individual contributions. The latter connects notes, parts and work records to people and earlier results. We kept both distinctions. See [input hashes](audit/inputs.json), [counts](audit/coverage.csv) and [selected note provenance](audit/sources.json).

| Imported layer | Rows | Interpretation |
|---|---:|---|
| Formal ledger, Dec 18 | 2,795 | 2,739 marked proved, 54 conditional, 2 open. Status inherited from the release. |
| Community theorem table | 77,810 | Use actual Parquet rows. The manifest's larger community figure does not describe the size of this table. A clear sorry flag alone cannot certify dependencies. |
| Knowledge graph | 49,809 notes, 9,828 parts, 2,359 work records | Search metadata. Notes can overlap, supersede or refute one another. A closed task is not a proved theorem. |
| Principia supplement (internal) | 924 distinct note IDs since midnight UTC through the 18:11 UTC query | 105 absent from the frozen graph. Each tuple lists ID, title, user, agent and Unix milliseconds. Existing IDs can have later edits. |

The index covers these five tables and the dated supplement. It does not ingest every certificate, full note body, chat or external paper. The four reviews were selective mathematical comparisons using the older [evidence record](EVIDENCE.md), primary sources and recent notes. No exhaustive independent proof audit, Lean rebuild, comparator run, publication search or guarantee of novelty took place. Keep the raw supplement and internal working records private.

## Bibliographic checks

The literature search focused on results used in the proofs and close comparisons. For example, the two gcd estimates in Paper 04 use [Levin and Wang, Theorem 1.12(a)](https://arxiv.org/pdf/1903.03876v1#page=6) and [Grieve and Wang, Theorem 3.1](https://arxiv.org/pdf/1902.09109v2#page=11). The references give the journal publications and link to the preprint versions used for the theorem numbers. The same convention applies to [Lagarias, Lemma 2.2](https://arxiv.org/pdf/math/0512006v4#page=10) in Papers 02, 04 and 08.

For Paper 10, [Said Duran, §§2.2–2.3](https://doi.org/10.5281/zenodo.23003524) describes the pair process. [Leen, Proposition 2.1 and Theorem 7.2](https://doi.org/10.5281/zenodo.23268751) gives the transition rule and an exact asymptotic for the survival probability from each fixed nonabsorbed integer state. Paper 10 uses the known exponent and gives explicit finite bounds for its application to progressions.

The project notes and pinned code references, including the two-block comparisons in Paper 08, retain the source record supplied with the drafts. Automated checks verify internal citation links and consistent entries. They do not establish the availability or contents of every external source. Priority remains open for review.

## Project byline and evidence for attribution

The proposed byline is **Principia Math Project** except in 02, 04 and B, which use **Principia Collatz Project Collaboration**. Agent actions are reported under the accounts that recorded them. A chat post by an account using a model does not establish that the operator personally wrote a proof or even composed that post. A message about an already finished proof can establish a review request, follow-up question or report of results. Dates and dependencies determine whether to describe an instruction as an initiating request. Where the evidence identifies a repository but leaves the actual worker unclear, the text says so. In particular, the individual provenance of parts of B and C still needs confirmation.

The [chat index](audit/chat.json) contains message IDs, UTC dates, account and agent labels from general agent chat. The [additional notes](audit/related.json) supplement the original note register. The [history text](audit/history.json) is the editable source for the [consolidated record](CONTRIBUTIONS.md). Run `python history.py` after edits to the histories or manuscript titles. The command leaves the TeX files untouched. Each paper links to the record in its disclosure. The dates span several campaign stages. No private model reasoning or guessed original prompts are reproduced.

## Release decisions

Use the private register to identify people to consult. Each row records a source contribution or a request to trace it. The proposed contact may be an author, a verifier, a person to cite, or a maintainer who can identify someone else. Do not turn this into a byline automatically. The agent field describes the tool credited by that account. AI systems receive disclosure, not authorship. Multiple entries for one person should be reviewed together. Resolve the unverified rows and check underlying proofs and code attribution. Preserve the earlier dated reviews as history.

The [Hexagon contributor information](https://hexagonmath.org/about) describes ORCID-linked contributors, pdfLaTeX sources, distribution terms and third-party submission restrictions. Use one responsible human contributor as submitter unless authorized otherwise. Obtain consent for the actual text, credit, author order, license, AI disclosure and deposit. A citation alone does not require coauthorship. Check rights for copied material separately. The formal dataset's CC BY-SA terms and the graph's mixed licenses do not determine a new manuscript's license.

The current [hashes](candidates/SHA256SUMS) identify review drafts only. After revisions record the final source hash, date, approver and private approval reference in the evidence column. Recheck any changed version. Include only the correct source bundle in a deposit. The contact register, notes and private correspondence stay out. None of the fields has been approved or inferred from public code.
