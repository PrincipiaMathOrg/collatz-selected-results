# Lean proofs for the selected Collatz papers

This package covers 16 statements from seven of the ten numbered papers. It contains no formalizations for Papers 02, 03 or 05. The numbers below refer to the [numbered manuscripts](../README.md), including when two manuscripts appear together in a combined draft.

Start with the statement files linked below. The corresponding folders under [Proofs](SelectedResults/Proofs) contain their supporting arguments. Each theorem name in the table is relative to the namespace `SelectedResults.<file>`.

| Paper | Theorems | What Lean proves | Differences from the manuscript |
|---|---|---|---|
| 01 | [`HankelRank`](SelectedResults/HankelRank.lean): `dependent_iff_constant`, `dependent_iff_first_two_equal` | The equivalence of all three conditions in the main theorem. | The exact rank formula. |
| 04 | [`MovingPieces`](SelectedResults/MovingPieces.lean): `three_valley_denominator` | The reduced denominator exceeds 2¹¹⁶ for a word of length 1000 with 600 ones and three valleys. | The asymptotic bounds and the three-valley construction. |
| 06 | [`AffineMergers`](SelectedResults/AffineMergers.lean): `merger_on_residue_class` | The merger on a residue class with the first length bound. | The second bound and the simultaneous corollary. |
| 07 | [`AffineRank`](SelectedResults/AffineRank.lean): `collatz_of_dependence`, `independent_on_common_intervals` | Both independence results under Mazur's density hypothesis. | The paper uses Hart's criterion. The separate ledger check below covers the density input to the Lean proof. |
| 08 | [`ReturnCoding`](SelectedResults/ReturnCoding.lean): `no_reducible_cycle`, `cycle_with_few_odd_steps` | The return-coding exclusion assumes Matveev's bound. The result for cycles with at most 305 odd steps is unconditional. | The cutoff using Lagarias's bound and the comparison with two-block exclusions. |
| 09 | [`Companions`](SelectedResults/Companions.lean): `motif_companion`, `motif_not_least_unbounded`, `block_companion`, `block_not_least_unbounded`, `block_not_least_cycle` | Both patterns are excluded at the least unbounded start. The block pattern is also excluded at the least start of a nontrivial cycle. | The Lean statements assert that smaller companions exist. Their explicit values appear in the proofs. |
| 10 | [`SignedMergers`](SelectedResults/SignedMergers.lean): `unmerged_fraction`, `unsuccessful_fraction`, `successful_density_one` | The two-sided word count, the finite error bound and density one for fixed `d`. | The remark on growing `d`. Lean's comparisons may use any smaller rank, while the paper names a finite list. |

## Run the checks

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or later, then run the following from this folder.

```sh
python3 verify.py           # Build all seven papers and audit the 16 statements
python3 verify.py 04 09     # Build and audit just these papers
python3 verify.py --replay  # Also replay the compiled modules with leanchecker
python3 verify.py --mazur   # Also build and audit the external ledger results for Paper 07
```

The first run downloads Lean 4.36.0 and the Mathlib dependencies pinned in [lake-manifest.json](lake-manifest.json). Allow several minutes for the initial build. Lake stores the local build in `.lake/`.

The verifier scans all modules under `SelectedResults/` for disallowed declarations and tactics, including `sorry`, `axiom` and `native_decide`. It builds the selected modules and checks the corresponding entries in [Audit.lean](Audit.lean) with `#print axioms`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

An explicit hypothesis is part of the theorem statement and does not appear as an axiom. In particular, the default check can pass with both inputs below still assumed. Comparing each formal statement with the manuscript requires reading the statement file.

## The two outside inputs

**Paper 07.** Mazur's density statement says that the predecessors of a positive integer coprime to three have positive lower density. The local theorems take `PositiveUnitPredecessorMass` as a hypothesis. The optional `--mazur` check downloads the [pinned Principia ledger](https://github.com/PrincipiaMathOrg/collatz-lean-ledger-snapshot/tree/d8d5469e940b72efabb9101145b6c523136a0494) and checks its proof of the density statement and two related affine results. This larger build leaves the local statements unchanged.

**Paper 08.** The formal exclusion assumes `MatveevTwoThree`, a lower bound for a linear form in two logarithms. This package does not prove that bound. The manuscript uses a different estimate due to Lagarias.

## Where the files come from

The 60 modules in [SelectedResults](SelectedResults) include seven statement files. Most supporting proofs are extracts from the Principia ledger. Their headers identify the original modules, and the declarations retain their ledger names.

Two supporting proofs come from project notes. [ExactPrefix](SelectedResults/Proofs/HankelRank/ExactPrefix.lean) follows [Sven Ullrich's extension of the Hankel argument](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fba138354a). [DenominatorBound](SelectedResults/Proofs/MovingPieces/DenominatorBound.lean) formalizes the [finite valley estimate](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7b302ef125). See the [record of contributions](../CONTRIBUTIONS.md) for the research history.
