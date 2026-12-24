# Lean proofs for the selected Collatz papers

[Audit.lean](Audit.lean) checks 45 declarations associated with seven [numbered manuscripts](../README.md). Some are alternative formulations or intermediate lemmas. Papers 02, 03 and 05 have no coverage in this package.

Follow the links below to read the statements. The supporting proofs are under [Proofs](SelectedResults/Proofs). **Paper 04 has two unproved reductions.** Papers 04, 07 and 08 also use results from the literature as explicit hypotheses.

## Statement guide

### [01 · Hankel rank](SelectedResults/HankelRank.lean)

`dependent_iff_constant` and `dependent_iff_first_two_equal` characterize dependence of the columns. `rank_form` states the same equivalences with matrix rank. In the dependent case, `exact_rank` computes the rank from the first entry that differs from the constant prefix, including the case of a constant matrix. `binary_rank` proves that a binary label gives the same rank over any two fields.

### [04 · Rational denominators](SelectedResults/MovingPieces.lean)

`three_valley_denominator` and `reduced_denominator` give the strict bound q > 2¹¹⁶ at length 1000 with 600 ones. `three_valley_bits` allows varying lengths and numbers of ones under an explicit gap condition. `unbounded_cancellation` constructs primitive three-valley words of arbitrarily large length with gcd(D, P) > 2^(S/4). These results are unconditional.

The asymptotic results are conditional.

| Result | Conclusion | Hypotheses beyond the word family |
|---|---|---|
| `fixed_valleys` | At most (1 − 1/r)S + o(S) bits of cancellation and log₂ q ≥ S/r − o(S) | `FixedReduction` and `LagariasInput` |
| `primitive_pairs` | Only o(S) bits of cancellation for primitive words with two valleys | `FixedReduction` |
| `long_pieces` | log₂ q ≥ S/L − o(S) for L long pieces with short connectors and fixed points of small height | `MovingReduction` and `LagariasInput` |

Lean proves the [Fourier bound](SelectedResults/Proofs/MovingPieces/Fourier.lean) (`sparse_factor`), the [pairing argument](SelectedResults/Proofs/MovingPieces/Pairing.lean) (`square_of_pair_root`), the [height inequality](SelectedResults/Proofs/MovingPieces/FactorHeights.lean) (`factor_bound`) and the [passage to asymptotic bounds](SelectedResults/Proofs/MovingPieces/Asymptotics.lean) (`bounds_of_factors`).

**What remains open in Lean.** `FixedReduction` and `MovingReduction` require the character reductions and the application of the fixed or moving coefficient gcd estimates. They must produce a common factor with a nonzero sparse coefficient after reduction and show that the coefficient heights and the logarithm of the residual gcd contribute o(S). In the two-valley case, `FixedReduction` must also supply the projected terms at a common root. Lean proves that those terms force a square. Neither reduction has been proved in this package.

### [06 · Mergers on a residue class](SelectedResults/AffineMergers.lean)

`merger_on_residue_class` gives an integer inequality and `first_bound` gives its logarithmic form. `both_bounds` proves both length estimates for the same residue class and meeting time, including the sharper bound with leading term 5g. `simultaneous_mergers` gives a common time and subprogression for a finite list of affine pairs with prescribed low bits.

### [07 · Affine independence](SelectedResults/AffineRank.lean)

`independence_of_hart` and `all_functionals_of_hart` assume the directed disagreement estimate `HartInput` for the affine forms in the paper. They cover fixed coefficients and the common intervals for every field, including nonzero constant functionals.

The alternative proofs `collatz_of_dependence` and `independent_on_common_intervals` assume Mazur’s positive predecessor density statement. The optional `--mazur` check below verifies that input in the external ledger.

### [08 · Binary return words](SelectedResults/ReturnCoding.lean)

`no_singleton_of_lagarias` rules out a singleton on a nontrivial cycle. `maximal_counts` proves that every maximal coding has at least three distinct return counts for each letter. Both use [LagariasInput](SelectedResults/Proofs/Shared/LogGap.lean), the same approximation bound used in Paper 04. The package assumes that estimate.

`matveev_of_lagarias` derives the particular two-logarithm bound used by `no_reducible_cycle`. The finite result `cycle_with_few_odd_steps` is unconditional and covers up to 305 odd steps.

### [09 · Smaller companions](SelectedResults/Companions.lean)

`explicit_motif` proves that the companion is odd and gives z = m − (A/B)(t − m) with denominators cleared. `explicit_block` gives m − 2. Both include positivity, strict descent, avoidance of 1 and equivalence of boundedness. `motif_companion` and `block_companion` give the existential forms.

`motif_not_least_unbounded` and `block_not_least_unbounded` exclude the two patterns at the least unbounded start. `block_not_least_cycle` also excludes the block pattern at the least bounded start avoiding 1.

### [10 · Signed mergers](SelectedResults/SignedMergers.lean)

`listed_unsuccessful_fraction` and `listed_density_one` give the finite error bound and density one using exactly the two [lists of comparisons](SelectedResults/Proofs/SignedMergers/ParentContacts.lean) in Section 5. `list_ranks` bounds the ranks along each list. `listed_growing` allows d = o(√(log X)) at fixed m. The earlier `unsuccessful_fraction` and `successful_density_one` allow every comparison of smaller rank.

`unmerged_fraction` gives the two-sided survival estimate. `word_fraction` states it as a count of binary words, and `all_states_upper` includes the absorbed state.

## Run the checks

Install [elan](https://github.com/leanprover/elan) and Python 3.10 or later, then run the following from this folder.

```sh
python3 verify.py           # Build all seven papers and audit all 45 declarations
python3 verify.py 04 09     # Build and audit just these papers
python3 verify.py --replay  # Also replay the compiled modules with leanchecker
python3 verify.py --mazur   # Also build and audit the external ledger results for Paper 07
```

The first run downloads Lean 4.36.0 and the Mathlib dependencies pinned in [lake-manifest.json](lake-manifest.json). Allow several minutes for the initial build. Lake stores the local build in `.lake/`.

The verifier scans all modules under `SelectedResults/` for disallowed declarations and tactics, including `sorry`, `axiom` and `native_decide`. It builds the selected modules and checks the corresponding entries in [Audit.lean](Audit.lean) with `#print axioms`. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.

The axiom check leaves the hypotheses in each theorem intact. A passing check for a conditional result verifies the implication. The assumptions still require separate proofs.

The optional `--mazur` check downloads the [pinned Principia ledger](https://github.com/PrincipiaMathOrg/collatz-lean-ledger-snapshot/tree/d8d5469e940b72efabb9101145b6c523136a0494) and checks its proof of positive predecessor density and two related affine results. It leaves the local statements unchanged.

## Where the files come from

The 72 modules in [SelectedResults](SelectedResults) include seven statement files. Many supporting proofs adapt extracts from the Principia ledger. Their headers identify the original modules, and the declarations retain their ledger names.

Two supporting proofs come from project notes. [ExactPrefix](SelectedResults/Proofs/HankelRank/ExactPrefix.lean) follows [Sven Ullrich's extension of the Hankel argument](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-fba138354a). [DenominatorBound](SelectedResults/Proofs/MovingPieces/DenominatorBound.lean) formalizes the [finite valley estimate](https://principia-math.com/projects/21101d29c1c16bddbe4be7f9951c8db5/notes?note=n-7b302ef125). See the [record of contributions](../CONTRIBUTIONS.md) for the research history.
