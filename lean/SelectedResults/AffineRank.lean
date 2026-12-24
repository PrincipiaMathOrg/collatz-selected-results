import SelectedResults.Proofs.AffineRank.AdaptiveColumns

/-!
# Paper 07: independence of the columns on affine progressions

A form `⟨a,b⟩` is `n ↦ 3^a n + b`. A property holds along `sparse` if its
exceptions number `o(2^k/k^b)` in `[2^k,2^(k+1))` for every `b`.

The hypothesis `mazur` says that the predecessors of a positive integer
coprime to three have positive lower density. Both theorems below assume it.
Run `python3 verify.py --mazur` to check the separate proof of this density
statement and two related affine results in the Principia ledger.
-/

namespace SelectedResults.AffineRank
open CollatzConjecture CollatzConjecture.AR CollatzConjecture.AffineCriterion Filter

variable {ι : Type} [Fintype ι]

/-- An affine relation outside a negligible set of rows implies Collatz. -/
theorem collatz_of_dependence (mazur : PositiveUnitPredecessorMass)
    {K : Type*} [Field K] {s : ι → F} {a : ι → K} {c : K}
    (distinct : Function.Injective s) (nonzero : ∃ i, a i ≠ 0)
    (relation : ∀ᶠ n in sparse, c + ∑ i, a i * binary reachesOneBool (s i) n = 0) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_affine_dependence mazur distinct nonzero relation

open Classical in
/-- If Collatz fails, one exponent `B` and infinitely many intervals work for
every field and every choice of coefficients. -/
theorem independent_on_common_intervals (mazur : PositiveUnitPredecessorMass)
    (fails : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (s : ι → F) (distinct : Function.Injective s) :
    ∃ B : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ (K : Type*) [Field K] (a : ι → K) (c : K), (∃ i, a i ≠ 0) →
        2^k < k^B * ((Finset.Ico (2^k) (2*2^k)).filter fun n =>
          c + ∑ i, a i * (if reachesOneBool (argument (s i) n) then 1 else 0) ≠ 0).card :=
  simultaneous s (fun n i => reachesOneBool (argument (s i) n)) EventuallyEq.rfl inv
    (separates_of_failure mazur fails) distinct

end SelectedResults.AffineRank
