import SelectedResults.Proofs.HankelRank.ExactPrefix

/-!
# Paper 01: dependence of the Hankel columns

The exact rank formula in the paper is not formalized here.
-/

namespace SelectedResults.HankelRank
open CollatzConjecture.ATG.Hankel

variable {K : Type*} [Field K] {f : ℕ → K} {X L : ℕ}

/-- The columns are dependent exactly when `f` is constant through `2X`. -/
theorem dependent_iff_constant (h : Internal f L) (hX : 512 ≤ X) (hL : 3*X ≤ L) :
    (¬ LinearIndependent K (column f X (X/32))) ↔
      ∀ n : ℕ, 0 < n → n ≤ 2*X → f n = f 1 :=
  exact_prefix h hX hL

/-- The columns are dependent exactly when the first two agree. -/
theorem dependent_iff_first_two_equal (h : Internal f L) (hX : 512 ≤ X) (hL : 3*X ≤ L) :
    (¬ LinearIndependent K (column f X (X/32))) ↔
      column f X (X/32) ⟨0, by omega⟩ = column f X (X/32) ⟨1, by omega⟩ :=
  exact_two_columns h hX hL

end SelectedResults.HankelRank
