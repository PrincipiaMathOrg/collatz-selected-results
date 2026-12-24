import SelectedResults.Proofs.MovingPieces.Pairing
import SelectedResults.Proofs.MovingPieces.Asymptotics

/-!
# Paper 04: denominators of rational cycles

A word is a list of blocks `(k,l)`, each `k` ones followed by `l` zeros.
The primitive construction uses unbounded lengths S = 20(3N + 1).
-/

namespace SelectedResults.MovingPieces
open CollatzConjecture.ValleyOptimization CollatzConjecture.ValleyOptimization.Manuscript

/-- If a word has three valleys, length 1000 and 600 ones, the reduced
denominator of its rational fixed point has at least 117 bits. -/
theorem three_valley_denominator {w : Word} (hw : ∀ b ∈ w, 1 ≤ b.1 ∧ 1 ≤ b.2)
    (valleys : w.length = 3) (ones : K w = 600) (length : S w = 1000)
    (x : ℚ) (fixed : act (bits w) x = x) : 2^116 < x.den :=
  fixed_point_117 hw valleys ones length x fixed

/-- The same bound in the notation q = D / gcd(D,P) of Section 4. -/
theorem reduced_denominator {w : Word} (hw : Valid w) (valleys : w.length = 3)
    (ones : K w = 600) (len : S w = 1000) :
    2^116 < D w / Nat.gcd (D w) (P w) := by
  have hc : Contracts w := by
    unfold Contracts
    rw [ones,len]
    decide +kernel
  have h := MovingPieces.three_valley_denominator hw valleys ones len (root w)
    ((fixed_iff hc _).mpr rfl)
  rwa [root_den hc] at h

/-- The primitive three-valley family in Theorem 1. The inequality is
strict and the witness can exceed any prescribed length. -/
theorem unbounded_cancellation (N : ℕ) :
    ∃ w : Word, Valid w ∧ Primitive w ∧ w.length = 3 ∧ N < S w ∧
      K w < S w ∧ S w < 2*K w ∧ Contracts w ∧ 4 ∣ S w ∧
        2^(S w/4) < Nat.gcd (D w) (P w) :=
  construction N

open Filter Real

/-- The finite estimate of Section 4 for arbitrary run lengths. -/
theorem three_valley_bits {w : Word} (hw : Valid w) (valleys : w.length = 3)
    (ones : 6 ≤ K w) (gap : 4*3^K w ≤ (2:ℕ)^S w) (x : ℚ) (fixed : act (bits w) x = x)
    (n : ℕ) (small : (n:ℝ) < (10*(K w:ℝ)-67)/51) : 2^n < x.den :=
  three_bits hw valleys ones gap x fixed n small

/-- Missing arithmetic step of Section 3, including the reduction to
a nonzero coefficient with at most r terms. For two valleys it also
records the projected terms at a common root. -/
def FixedReduction : Prop :=
  ∀ (w : ℕ → Word) (r : ℕ), Family w → (∀ i, (w i).length = r) →
    FactorEstimates w r (fun v => r = 2 → PairRoot v)

/-- The two general estimates in Theorem 1, conditional on the fixed
coefficient reduction and the stated approximation bound. -/
theorem fixed_valleys (reduction : FixedReduction) (hl : LagariasInput)
    {w : ℕ → Word} (hw : Family w) {r : ℕ} (hr : 0 < r)
    (valleys : ∀ i, (w i).length = r) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop,
      logb 2 (G (w i)) ≤ (1 - 1/(r:ℝ)) * S (w i) + ε * S (w i) ∧
      (S (w i):ℝ)/r - ε * S (w i) ≤ logb 2 (root (w i)).den :=
  bounds_of_factors hw hl hr (reduction w r hw valleys) ε he

/-- The primitive two-valley clause of Theorem 1, conditional only on
the fixed coefficient reduction. A common root would force a square. -/
theorem primitive_pairs (reduction : FixedReduction) {w : ℕ → Word} (hw : Family w)
    (valleys : ∀ i, (w i).length = 2) (prim : ∀ i, Primitive (w i)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, logb 2 (G (w i)) ≤ ε * S (w i) := by
  have l2 := log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [reduction w 2 hw valleys (ε * log 2) (by positivity)] with i data
  have h := factor_bound (hw.contracts i) (by decide : 0 < 1) data
    (Or.inr ⟨rfl,fun root => primitive_no_pair_root (prim i) (root rfl)⟩)
  rw [logb, div_le_iff₀ l2]
  norm_num at h
  linarith

/-- A decomposition up to cyclic rotation. The fixed points may be
negative or zero, and the intervening lists may be empty. -/
def LongPieces (w : ℕ → Word) (L : ℕ) : Prop :=
  ∃ (η : ℝ) (U E : ℕ → Fin L → List Bool) (c : ℕ → Fin L → ℚ),
    0 < η ∧
    (∀ i, List.IsRotated (bits (w i)) (List.ofFn fun j => U i j ++ E i j).flatten) ∧
    (∀ i j, η * S (w i) ≤ (U i j).length ∧ act (U i j) (c i j) = c i j) ∧
    ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop,
      (∑ j, ((E i j).length:ℝ)) ≤ δ * S (w i) ∧
      ∀ j, Height.logHeight₁ (c i j) ≤ δ * S (w i)

/-- Missing arithmetic step of Section 5, including the proof that
some reduced coefficient is nonzero. -/
def MovingReduction : Prop :=
  ∀ (w : ℕ → Word) (L : ℕ), Family w → 2 ≤ L → (∀ i, Primitive (w i)) →
    LongPieces w L → FactorEstimates w L

/-- Theorem 2 conditional on the moving coefficient reduction and the
stated approximation bound. -/
theorem long_pieces (reduction : MovingReduction) (hl : LagariasInput)
    {w : ℕ → Word} (hw : Family w) {L : ℕ} (hL : 2 ≤ L)
    (primitive : ∀ i, Primitive (w i)) (pieces : LongPieces w L) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop, (S (w i):ℝ)/L - ε * S (w i) ≤ logb 2 (root (w i)).den := by
  have factors := reduction w L hw hL primitive pieces
  filter_upwards [bounds_of_factors hw hl (by omega : 0 < L) factors ε he] with i h
  exact h.2

end SelectedResults.MovingPieces
