import SelectedResults.Proofs.MovingPieces.FactorHeights
import SelectedResults.Proofs.MovingPieces.ThreeValleys
import SelectedResults.Proofs.Shared.LogGap

/-! Paper 04. From estimates for the residual gcd and the coefficient
heights to the two asymptotic inequalities in base two. -/
namespace SelectedResults.MovingPieces
open CollatzConjecture.ValleyOptimization CollatzConjecture.ValleyOptimization.Manuscript
open Real Filter

/-- The ambient range and growth conditions of Section 1. -/
structure Family (w : ℕ → Word) : Prop where
  valid : ∀ i, Valid (w i)
  contracts : ∀ i, Contracts (w i)
  range : ∀ i, K (w i) < S (w i) ∧ S (w i) < 2*K (w i)
  grows : Tendsto (fun i => S (w i)) atTop atTop

/-- The character reduction must supply common factors with at most r
terms in a nonzero reduced coefficient, and sublinear total loss. -/
def FactorEstimates (w : ℕ → Word) (r : ℕ) (test : Word → Prop := fun _ => True) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ i in atTop, FactorData (w i) r (δ * S (w i)) (test (w i))

private theorem logD (hl : LagariasInput) {w : Word} (hc : Contracts w) (hk : K w ≤ S w) :
    (S w:ℝ)*log 2 - (log 4800 + 15 * log (S w)) ≤ log (D w) := by
  have pos : (0:ℝ) < D w := by exact_mod_cast hc.pos
  have h : (3:ℝ)^K w + D w = 2^S w := by exact_mod_cast hc.balance
  have gap : |(3:ℝ)^K w / 2^S w - 1| = D w / (2:ℝ)^S w := by
    have e : (3:ℝ)^K w / 2^S w - 1 = -(D w / (2:ℝ)^S w) := by
      rw [← neg_div,sub_eq_iff_eq_add,div_add_one (by positivity)]
      congr 1
      linarith
    rw [e,abs_neg,abs_of_pos (by positivity)]
  have l := log_ratio_gap hl (S w) (K w) hc.S_pos hk
  rw [gap, log_div pos.ne' (by positivity),log_pow] at l
  linarith

private theorem small_loss {w : ℕ → Word} (hw : Family w) (δ : ℝ) (hd : 0 < δ) :
    ∀ᶠ i in atTop, log 4800 + 15 * log (S (w i)) ≤ δ * S (w i) := by
  have grow : Tendsto (fun i => (S (w i):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hw.grows
  filter_upwards [grow.eventually (isLittleO_log_id_atTop.def (show 0 < δ/30 by positivity)),
                  grow.eventually_ge_atTop (log 4800 / (δ/2))] with i a b
  rw [Real.norm_eq_abs,Real.norm_eq_abs,id_eq,abs_of_nonneg (Nat.cast_nonneg (S (w i)) : (0:ℝ) ≤ S (w i))] at a
  rw [div_le_iff₀ (by positivity : 0 < δ/2)] at b
  linarith [le_abs_self (log (S (w i)))]

theorem bounds_of_factors {w : ℕ → Word} (hw : Family w) (hl : LagariasInput)
    {r : ℕ} {test : Word → Prop} (hr : 0 < r) (factors : FactorEstimates w r test) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in atTop,
      logb 2 (G (w i)) ≤ (1 - 1/(r:ℝ)) * S (w i) + ε * S (w i) ∧
      (S (w i):ℝ)/r - ε * S (w i) ≤ logb 2 (root (w i)).den := by
  have l2 := log_pos (show (1:ℝ)<2 by norm_num)
  let δ := ε * log 2 / 2
  have hd : 0 < δ := by unfold δ; positivity
  filter_upwards [factors δ hd,small_loss hw δ hd] with i data loss
  have hc := hw.contracts i
  have d := logD hl hc (hw.range i).1.le
  have g := factor_bound hc hr data (Or.inl rfl)
  have q : ((root (w i)).den:ℝ) * G (w i) = D (w i) := by
    norm_cast
    rw [root_den hc]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have pg : 0 < G (w i) := Nat.gcd_pos_of_pos_left _ hc.pos
  rw [← q, log_mul (by positivity) (by positivity)] at d
  have pos := mul_nonneg hd.le (Nat.cast_nonneg (S (w i)))
  dsimp [δ] at loss g pos
  unfold logb
  rw [div_le_iff₀ l2,le_div_iff₀ l2,div_eq_mul_one_div (S (w i):ℝ)]
  constructor <;> linarith

end SelectedResults.MovingPieces
