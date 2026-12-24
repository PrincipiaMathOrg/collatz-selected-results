module

public import Mathlib

@[expose] public section

/-! The Diophantine approximation estimate used by Papers 04 and 08. -/
namespace SelectedResults
open Real

/-- Lagarias's estimate, restricted to 0 ≤ K ≤ S, S positive. -/
def LagariasInput : Prop :=
  ∀ S K : ℕ, 0 < S → K ≤ S →
    1 / (1200 * (S:ℝ) ^ (14.3:ℝ)) ≤ |logb 3 2 - (K:ℝ) / S|

/-- Converting a bound on the logarithm into a bound on the ratio. -/
private theorem ratio_gap {x r : ℝ} (hx : 0 < x) (hr : r ≤ 1/2)
    (hg : 2*r ≤ |log x|) : r ≤ |x-1| := by
  by_cases h : x < 1/2
  · linarith [neg_le_abs (x-1)]
  have lo : -(2*|x-1|) ≤ log x := by
    apply le_trans _ (one_sub_inv_le_log_of_pos hx)
    have aux : x⁻¹ ≤ 1+2*|x-1| := by
      rw [← one_div, div_le_iff₀ hx]
      nlinarith [neg_le_abs (x-1), abs_nonneg (x-1)]
    linarith
  have hi : log x ≤ 2*|x-1| := by
    linarith [log_le_sub_one_of_pos hx, le_abs_self (x-1), abs_nonneg (x-1)]
  linarith [abs_le.mpr ⟨lo,hi⟩]

/-- The polynomial loss in the logarithm of the gap between the powers. -/
theorem log_ratio_gap (hl : LagariasInput) (S K : ℕ) (hs : 0 < S) (hk : K ≤ S) :
    -(log 4800 + 15 * log S) ≤ log |(3:ℝ)^K / 2^S - 1| := by
  have s : (1:ℝ) ≤ S := by exact_mod_cast hs
  have l3 : (1:ℝ)/2 ≤ log 3 := by linarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<3 by norm_num)]
  have p3 : 0 < log 3 := by linarith
  let y := (3:ℝ)^K / 2^S
  have py : 0 < y := by unfold y; positivity
  have z : |log y| = |logb 3 2 - (K:ℝ)/S| * ((S:ℝ) * log 3) := by
    have eq : log y = -(logb 3 2 - (K:ℝ)/S) * ((S:ℝ)*log 3) := by
      unfold y logb
      rw [log_div (by positivity) (by positivity), log_pow, log_pow]
      field_simp
      ring
    rw [eq,abs_mul,abs_neg,abs_of_pos (show 0 < (S:ℝ)*log 3 by positivity)]
  have exp_le : (S:ℝ) ^ (14.3:ℝ) ≤ (S:ℝ)^15 := by
    simpa using rpow_le_rpow_of_exponent_le s (show (14.3:ℝ) ≤ ((15:ℕ):ℝ) by norm_num)
  have lg : 2*(1/(4800*(S:ℝ)^15)) ≤ |log y| := by
    rw [z]
    calc
      _ = (1/(1200*(S:ℝ)^15))*(1/2) := by ring
      _ ≤ _ := mul_le_mul
        (le_trans (one_div_le_one_div_of_le (by positivity)
          (mul_le_mul_of_nonneg_left exp_le (by norm_num : (0:ℝ) ≤ 1200))) (hl S K hs hk))
        (by nlinarith) (by norm_num) (abs_nonneg _)
  have small : 1/(4800*(S:ℝ)^15) ≤ 1/2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    linarith [one_le_pow₀ s (n:=15)]
  have lower := log_le_log (by positivity) (ratio_gap py small lg)
  rw [one_div,log_inv,log_mul (by norm_num) (by positivity), log_pow] at lower
  simpa [y] using lower

end SelectedResults
