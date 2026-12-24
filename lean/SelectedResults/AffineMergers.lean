import SelectedResults.Proofs.AffineMergers.Simultaneous
import SelectedResults.Proofs.AffineMergers.SharpBound

/-!
# Paper 06: mergers on a whole residue class

`T` is the shortcut map on the integers. The inequality is the first bound of
the main theorem, `s ≤ (17/2) g + 4 log₂ (1 + |c|/3^g)`, cleared of logarithms.
The two logarithmic bounds hold for a single meeting time and residue class.
-/

namespace SelectedResults.AffineMergers
open CollatzConjecture.DeterministicAffineMerger AffineMergerLength

/-- `x` and `3^g x + c` meet after `s` steps on a class modulo `2^s`. -/
theorem merger_on_residue_class (g : ℕ) (c : ℤ) : ∃ s : ℕ,
    (2:ℤ)^(2*s) * 3^(8*g) ≤ 2^(17*g) * (3^g + |c|)^8 ∧
    ∃ r : ℤ, ∀ q : ℤ, T^[s] (3^g*(r + 2^s*q) + c) = T^[s] (r + 2^s*q) :=
  bounded_merger g c

private theorem normalize {g s : ℕ} {c : ℤ} (r : ℤ)
    (hr : ∀ q : ℤ, T^[s] (3^g*(r + 2^s*q) + c) = T^[s] (r + 2^s*q)) :
    ∀ x : ℤ, x ≡ r % 2^s [ZMOD 2^s] → T^[s] x = T^[s] (3^g*x+c) := by
  intro x hx
  change x % 2^s = r % 2^s % 2^s at hx
  rw [Int.emod_emod] at hx
  have e : x = r + 2^s * (x / 2^s - r / 2^s) := by
    have a := Int.emod_add_mul_ediv x (2^s)
    have b := Int.emod_add_mul_ediv r (2^s)
    rw [mul_sub]
    omega
  exact e.symm ▸ (hr (x / 2^s - r / 2^s)).symm

/-- The first logarithmic estimate with the canonical representative of the class. -/
theorem first_bound (g : ℕ) (c : ℤ) :
    ∃ s : ℕ, ∃ r : ℤ, 0 ≤ r ∧ r < 2^s ∧
      (s:ℝ) ≤ (17/2:ℝ)*g + 4*Real.logb 2 (1+|(c:ℝ)|/3^g) ∧
      ∀ x : ℤ, x ≡ r [ZMOD 2^s] → T^[s] x = T^[s] (3^g*x+c) := by
  obtain ⟨s,hs,r,hr⟩ := AffineMergers.merger_on_residue_class g c
  have pos : (0:ℤ) < 2^s := by positivity
  refine ⟨s, r % 2^s, Int.emod_nonneg _ pos.ne', Int.emod_lt_of_pos _ pos, ?_, ?_⟩
  · have h : (2:ℝ)^(2*s)*3^(8*g) ≤ 2^(17*g)*(3^g+|(c:ℝ)|)^8 := by exact_mod_cast hs
    have hlog := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) (by positivity) h
    rw [Real.logb_mul (by positivity) (by positivity),
        Real.logb_mul (by positivity) (by positivity),
        Real.logb_pow, Real.logb_pow, Real.logb_pow, Real.logb_pow,
        Real.logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    rw [show 1+|(c:ℝ)|/3^g = (3^g+|(c:ℝ)|)/3^g by
          field_simp,
        Real.logb_div (by positivity) (by positivity), Real.logb_pow]
    linarith
  · exact normalize r hr

/-- Both bounds hold for the same class and the same meeting time. -/
theorem both_bounds (g : ℕ) (c : ℤ) :
    ∃ s : ℕ, ∃ r : ℤ, 0 ≤ r ∧ r < 2^s ∧
      (s:ℝ) ≤ (17/2:ℝ)*g + 4*Real.logb 2 (1+|(c:ℝ)|/3^g) ∧
      (s:ℝ) ≤ 5*g + (5/2:ℝ)*Real.logb 2 (max 3 (1+|(c:ℝ)|/3^g)) + 3 ∧
      ∀ x : ℤ, x ≡ r [ZMOD 2^s] → T^[s] x = T^[s] (3^g*x+c) := by
  obtain ⟨s,r,hr,hs,first,equal⟩ := first_bound g c
  obtain ⟨t,steps,second⟩ := sharp_steps g c
  rcases le_total s t with h|h
  · exact ⟨s,r,hr,hs,first,(Nat.cast_le.mpr h).trans second,equal⟩
  obtain ⟨z,hz⟩ := CollatzConjecture.DeterministicAffineMerger.lift steps
  have ht : (0:ℤ) < 2^t := by positivity
  exact ⟨t,z % 2^t,Int.emod_nonneg _ ht.ne',Int.emod_lt_of_pos _ ht,
    (Nat.cast_le.mpr h).trans first,second,normalize z hz⟩

/-- The simultaneous corollary, with prescribed low bits b mod 2^j.
Each pair has the form a*x + b' and 3^g*a*x + d for a positive odd a. -/
theorem simultaneous_mergers (pairs : List AffinePair) (j : ℕ) (b : ℤ) :
    ∃ s : ℕ, j ≤ s ∧ ∃ r : ℤ, r ≡ b [ZMOD 2^j] ∧
      ∀ p ∈ pairs, ∀ q : ℤ, p.agree s (r+2^s*q) :=
  merge_list pairs j b

end SelectedResults.AffineMergers
