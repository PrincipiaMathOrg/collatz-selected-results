import SelectedResults.Proofs.ReturnCoding.Reducible.LengthCutoff

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.ReturnIncidenceRhinCutoff`
-/

namespace CollatzConjecture
namespace ReturnIncidenceRhinCutoff

open ReturnIncidence ReturnIncidenceSize ReturnIncidenceHeights ReturnIncidenceEightRChain
  ReturnIncidenceEightReducible ReturnIncidenceReducibleCutoff

/-- `|e^y - 1| ≥ |y| / (1 + |y|)` for every real `y`. -/
theorem abs_exp_sub_one_ge (y : ℝ) : |y| / (1 + |y|) ≤ |Real.exp y - 1| := by
  rcases le_or_gt 0 y with hy | hy
  · have h1 := Real.add_one_le_exp y
    rw [abs_of_nonneg hy, abs_of_nonneg (by linarith)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  · have h1 := Real.add_one_le_exp (-y)
    have he : Real.exp y * Real.exp (-y) = 1 := by rw [← Real.exp_add]; simp
    have hpos := Real.exp_pos y
    have hlt : Real.exp y < 1 := by simpa using Real.exp_lt_exp.mpr hy
    rw [abs_of_neg hy, abs_of_neg (by linarith)]
    rw [div_le_iff₀ (by linarith)]
    nlinarith

/-- `3^K / 2^S = exp (-(S log 2 - K log 3))`. -/
theorem three_pow_div_eq_exp (S K : ℕ) :
    (3 : ℝ) ^ K / 2 ^ S = Real.exp (-((S : ℝ) * Real.log 2 - K * Real.log 3)) := by
  rw [neg_sub, Real.exp_sub, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
    Real.exp_log (by norm_num)]

theorem two_mul_shortcutStep_odd {y : ℕ} (h : y % 2 = 1) : 2 * shortcutStep y = 3 * y + 1 := by
  have hne : ¬ Even y := by rw [Nat.even_iff]; omega
  simp only [shortcutStep, hne, if_false]
  omega

theorem two_mul_shortcutStep_even {y : ℕ} (h : y % 2 = 0) : 2 * shortcutStep y = y := by
  have he : Even y := by rw [Nat.even_iff]; exact h
  simp only [shortcutStep, he, if_true]
  omega

/-- Odd-step bound: from `x ≤ y`, `(3y+1) x ≤ (3x+1) y`. -/
theorem odd_factor_le {x y : ℕ} (h : x ≤ y) : (3 * y + 1) * x ≤ (3 * x + 1) * y := by
  nlinarith

/-- The two telescoped product bounds along any orbit whose iterates stay `≥ x`. -/
theorem orbit_pow_bounds {x : ℕ} (hmin : ∀ t, x ≤ shortcutStep^[t] x) : ∀ n,
    2 ^ n * shortcutStep^[n] x * x ^ (J (bit x) n) ≤ (3 * x + 1) ^ (J (bit x) n) * x ∧
    3 ^ (J (bit x) n) * x ≤ 2 ^ n * shortcutStep^[n] x
  | 0 => by simp [J]
  | n + 1 => by
    obtain ⟨ih1, ih2⟩ := orbit_pow_bounds hmin n
    have hy := hmin n
    rw [Function.iterate_succ_apply']
    set y := shortcutStep^[n] x with hy_def
    set j := J (bit x) n with hj
    have hJ : J (bit x) (n + 1) = j + if bit x n then 1 else 0 := rfl
    rcases Nat.mod_two_eq_zero_or_one y with h0 | h1
    · have hb : bit x n = false := by simp [bit, ← hy_def, h0]
      rw [hJ, hb, ite_eq_right (by simp), add_zero]
      have e := two_mul_shortcutStep_even h0
      generalize shortcutStep y = s at e ⊢
      constructor
      · calc 2 ^ (n + 1) * s * x ^ j = 2 ^ n * (2 * s) * x ^ j := by ring
          _ = 2 ^ n * y * x ^ j := by rw [e]
          _ ≤ _ := ih1
      · calc 3 ^ j * x ≤ 2 ^ n * y := ih2
          _ = 2 ^ (n + 1) * s := by rw [← e]; ring
    · have hb : bit x n = true := by simp [bit, ← hy_def, h1]
      rw [hJ, hb, ite_eq_left rfl]
      have e := two_mul_shortcutStep_odd h1
      have hf := odd_factor_le hy
      generalize shortcutStep y = s at e ⊢
      constructor
      · calc 2 ^ (n + 1) * s * x ^ (j + 1)
            = ((3 * y + 1) * x) * (2 ^ n * x ^ j) := by rw [← e]; ring
          _ ≤ ((3 * x + 1) * y) * (2 ^ n * x ^ j) := Nat.mul_le_mul_right _ hf
          _ = (3 * x + 1) * (2 ^ n * y * x ^ j) := by ring
          _ ≤ (3 * x + 1) * ((3 * x + 1) ^ j * x) := Nat.mul_le_mul_left _ ih1
          _ = (3 * x + 1) ^ (j + 1) * x := by ring
      · calc 3 ^ (j + 1) * x = 3 * (3 ^ j * x) := by ring
          _ ≤ 3 * (2 ^ n * y) := Nat.mul_le_mul_left _ ih2
          _ ≤ 2 ^ n * (3 * y + 1) := by nlinarith [Nat.one_le_two_pow (n := n)]
          _ = 2 ^ (n + 1) * s := by rw [← e]; ring

/-- **Cycle bounds.** A shortcut cycle of length `S > 0` started at its minimum `x > 0`, with
`K` odd steps, has `3^K < 2^S` and `2^S x^K ≤ (3x+1)^K`. -/
theorem cycle_pow_bounds {x S : ℕ} (hS : 0 < S) (hx : 0 < x) (hcyc : shortcutStep^[S] x = x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) :
    3 ^ (word x S).count true < 2 ^ S ∧
      2 ^ S * x ^ (word x S).count true ≤ (3 * x + 1) ^ (word x S).count true := by
  obtain ⟨h1, h2⟩ := orbit_pow_bounds hmin S
  rw [hcyc, J_S] at h1 h2
  set K := (word x S).count true
  constructor
  · have hle : 3 ^ K ≤ 2 ^ S := Nat.le_of_mul_le_mul_right h2 hx
    refine lt_of_le_of_ne hle ?_
    intro h
    have h4 : (3 ^ K) % 2 = 1 := Nat.pow_mod 3 K 2 ▸ by simp
    have h5 : (2 ^ S) % 2 = 0 := by
      obtain ⟨T, rfl⟩ : ∃ T, S = T + 1 := ⟨S - 1, by omega⟩
      simp [pow_succ]
    omega
  · have : 2 ^ S * x ^ K * x ≤ (3 * x + 1) ^ K * x := by
      calc 2 ^ S * x ^ K * x = 2 ^ S * x * x ^ K := by ring
        _ ≤ _ := h1
    exact Nat.le_of_mul_le_mul_right this hx

/-- A floor approximation of `S log 2 / log 3`; `capB` verifies it is exact where used. -/
def k0 (S : ℕ) : ℕ := S * 6309297535 / 10 ^ 10

/-- `capB S`: `3^k0 < ... < 3^(k0+1)` straddles `2^S`, and `(3M+1)^k0 < 2^S M^k0` for `M = 583288`. -/
def capB (S : ℕ) : Bool :=
  decide (2 ^ S < 3 ^ (k0 S + 1)) && decide ((3 * 583288 + 1) ^ k0 S < 2 ^ S * 583288 ^ k0 S)

/-- `capB` for every `S` in `1, …, n`. -/
def allCap : ℕ → Bool
  | 0 => true
  | n + 1 => capB (n + 1) && allCap n

theorem allCap_spec : ∀ n, allCap n = true → ∀ S, 0 < S → S ≤ n → capB S = true
  | 0, _, S, h0, h1 => by omega
  | n + 1, h, S, h0, h1 => by
    simp only [allCap, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge S (n + 1) with hlt | hge
    · exact allCap_spec n h.2 S h0 (by omega)
    · rw [show S = n + 1 by omega]; exact h.1

set_option maxHeartbeats 0 in
theorem allCap_3514 : allCap 3514 = true := by decide +kernel

/-- The cap argument with `M`, `k` abstract. -/
theorem min_lt_of_cap {x S K k M : ℕ} (hx : 0 < x) (hM : 0 < M) (hK3 : 3 ^ K < 2 ^ S)
    (hpow : 2 ^ S * x ^ K ≤ (3 * x + 1) ^ K) (hk : 2 ^ S < 3 ^ (k + 1))
    (hcap : (3 * M + 1) ^ k < 2 ^ S * M ^ k) : x < M := by
  by_contra hxM
  rw [not_lt] at hxM
  have hKk : K ≤ k := by
    have : 3 ^ K < 3 ^ (k + 1) := lt_trans hK3 hk
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 3)).mp this
    omega
  have hf : (3 * x + 1) * M ≤ (3 * M + 1) * x := by nlinarith
  have hfK : ((3 * x + 1) * M) ^ K ≤ ((3 * M + 1) * x) ^ K := Nat.pow_le_pow_left hf K
  rw [mul_pow, mul_pow] at hfK
  have hxK : 0 < x ^ K := by positivity
  have h1 : 2 ^ S * M ^ K * x ^ K ≤ (3 * M + 1) ^ K * x ^ K := by
    calc 2 ^ S * M ^ K * x ^ K = (2 ^ S * x ^ K) * M ^ K := by ring
      _ ≤ (3 * x + 1) ^ K * M ^ K := Nat.mul_le_mul_right _ hpow
      _ ≤ _ := hfK
  have h2 : 2 ^ S * M ^ K ≤ (3 * M + 1) ^ K := Nat.le_of_mul_le_mul_right h1 hxK
  have h3 : M ^ (k - K) ≤ (3 * M + 1) ^ (k - K) := Nat.pow_le_pow_left (by omega) _
  have h4 : 2 ^ S * M ^ k ≤ (3 * M + 1) ^ k := by
    calc 2 ^ S * M ^ k = (2 ^ S * M ^ K) * M ^ (k - K) := by
          rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hKk]
      _ ≤ (3 * M + 1) ^ K * (3 * M + 1) ^ (k - K) := Nat.mul_le_mul h2 h3
      _ = (3 * M + 1) ^ k := by rw [← pow_add, Nat.add_sub_cancel' hKk]
  omega

/-- **Short cycles have small minima.** A shortcut cycle of length `0 < S < 3515` started at its
minimum `x` has `x < 583288` (no outside input: `3^K < 2^S` and `2^S x^K ≤ (3x+1)^K`, then the
kernel-checked table `allCap_3514`). -/
theorem cycle_min_lt_of_short {x S : ℕ} (hS : 0 < S) (hS' : S < 3515)
    (hcyc : shortcutStep^[S] x = x) (hmin : ∀ t, x ≤ shortcutStep^[t] x) : x < 583288 := by
  rcases Nat.eq_zero_or_pos x with h0 | hx
  · omega
  obtain ⟨hK3, hpow⟩ := cycle_pow_bounds hS hx hcyc hmin
  have hc := allCap_spec 3514 allCap_3514 S hS (by omega)
  simp only [capB, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact min_lt_of_cap hx (by norm_num) hK3 hpow hc.1 hc.2

/-- The shortcut step written with `% 2` (kernel-friendly); equal to `shortcutStep`. -/
def stepB (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem stepB_eq : stepB = shortcutStep := by
  funext n
  unfold stepB shortcutStep
  by_cases h : n % 2 = 0
  · have he : Even n := Nat.even_iff.mpr h
    rw [ite_eq_left h, ite_eq_left he]
  · have he : ¬ Even n := by rw [Nat.even_iff]; exact h
    rw [ite_eq_right h, ite_eq_right he]

/-- `dropsB x f y`: within `f` more steps from `y`, the orbit goes below `x`. -/
def dropsB (x : ℕ) : ℕ → ℕ → Bool
  | 0, y => decide (y < x)
  | f + 1, y => decide (y < x) || dropsB x f (stepB y)

theorem dropsB_spec (x : ℕ) : ∀ f y, dropsB x f y = true → ∃ t, shortcutStep^[t] y < x
  | 0, y, h => ⟨0, by simpa [dropsB] using h⟩
  | f + 1, y, h => by
    simp only [dropsB, Bool.or_eq_true, decide_eq_true_eq] at h
    rcases h with h | h
    · exact ⟨0, h⟩
    · obtain ⟨t, ht⟩ := dropsB_spec x f (stepB y) h
      refine ⟨t + 1, ?_⟩
      rw [Function.iterate_succ_apply]
      rw [stepB_eq] at ht
      exact ht

/-- Every `x` in `[lo, lo + n)` drops below itself within `201` steps. -/
def allDrop (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => dropsB (lo + n) 200 (stepB (lo + n)) && allDrop lo n

theorem allDrop_spec (lo : ℕ) : ∀ n, allDrop lo n = true → ∀ i, i < n →
    dropsB (lo + i) 200 (stepB (lo + i)) = true
  | 0, _, i, hi => by omega
  | n + 1, h, i, hi => by
    simp only [allDrop, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge i n with hlt | hge
    · exact allDrop_spec lo n h.2 i hlt
    · rw [show i = n by omega]; exact h.1
set_option maxHeartbeats 0 in
theorem allDrop_c0 : allDrop 7 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c1 : allDrop 50007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c2 : allDrop 100007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c3 : allDrop 150007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c4 : allDrop 200007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c5 : allDrop 250007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c6 : allDrop 300007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c7 : allDrop 350007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c8 : allDrop 400007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c9 : allDrop 450007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c10 : allDrop 500007 50000 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem allDrop_c11 : allDrop 550007 33281 = true := by decide +kernel

theorem drop_of_chunk {lo n x : ℕ} (h : allDrop lo n = true) (h1 : lo ≤ x) (h2 : x < lo + n) :
    dropsB x 200 (stepB x) = true := by
  have := allDrop_spec lo n h (x - lo) (by omega)
  rwa [show lo + (x - lo) = x by omega] at this

/-- Every `7 ≤ x < 583288` is not the minimum of its orbit. -/
theorem not_min_of_small {x : ℕ} (h7 : 7 ≤ x) (hx : x < 583288)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) : False := by
  have key : dropsB x 200 (stepB x) = true := by
    obtain ⟨i, hi⟩ : ∃ i, i = (x - 7) / 50000 := ⟨_, rfl⟩
    have h1 : 7 + 50000 * i ≤ x := by omega
    have h2 : x < 7 + 50000 * i + 50000 := by omega
    have h3 : i < 12 := by omega
    interval_cases i
    · exact drop_of_chunk allDrop_c0 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c1 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c2 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c3 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c4 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c5 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c6 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c7 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c8 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c9 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c10 (by omega) (by omega)
    · exact drop_of_chunk allDrop_c11 (by omega) (by omega)
  obtain ⟨t, ht⟩ := dropsB_spec x 200 _ key
  have := hmin (t + 1)
  rw [Function.iterate_succ_apply] at this
  rw [stepB_eq] at ht
  omega

/-- **No short cycle above `7`:** no shortcut cycle of length `0 < S < 3515` started at its
minimum `x ≥ 7`. -/
def ShortCycleCheckSmall : Prop :=
  ∀ x S : ℕ, 0 < S → S < 3515 → shortcutStep^[S] x = x →
    (∀ t, x ≤ shortcutStep^[t] x) → 7 ≤ x → False

/-- `ShortCycleCheckSmall` holds (kernel-checked, no outside input). -/
theorem shortCycleCheckSmall : ShortCycleCheckSmall := by
  intro x S hS hS' hcyc hmin h7
  exact not_min_of_small h7 (cycle_min_lt_of_short hS hS' hcyc hmin) hmin

end ReturnIncidenceRhinCutoff
end CollatzConjecture
