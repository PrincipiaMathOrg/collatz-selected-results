import SelectedResults.Proofs.AffineRank.HartCriterion.Base

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionOddGaps`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

theorem pow_le_pow_mul_exp {u : ℝ} (hu : 0 ≤ u) (k : ℕ) (hk : 1 ≤ k) :
    u ^ k ≤ (k : ℝ) ^ k * Real.exp u := by
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have h1 : u / (k : ℝ) ≤ Real.exp (u / (k : ℝ)) := by
    have := Real.add_one_le_exp (u / (k : ℝ))
    linarith
  have h2 : (u / (k : ℝ)) ^ k ≤ (Real.exp (u / (k : ℝ))) ^ k :=
    pow_le_pow_left₀ (div_nonneg hu hkpos.le) h1 k
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hkpos.ne', div_pow] at h2
  rw [mul_comm]
  exact (div_le_iff₀ (pow_pos hkpos k)).mp h2

theorem log_pow_le_mul_self {X : ℕ} (hX : 1 ≤ X) (N : ℕ) (hN : 1 ≤ N) :
    (Real.log (X : ℝ)) ^ N ≤ (N : ℝ) ^ N * (X : ℝ) := by
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by linarith
  have h := pow_le_pow_mul_exp (Real.log_nonneg hX1) N hN
  rwa [Real.exp_log hXpos] at h

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have := Real.add_one_le_exp (Real.log 2)
  rw [Real.exp_log (by norm_num)] at this
  linarith

theorem half_le_log_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.add_one_le_exp (Real.log (2⁻¹ : ℝ))
  rw [Real.exp_log (by norm_num), Real.log_inv] at this
  linarith

theorem log_le_twenty_mul_n {X : ℕ} (hX : 1 ≤ X) :
    Real.log (X : ℝ) ≤ 20 * ((Nat.log 2 X / 20 + 1 : ℕ) : ℝ) := by
  have hlt : X < 2 ^ (Nat.log 2 X + 1) := Nat.lt_pow_succ_log_self (by decide) X
  have hle_exp : Nat.log 2 X + 1 ≤ 20 * (Nat.log 2 X / 20 + 1) := by omega
  have hle_pow : X ≤ 2 ^ (20 * (Nat.log 2 X / 20 + 1)) :=
    hlt.le.trans (Nat.pow_le_pow_right (by norm_num) hle_exp)
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
  have hleR : (X : ℝ) ≤ ((2 ^ (20 * (Nat.log 2 X / 20 + 1)) : ℕ) : ℝ) := by exact_mod_cast hle_pow
  have hlog := Real.log_le_log hXpos hleR
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at hlog
  push_cast at hlog ⊢
  have hnn : (0 : ℝ) ≤ 20 * ((Nat.log 2 X / 20 : ℕ) + 1 : ℝ) := by positivity
  calc Real.log (X : ℝ)
      ≤ 20 * ((Nat.log 2 X / 20 : ℕ) + 1 : ℝ) * Real.log 2 := hlog
    _ ≤ 20 * ((Nat.log 2 X / 20 : ℕ) + 1 : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left log_two_le_one hnn
    _ = 20 * ((Nat.log 2 X / 20 : ℕ) + 1 : ℝ) := mul_one _

theorem exp_tail_mul_pow_le (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ((n + 1 : ℕ) : ℝ) ^ A * (16 / 27 : ℝ) ^ n ≤ C := by
  cases A with
  | zero =>
    refine ⟨1, by norm_num, fun n => ?_⟩
    simp only [pow_zero, one_mul]
    exact pow_le_one₀ (by norm_num) (by norm_num)
  | succ A =>
    let k := A + 1
    let c := Real.log (27 / 16 : ℝ)
    have hc : 0 < c := Real.log_pos (by norm_num)
    refine ⟨(27 / 16 : ℝ) * ((k : ℝ) / c) ^ k, by positivity, fun n => ?_⟩
    have hu : 0 ≤ c * ((n + 1 : ℕ) : ℝ) := by positivity
    have h := pow_le_pow_mul_exp hu k (by omega)
    rw [mul_pow] at h
    have hexp : Real.exp (c * ((n + 1 : ℕ) : ℝ)) = (27 / 16 : ℝ) * (27 / 16 : ℝ) ^ n := by
      rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num), pow_succ']
    rw [hexp] at h
    have hmul : (16 / 27 : ℝ) ^ n * (27 / 16 : ℝ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    have h1 : c ^ k * (((n + 1 : ℕ) : ℝ) ^ k * (16 / 27 : ℝ) ^ n) ≤
        (k : ℝ) ^ k * (27 / 16 : ℝ) := by
      calc c ^ k * (((n + 1 : ℕ) : ℝ) ^ k * (16 / 27 : ℝ) ^ n)
          = (c ^ k * ((n + 1 : ℕ) : ℝ) ^ k) * (16 / 27 : ℝ) ^ n := by ring
        _ ≤ ((k : ℝ) ^ k * ((27 / 16 : ℝ) * (27 / 16 : ℝ) ^ n)) * (16 / 27 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_right h (by positivity)
        _ = (k : ℝ) ^ k * (27 / 16 : ℝ) * ((16 / 27 : ℝ) ^ n * (27 / 16 : ℝ) ^ n) := by ring
        _ = (k : ℝ) ^ k * (27 / 16 : ℝ) := by rw [hmul, mul_one]
    have hck : 0 < c ^ k := pow_pos hc k
    have h2 : ((n + 1 : ℕ) : ℝ) ^ k * (16 / 27 : ℝ) ^ n ≤
        (k : ℝ) ^ k * (27 / 16 : ℝ) / c ^ k := (le_div_iff₀' hck).mpr h1
    calc ((n + 1 : ℕ) : ℝ) ^ k * (16 / 27 : ℝ) ^ n
        ≤ (k : ℝ) ^ k * (27 / 16 : ℝ) / c ^ k := h2
      _ = (27 / 16 : ℝ) * ((k : ℝ) / c) ^ k := by rw [div_pow]; ring

theorem pow_four_n_mul_log_pow_le (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      ((2 ^ (4 * (Nat.log 2 X / 20)) : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ A ≤ C * (X : ℝ) := by
  cases A with
  | zero =>
    refine ⟨1, by norm_num, fun X hX => ?_⟩
    simp only [pow_zero, mul_one, one_mul]
    have hle : 2 ^ (4 * (Nat.log 2 X / 20)) ≤ X := by
      calc 2 ^ (4 * (Nat.log 2 X / 20))
          ≤ 2 ^ (Nat.log 2 X) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    exact_mod_cast hle
  | succ A =>
    let k := A + 1
    refine ⟨((5 * k : ℕ) : ℝ) ^ k, by positivity, fun X hX => ?_⟩
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
    have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
    have hpow20 : 2 ^ (20 * (Nat.log 2 X / 20)) ≤ X := by
      calc 2 ^ (20 * (Nat.log 2 X / 20))
          ≤ 2 ^ (Nat.log 2 X) := Nat.pow_le_pow_right (by norm_num) (by omega)
        _ ≤ X := Nat.pow_log_le_self 2 (by omega)
    have hpow20R : ((2 ^ (4 * (Nat.log 2 X / 20)) : ℕ) : ℝ) ^ 5 ≤ (X : ℝ) := by
      have : (2 ^ (4 * (Nat.log 2 X / 20))) ^ 5 = 2 ^ (20 * (Nat.log 2 X / 20)) := by
        rw [← pow_mul]
        congr 1
        omega
      exact_mod_cast (this.symm ▸ hpow20)
    have hlog5 := log_pow_le_mul_self hX (5 * k) (by omega)
    have hX25 : (X : ℝ) * (X : ℝ) ≤ (X : ℝ) ^ 5 := by
      have h1 : (X : ℝ) ^ 2 ≤ (X : ℝ) ^ 5 := pow_le_pow_right₀ hX1 (by norm_num)
      linarith [sq (X : ℝ)]
    have h5 : (((2 ^ (4 * (Nat.log 2 X / 20)) : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ k) ^ 5 ≤
        (((5 * k : ℕ) : ℝ) ^ k * (X : ℝ)) ^ 5 := by
      rw [mul_pow, ← pow_mul, show k * 5 = 5 * k by omega, mul_pow, ← pow_mul,
        show k * 5 = 5 * k by omega]
      calc ((2 ^ (4 * (Nat.log 2 X / 20)) : ℕ) : ℝ) ^ 5 * (Real.log (X : ℝ)) ^ (5 * k)
          ≤ (X : ℝ) * (((5 * k : ℕ) : ℝ) ^ (5 * k) * (X : ℝ)) :=
            mul_le_mul hpow20R hlog5 (by positivity) (by positivity)
        _ = ((5 * k : ℕ) : ℝ) ^ (5 * k) * ((X : ℝ) * (X : ℝ)) := by ring
        _ ≤ ((5 * k : ℕ) : ℝ) ^ (5 * k) * (X : ℝ) ^ 5 :=
            mul_le_mul_of_nonneg_left hX25 (by positivity)
    exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (by positivity) h5

theorem sqrt_mul_log_pow_le (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      ((Nat.sqrt X : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (A + 1) ≤ C * (X : ℝ) := by
  let k := A + 1
  refine ⟨((2 * k : ℕ) : ℝ) ^ k, by positivity, fun X hX => ?_⟩
  have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX
  have hlog_nn : 0 ≤ Real.log (X : ℝ) := Real.log_nonneg hX1
  have hsq : ((Nat.sqrt X : ℕ) : ℝ) ^ 2 ≤ (X : ℝ) := by
    have : Nat.sqrt X * Nat.sqrt X ≤ X := Nat.sqrt_le X
    have hR : ((Nat.sqrt X : ℕ) : ℝ) * ((Nat.sqrt X : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast this
    rwa [sq]
  have hlog2 := log_pow_le_mul_self hX (2 * k) (by omega)
  have h2 : (((Nat.sqrt X : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ k) ^ 2 ≤
      (((2 * k : ℕ) : ℝ) ^ k * (X : ℝ)) ^ 2 := by
    rw [mul_pow, ← pow_mul, show k * 2 = 2 * k by omega, mul_pow, ← pow_mul,
      show k * 2 = 2 * k by omega]
    calc ((Nat.sqrt X : ℕ) : ℝ) ^ 2 * (Real.log (X : ℝ)) ^ (2 * k)
        ≤ (X : ℝ) * (((2 * k : ℕ) : ℝ) ^ (2 * k) * (X : ℝ)) :=
          mul_le_mul hsq hlog2 (by positivity) (by positivity)
      _ = ((2 * k : ℕ) : ℝ) ^ (2 * k) * (X : ℝ) ^ 2 := by ring
  exact le_of_pow_le_pow_left₀ (by norm_num : 2 ≠ 0) (by positivity) h2

theorem geom_half_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, ((1 / 2 : ℝ) ^ j) ≤ 2 := by
  have heq : ∀ k : ℕ, ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) = 2 - 2 * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih, pow_succ']
      ring
  rw [heq m]
  have : (0 : ℝ) ≤ 2 * (1 / 2 : ℝ) ^ m := by positivity
  linarith

/-- The first `m` shortcut-step parities of `x`. -/
def parityVec (m x : ℕ) : Fin m → Bool :=
  fun i => decide (shortcutStep^[i.val] x % 2 = 1)

theorem shortcutSlope_odd (k n : ℕ) : shortcutSlope k n % 2 = 1 := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [shortcutSlope]
    have h1 : (if Even n then 1 else 3) % 2 = 1 := by split_ifs <;> decide
    have h2 := ih (shortcutStep n)
    rw [Nat.mul_mod, h1, h2]

theorem shortcutStep_iter_add_pow_mod_two {m i r t : ℕ} (hi : i < m) :
    shortcutStep^[i] (r + 2 ^ m * t) % 2 = shortcutStep^[i] r % 2 := by
  have hm : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by
    rw [← pow_add, Nat.add_sub_of_le hi.le]
  rw [hm, Nat.mul_assoc, shortcutIterate_add_pow]
  have hdvd : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
  obtain ⟨u, hu⟩ := hdvd
  rw [hu, show shortcutSlope i r * (2 * u * t) = 2 * (shortcutSlope i r * u * t) by ring]
  omega

theorem parityVec_add_pow (m r t : ℕ) : parityVec m (r + 2 ^ m * t) = parityVec m r := by
  funext i
  simp only [parityVec, shortcutStep_iter_add_pow_mod_two i.isLt]

theorem parityVec_mod (m x : ℕ) : parityVec m (x % 2 ^ m) = parityVec m x := by
  have h := parityVec_add_pow m (x % 2 ^ m) (x / 2 ^ m)
  rw [Nat.mod_add_div] at h
  exact h.symm

theorem eq_of_lt_two_of_add_mod_two {s ta tb : ℕ} (ha : ta < 2) (hb : tb < 2)
    (h : (s % 2 + ta % 2) % 2 = (s % 2 + tb % 2) % 2) : ta = tb := by
  omega

theorem one_le_of_mod_two_eq_one {n : ℕ} (h : n % 2 = 1) : 1 ≤ n := by
  cases n with
  | zero => simp at h
  | succ _ => exact Nat.succ_le_succ (Nat.zero_le _)

theorem parityVec_inj_lt (m : ℕ) :
    ∀ {a b : ℕ}, a < 2 ^ m → b < 2 ^ m → parityVec m a = parityVec m b → a = b := by
  induction m with
  | zero =>
    intro a b ha hb _
    simp at ha hb
    omega
  | succ m ih =>
    intro a b ha hb heq
    have hprev : parityVec m a = parityVec m b := by
      funext i
      have hi := congrFun heq i.castSucc
      simpa [parityVec] using hi
    have hmod_eq : a % 2 ^ m = b % 2 ^ m := by
      apply ih (Nat.mod_lt a (by positivity)) (Nat.mod_lt b (by positivity))
      rw [parityVec_mod, parityVec_mod, hprev]
    set r := a % 2 ^ m
    set ta := a / 2 ^ m
    set tb := b / 2 ^ m
    have ha_rep : a = r + 2 ^ m * ta := (Nat.mod_add_div a (2 ^ m)).symm
    have hb_rep : b = r + 2 ^ m * tb := by rw [hmod_eq]; exact (Nat.mod_add_div b (2 ^ m)).symm
    have hta : ta < 2 := by
      rw [pow_succ] at ha
      exact Nat.div_lt_of_lt_mul (by linarith)
    have htb : tb < 2 := by
      rw [pow_succ] at hb
      exact Nat.div_lt_of_lt_mul (by linarith)
    have hlast : shortcutStep^[m] a % 2 = shortcutStep^[m] b % 2 := by
      have h := congrFun heq (Fin.last m)
      simp only [parityVec, Fin.val_last] at h
      by_cases h1 : shortcutStep^[m] a % 2 = 1
      · simp [h1] at h
        omega
      · simp [h1] at h
        omega
    rw [ha_rep, hb_rep, shortcutIterate_add_pow, shortcutIterate_add_pow] at hlast
    have hodd := shortcutSlope_odd m r
    have hmod_a : (shortcutSlope m r * ta) % 2 = ta % 2 := by
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    have hmod_b : (shortcutSlope m r * tb) % 2 = tb % 2 := by
      rw [Nat.mul_mod, hodd, one_mul, Nat.mod_mod]
    have hl : (shortcutStep^[m] r + shortcutSlope m r * ta) % 2 =
        (shortcutStep^[m] r % 2 + ta % 2) % 2 := by
      rw [Nat.add_mod, hmod_a]
    have hr : (shortcutStep^[m] r + shortcutSlope m r * tb) % 2 =
        (shortcutStep^[m] r % 2 + tb % 2) % 2 := by
      rw [Nat.add_mod, hmod_b]
    rw [hl, hr] at hlast
    have hteq : ta = tb := eq_of_lt_two_of_add_mod_two hta htb hlast
    rw [ha_rep, hb_rep, hteq]

theorem twoVal_spec {n : ℕ} (hn : 0 < n) :
    2 ^ AffineForm.twoVal n ∣ n ∧ (n / 2 ^ AffineForm.twoVal n) % 2 = 1 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n % 2 = 0
    · have hhalf : 0 < n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨hdvd, hodd⟩ := ih (n / 2) hlt hhalf
      rw [AffineForm.twoVal_of_even hn he, pow_succ]
      constructor
      · obtain ⟨k, hk⟩ := hdvd
        refine ⟨k, ?_⟩
        have hn2 : n = 2 * (n / 2) := by omega
        calc n = 2 * (n / 2) := hn2
          _ = 2 * (2 ^ AffineForm.twoVal (n / 2) * k) := congrArg (2 * ·) hk
          _ = 2 ^ AffineForm.twoVal (n / 2) * 2 * k := by ring
      · rw [mul_comm, ← Nat.div_div_eq_div_mul]
        exact hodd
    · have hodd : n % 2 = 1 := by omega
      rw [AffineForm.twoVal_pos_odd hodd, pow_zero, Nat.div_one]
      exact ⟨one_dvd n, hodd⟩

theorem twoVal_unique {n g y : ℕ} (hy : y % 2 = 1) (h : n = 2 ^ g * y) :
    AffineForm.twoVal n = g ∧ n / 2 ^ g = y := by
  induction g generalizing n with
  | zero =>
    simp only [pow_zero, one_mul, Nat.div_one] at h ⊢
    subst h
    exact ⟨AffineForm.twoVal_pos_odd hy, rfl⟩
  | succ g ih =>
    have hypos : 0 < y := by omega
    have hnpos : 0 < n := by rw [h]; positivity
    have hne : n % 2 = 0 := by rw [h, pow_succ', mul_assoc]; omega
    have hdiv : n / 2 = 2 ^ g * y := by
      rw [h, pow_succ', mul_assoc, Nat.mul_div_right _ (by norm_num)]
    obtain ⟨hv, hq⟩ := ih hdiv
    constructor
    · rw [AffineForm.twoVal_of_even hnpos hne, hv]
    · rw [h, Nat.mul_div_right _ (by positivity)]

/-- Number of shortcut steps from an odd integer `x` to the next odd integer (`v₂(3x + 1)`). -/
def oddGap (x : ℕ) : ℕ :=
  AffineForm.twoVal (3 * x + 1)

/-- The next odd integer reached from an odd integer `x` under `shortcutStep`. -/
def oddStep (x : ℕ) : ℕ :=
  (3 * x + 1) / 2 ^ oddGap x

theorem oddGap_pos {x : ℕ} (hx : x % 2 = 1) : 1 ≤ oddGap x := by
  unfold oddGap
  rw [AffineForm.twoVal_of_even (by omega) (by omega)]
  omega

theorem two_pow_oddGap_mul_oddStep {x : ℕ} (hx : x % 2 = 1) :
    2 ^ oddGap x * oddStep x = 3 * x + 1 := by
  unfold oddStep oddGap
  exact Nat.mul_div_cancel' (twoVal_spec (by omega : 0 < 3 * x + 1)).1

theorem oddStep_odd {x : ℕ} (hx : x % 2 = 1) : oddStep x % 2 = 1 := by
  unfold oddStep oddGap
  exact (twoVal_spec (by omega : 0 < 3 * x + 1)).2

theorem oddStep_iter_odd {x : ℕ} (hx : x % 2 = 1) (n : ℕ) : oddStep^[n] x % 2 = 1 := by
  induction n with
  | zero => simpa using hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact oddStep_odd ih

theorem oddGaps_shortcutStep_of_even {m : ℕ} (hm : m % 2 = 0) : shortcutStep m = m / 2 := by
  unfold shortcutStep
  rw [ite_eq_left (Nat.even_iff.mpr hm)]

theorem oddGaps_shortcutStep_of_odd {m : ℕ} (hm : m % 2 = 1) : shortcutStep m = (3 * m + 1) / 2 := by
  unfold shortcutStep
  rw [ite_eq_right (by rw [Nat.even_iff]; omega)]

theorem shortcutStep_iter_of_odd_le {x : ℕ} (hx : x % 2 = 1) :
    ∀ k : ℕ, 1 ≤ k → k ≤ oddGap x → shortcutStep^[k] x = (3 * x + 1) / 2 ^ k := by
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      change shortcutStep^[1] x = (3 * x + 1) / 2 ^ 1
      simp only [Function.iterate_one, pow_one]
      exact oddGaps_shortcutStep_of_odd hx
    | succ m =>
      have hm1 : 1 ≤ m + 1 := by omega
      have hm2 : m + 1 ≤ oddGap x := by omega
      have hprev := ih hm1 hm2
      rw [Function.iterate_succ_apply', hprev]
      have hfac : 2 ^ (m + 1) * 2 ^ (oddGap x - (m + 1)) = 2 ^ oddGap x := by
        rw [← pow_add, Nat.add_sub_of_le hm2]
      have heq : (3 * x + 1) / 2 ^ (m + 1) = 2 ^ (oddGap x - (m + 1)) * oddStep x := by
        rw [← two_pow_oddGap_mul_oddStep hx, ← hfac, mul_assoc,
          Nat.mul_div_right _ (by positivity)]
      have heven : ((3 * x + 1) / 2 ^ (m + 1)) % 2 = 0 := by
        rw [heq]
        have hpos : 1 ≤ oddGap x - (m + 1) := by omega
        have hdvd : 2 ∣ 2 ^ (oddGap x - (m + 1)) := dvd_pow_self 2 (by omega)
        obtain ⟨u, hu⟩ := hdvd
        rw [hu, mul_assoc]
        omega
      rw [oddGaps_shortcutStep_of_even heven, Nat.div_div_eq_div_mul, ← pow_succ]

theorem shortcutStep_iter_of_odd_lt_even {x : ℕ} (hx : x % 2 = 1) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k < oddGap x) : (shortcutStep^[k] x) % 2 = 0 := by
  rw [shortcutStep_iter_of_odd_le hx k hk1 hk2.le]
  have hfac : 2 ^ k * 2 ^ (oddGap x - k) = 2 ^ oddGap x := by
    rw [← pow_add, Nat.add_sub_of_le hk2.le]
  have heq : (3 * x + 1) / 2 ^ k = 2 ^ (oddGap x - k) * oddStep x := by
    rw [← two_pow_oddGap_mul_oddStep hx, ← hfac, mul_assoc,
      Nat.mul_div_right _ (by positivity)]
  rw [heq]
  have hdvd : 2 ∣ 2 ^ (oddGap x - k) := dvd_pow_self 2 (by omega)
  obtain ⟨u, hu⟩ := hdvd
  rw [hu, mul_assoc]
  omega

theorem shortcutStep_iter_oddGap {x : ℕ} (hx : x % 2 = 1) :
    shortcutStep^[oddGap x] x = oddStep x := by
  rw [shortcutStep_iter_of_odd_le hx (oddGap x) (oddGap_pos hx) le_rfl]
  rfl

theorem oddGap_oddStep_unique {x g y : ℕ} (hg : 1 ≤ g) (hy : y % 2 = 1)
    (h : 3 * x + 1 = 2 ^ g * y) :
    x % 2 = 1 ∧ oddGap x = g ∧ oddStep x = y := by
  have hdvd : 2 ∣ 2 ^ g := dvd_pow_self 2 (by omega)
  obtain ⟨u, hu⟩ := hdvd
  have hxodd : x % 2 = 1 := by rw [hu, mul_assoc] at h; omega
  obtain ⟨hv, hq⟩ := twoVal_unique hy h
  exact ⟨hxodd, hv, by unfold oddStep oddGap; rw [hv]; exact hq⟩

/-- Reverse-order `n`-step gap word of an odd integer `x`:
`oddWord n x 0` is the last forward gap and `oddWord n x (n - 1)` is the first. -/
def oddWord (n x : ℕ) : Fin n → ℕ :=
  fun i => oddGap (oddStep^[n - 1 - i.val] x)

theorem oddWord_succ_cons (n x : ℕ) :
    oddWord (n + 1) x = Fin.cons (oddGap (oddStep^[n] x)) (oddWord n x) := by
  funext i
  refine Fin.cases ?_ ?_ i
  · simp [oddWord]
  · intro j
    simp only [oddWord, Fin.cons_succ, Fin.val_succ]
    congr 2
    omega

theorem oddWord_succ_snoc (n x : ℕ) :
    oddWord (n + 1) x = Fin.snoc (oddWord n (oddStep x)) (oddGap x) := by
  funext i
  refine Fin.lastCases ?_ ?_ i
  · simp [oddWord]
  · intro j
    simp only [oddWord, Fin.snoc_castSucc, Fin.val_castSucc]
    have hidx : n + 1 - 1 - j.val = (n - 1 - j.val) + 1 := by omega
    rw [hidx, Function.iterate_succ_apply]

theorem gapSum_cons {n : ℕ} (g : ℕ) (w : Fin n → ℕ) :
    gapSum (Fin.cons g w) = g + gapSum w := by
  unfold gapSum
  rw [Fin.sum_univ_succ]
  simp

theorem gapSum_snoc {n : ℕ} (w : Fin n → ℕ) (g : ℕ) :
    gapSum (Fin.snoc w g) = gapSum w + g := by
  unfold gapSum
  rw [Fin.sum_univ_castSucc]
  simp

theorem oddGaps_gapPrefix_zero {n : ℕ} (w : Fin n → ℕ) : gapPrefix w 0 = 0 := by
  unfold gapPrefix
  simp

theorem gapPrefix_eq_gapSum {n : ℕ} (w : Fin n → ℕ) : gapPrefix w n = gapSum w := by
  unfold gapPrefix gapSum
  congr 1
  ext i
  simp

theorem gapPrefix_cons_succ {n : ℕ} (g : ℕ) (w : Fin n → ℕ) (i : ℕ) :
    gapPrefix (Fin.cons g w) (i + 1) = g + gapPrefix w i := by
  unfold gapPrefix
  rw [Finset.sum_filter, Fin.sum_univ_succ]
  simp only [Fin.val_zero, Nat.zero_lt_succ, ↓reduceIte, Fin.cons_zero,
    Fin.val_succ, Nat.add_lt_add_iff_right, Fin.cons_succ]
  rw [← Finset.sum_filter]

theorem gapPrefix_snoc_of_le {n : ℕ} (w : Fin n → ℕ) (g : ℕ) {i : ℕ} (hi : i ≤ n) :
    gapPrefix (Fin.snoc w g) i = gapPrefix w i := by
  unfold gapPrefix
  rw [Finset.sum_filter, Fin.sum_univ_castSucc]
  have hlast : ¬((Fin.last n).val < i) := by simp; omega
  simp only [Fin.val_castSucc, Fin.snoc_castSucc, hlast, ↓reduceIte, add_zero]
  rw [← Finset.sum_filter]

theorem oddGaps_gapPrefix_le_gapSum {n : ℕ} (w : Fin n → ℕ) (i : ℕ) :
    gapPrefix w i ≤ gapSum w := by
  unfold gapPrefix gapSum
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)

theorem wordNum_cons {n : ℕ} (g : ℕ) (w : Fin n → ℕ) :
    wordNum (Fin.cons g w) = 2 ^ gapSum w + 3 * wordNum w := by
  unfold wordNum
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero, pow_zero, one_mul, gapSum_cons, gapPrefix_cons_succ, oddGaps_gapPrefix_zero,
    add_zero, Nat.add_sub_cancel_left, Fin.val_succ]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [Nat.add_sub_add_left, pow_succ', mul_assoc]

theorem wordNum_snoc {n : ℕ} (w : Fin n → ℕ) (g : ℕ) :
    wordNum (Fin.snoc w g) = 2 ^ g * wordNum w + 3 ^ n := by
  unfold wordNum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc, Fin.val_last, gapSum_snoc, gapPrefix_eq_gapSum,
    Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hle : j.val + 1 ≤ n := j.isLt
  rw [gapPrefix_snoc_of_le w g hle]
  have hsub : gapSum w + g - gapPrefix w (j.val + 1) =
      (gapSum w - gapPrefix w (j.val + 1)) + g :=
    Nat.sub_add_comm (oddGaps_gapPrefix_le_gapSum w (j.val + 1))
  rw [hsub, pow_add]
  ring

theorem wordNum_lt : ∀ (n : ℕ) (w : Fin n → ℕ), wordNum w < 2 ^ gapSum w * 3 ^ n
  | 0, w => by unfold wordNum gapSum; simp
  | n + 1, w => by
    let w' : Fin n → ℕ := Fin.init w
    let g : ℕ := w (Fin.last n)
    have hw : w = Fin.snoc w' g := (Fin.snoc_init_self w).symm
    rw [hw, wordNum_snoc, gapSum_snoc, pow_add, pow_succ]
    have ih := wordNum_lt n w'
    have h1 : 2 ^ g * wordNum w' < 2 ^ g * (2 ^ gapSum w' * 3 ^ n) :=
      Nat.mul_lt_mul_of_pos_left ih (by positivity)
    have h2 : 3 ^ n ≤ 2 ^ gapSum w' * 2 ^ g * 3 ^ n := by
      have : 1 ≤ 2 ^ gapSum w' * 2 ^ g := Nat.one_le_iff_ne_zero.mpr (by positivity)
      calc 3 ^ n = 1 * 3 ^ n := (one_mul _).symm
        _ ≤ (2 ^ gapSum w' * 2 ^ g) * 3 ^ n := Nat.mul_le_mul_right _ this
    calc 2 ^ g * wordNum w' + 3 ^ n
        < 2 ^ g * (2 ^ gapSum w' * 3 ^ n) + 3 ^ n := Nat.add_lt_add_right h1 _
      _ ≤ 2 ^ gapSum w' * 2 ^ g * 3 ^ n + 2 ^ gapSum w' * 2 ^ g * 3 ^ n := by
          have : 2 ^ g * (2 ^ gapSum w' * 3 ^ n) = 2 ^ gapSum w' * 2 ^ g * 3 ^ n := by ring
          linarith
      _ ≤ 2 ^ gapSum w' * 2 ^ g * (3 ^ n * 3) := by
          have : 0 ≤ 2 ^ gapSum w' * 2 ^ g * 3 ^ n := Nat.zero_le _
          linarith

theorem gapSum_oddWord_succ (n x : ℕ) :
    gapSum (oddWord (n + 1) x) = oddGap (oddStep^[n] x) + gapSum (oddWord n x) := by
  rw [oddWord_succ_cons, gapSum_cons]

theorem gapSum_oddWord_ge {x : ℕ} (hx : x % 2 = 1) (n : ℕ) : n ≤ gapSum (oddWord n x) := by
  induction n with
  | zero => unfold gapSum; simp
  | succ n ih =>
    rw [gapSum_oddWord_succ]
    have hpos := oddGap_pos (oddStep_iter_odd hx n)
    omega

theorem shortcutStep_iter_gapSum_oddWord {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    shortcutStep^[gapSum (oddWord n x)] x = oddStep^[n] x := by
  induction n with
  | zero => unfold gapSum; simp
  | succ n ih =>
    rw [gapSum_oddWord_succ, Function.iterate_add_apply, ih, Function.iterate_succ_apply']
    exact shortcutStep_iter_oddGap (oddStep_iter_odd hx n)

theorem forward_word_eq {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    3 ^ n * x + wordNum (oddWord n x) = 2 ^ gapSum (oddWord n x) * oddStep^[n] x := by
  induction n generalizing x with
  | zero => unfold wordNum gapSum; simp
  | succ n ih =>
    rw [oddWord_succ_snoc, wordNum_snoc, gapSum_snoc]
    have hx' : oddStep x % 2 = 1 := oddStep_odd hx
    have hih := ih hx'
    have hstep := two_pow_oddGap_mul_oddStep hx
    have hmul : 2 ^ oddGap x * (3 ^ n * oddStep x + wordNum (oddWord n (oddStep x))) =
        2 ^ oddGap x * (2 ^ gapSum (oddWord n (oddStep x)) * oddStep^[n] (oddStep x)) :=
      congrArg (2 ^ oddGap x * ·) hih
    have hleft : 2 ^ oddGap x * (3 ^ n * oddStep x + wordNum (oddWord n (oddStep x))) =
        3 ^ (n + 1) * x + (2 ^ oddGap x * wordNum (oddWord n (oddStep x)) + 3 ^ n) := by
      calc 2 ^ oddGap x * (3 ^ n * oddStep x + wordNum (oddWord n (oddStep x)))
          = 3 ^ n * (2 ^ oddGap x * oddStep x) + 2 ^ oddGap x * wordNum (oddWord n (oddStep x)) := by
              ring
        _ = 3 ^ n * (3 * x + 1) + 2 ^ oddGap x * wordNum (oddWord n (oddStep x)) := by
              rw [hstep]
        _ = 3 ^ (n + 1) * x + (2 ^ oddGap x * wordNum (oddWord n (oddStep x)) + 3 ^ n) := by
              rw [pow_succ]; ring
    have hright : 2 ^ oddGap x * (2 ^ gapSum (oddWord n (oddStep x)) * oddStep^[n] (oddStep x)) =
        2 ^ (gapSum (oddWord n (oddStep x)) + oddGap x) * oddStep^[n + 1] x := by
      rw [pow_add, Function.iterate_succ_apply]
      ring
    rw [hleft, hright] at hmul
    exact hmul

theorem oddWord_mem_wordsOfSum {x : ℕ} (hx : x % 2 = 1) (n : ℕ) :
    oddWord n x ∈ wordsOfSum n (gapSum (oddWord n x)) := by
  unfold wordsOfSum
  rw [Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun i => ?_, rfl⟩
  rw [Finset.mem_Icc]
  refine ⟨oddGap_pos (oddStep_iter_odd hx _), ?_⟩
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

theorem shortcutStep_odd_lt_gapSum {x : ℕ} (hx : x % 2 = 1) (n : ℕ) {m : ℕ}
    (hm : m < gapSum (oddWord n x)) (hodd : shortcutStep^[m] x % 2 = 1) :
    ∃ k : Fin n, m = gapSum (oddWord k.val x) := by
  induction n with
  | zero =>
    unfold gapSum at hm
    simp at hm
  | succ n ih =>
    by_cases hlt : m < gapSum (oddWord n x)
    · obtain ⟨k, hk⟩ := ih hlt
      exact ⟨k.castSucc, hk⟩
    · have hge : gapSum (oddWord n x) ≤ m := Nat.le_of_not_lt hlt
      by_cases heq : m = gapSum (oddWord n x)
      · exact ⟨Fin.last n, heq⟩
      · exfalso
        have hk1 : 1 ≤ m - gapSum (oddWord n x) := by omega
        have hk2 : m - gapSum (oddWord n x) < oddGap (oddStep^[n] x) := by
          rw [gapSum_oddWord_succ] at hm
          omega
        have hm_eq : m = (m - gapSum (oddWord n x)) + gapSum (oddWord n x) := by omega
        have heven : shortcutStep^[m] x % 2 = 0 := by
          rw [hm_eq, Function.iterate_add_apply, shortcutStep_iter_gapSum_oddWord hx n]
          exact shortcutStep_iter_of_odd_lt_even (oddStep_iter_odd hx n) hk1 hk2
        omega

theorem invWordMod_eq_of_eq {n s q : ℕ} {w : Fin n → ℕ} {x y : ℕ}
    (h : 3 ^ n * x + wordNum w = 2 ^ s * y) :
    invWordMod n s q w y = (x : ZMod q) := by
  unfold invWordMod
  have hZ : ((2 ^ s * y : ℤ) - (wordNum w : ℤ)) = (3 ^ n : ℤ) * (x : ℤ) := by
    have h' : ((3 ^ n * x + wordNum w : ℕ) : ℤ) = ((2 ^ s * y : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    linarith
  have h3pos : (0 : ℤ) < (3 ^ n : ℤ) := by positivity
  rw [hZ, Int.mul_ediv_cancel_left _ h3pos.ne']
  simp

theorem dvd_sub_of_mod_eq {a b m : ℕ} (hle : a ≤ b) (hmod : b % m = a % m) :
    m ∣ b - a := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  refine ⟨b / m - a / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

theorem decode_word : ∀ (n s : ℕ) (w : Fin n → ℕ),
    w ∈ wordsOfSum n s →
    ∀ (y : ℕ), y % 2 = 1 → wordCompat n s w y → wordNum w < 2 ^ s * y →
    let x := (2 ^ s * y - wordNum w) / 3 ^ n
    3 ^ n * x + wordNum w = 2 ^ s * y ∧ x % 2 = 1 ∧ oddWord n x = w ∧ oddStep^[n] x = y
  | 0, s, w, hw, y, hy, _, _ => by
    unfold wordsOfSum at hw
    rw [Finset.mem_filter] at hw
    have hs : s = 0 := by
      have := hw.2
      unfold gapSum at this
      simp at this
      exact this.symm
    subst hs
    dsimp only
    have hwn : wordNum w = 0 := by simp [wordNum]
    simp only [hwn, pow_zero, one_mul, Nat.sub_zero, Nat.div_one]
    refine ⟨by omega, hy, ?_, rfl⟩
    funext i
    exact Fin.elim0 i
  | n + 1, s, w, hw, y, hy, hc, hlt => by
    let g := w 0
    let w' : Fin n → ℕ := Fin.tail w
    have hw_eq : w = Fin.cons g w' := (Fin.cons_self_tail w).symm
    have hw_mem := hw
    unfold wordsOfSum at hw_mem
    rw [Finset.mem_filter, Fintype.mem_piFinset] at hw_mem
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (hw_mem.1 0)).1
    let s' := gapSum w'
    have hs_eq : s = g + s' := by
      have := hw_mem.2
      rw [hw_eq, gapSum_cons] at this
      exact this.symm
    have hw'_mem : w' ∈ wordsOfSum n s' := by
      unfold wordsOfSum
      rw [Finset.mem_filter, Fintype.mem_piFinset]
      refine ⟨fun i => Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
      · exact (Finset.mem_Icc.mp (hw_mem.1 i.succ)).1
      · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have hwn_eq : wordNum w = 2 ^ s' + 3 * wordNum w' := by
      rw [hw_eq, wordNum_cons]
    have hdvd_full : 3 ^ (n + 1) ∣ 2 ^ s * y - wordNum w :=
      dvd_sub_of_mod_eq hlt.le hc
    have hdvd3 : 3 ∣ 2 ^ s * y - wordNum w :=
      dvd_trans (dvd_pow_self 3 (Nat.succ_ne_zero n)) hdvd_full
    have hmod3 : (2 ^ s' * (2 ^ g * y)) % 3 = (2 ^ s') % 3 := by
      have heq : 2 ^ s * y = 2 ^ s' * (2 ^ g * y) := by rw [hs_eq, pow_add]; ring
      obtain ⟨k, hk⟩ := hdvd3
      have h2 : 2 ^ s' * (2 ^ g * y) = 2 ^ s' + 3 * (wordNum w' + k) := by
        have : 2 ^ s * y = wordNum w + 3 * k := by omega
        rw [heq, hwn_eq] at this
        omega
      rw [h2, Nat.add_mul_mod_self_left]
    have h2gy_ge : 2 ≤ 2 ^ g * y := by
      have : 2 ≤ 2 ^ g := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ g := Nat.pow_le_pow_right (by norm_num) hg1
      have : 1 ≤ y := by omega
      nlinarith
    have h2gy_mod3 : (2 ^ g * y) % 3 = 1 := by
      have hcop : Nat.Coprime 3 (2 ^ s') := (by decide : Nat.Coprime 3 2).pow_right s'
      have hdvd_diff : 3 ∣ 2 ^ s' * (2 ^ g * y - 1) := by
        have hsub : 2 ^ s' * (2 ^ g * y - 1) = 2 ^ s' * (2 ^ g * y) - 2 ^ s' := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        rw [hsub]
        have hle : 2 ^ s' ≤ 2 ^ s' * (2 ^ g * y) := Nat.le_mul_of_pos_right _ (by omega)
        exact Nat.dvd_of_mod_eq_zero (by
          have h1 : 2 ^ s' * (2 ^ g * y) = 2 ^ s' + (2 ^ s' * (2 ^ g * y) - 2 ^ s') :=
            (Nat.add_sub_of_le hle).symm
          have := congrArg (· % 3) h1
          rw [Nat.add_mod, hmod3] at this
          have := Nat.mod_lt (2 ^ s') (by norm_num : 0 < 3)
          have := Nat.mod_lt (2 ^ s' * (2 ^ g * y) - 2 ^ s') (by norm_num : 0 < 3)
          omega)
      have h3 : 3 ∣ 2 ^ g * y - 1 := hcop.dvd_of_dvd_mul_left hdvd_diff
      omega
    let y' := (2 ^ g * y - 1) / 3
    have hy'_eq : 3 * y' + 1 = 2 ^ g * y := by dsimp [y']; omega
    obtain ⟨hy'_odd, hgap_y', hstep_y'⟩ := oddGap_oddStep_unique hg1 hy hy'_eq
    have hdiff_eq : 2 ^ s * y - wordNum w = 3 * (2 ^ s' * y' - wordNum w') ∧
        wordNum w' < 2 ^ s' * y' := by
      have h1 : 2 ^ s * y = 2 ^ s' + 3 * (2 ^ s' * y') := by
        calc 2 ^ s * y = 2 ^ s' * (2 ^ g * y) := by rw [hs_eq, pow_add]; ring
          _ = 2 ^ s' * (3 * y' + 1) := by rw [hy'_eq]
          _ = 2 ^ s' + 3 * (2 ^ s' * y') := by ring
      rw [h1, hwn_eq] at hlt ⊢
      constructor <;> omega
    have hlt' : wordNum w' < 2 ^ s' * y' := hdiff_eq.2
    have hdvd' : 3 ^ n ∣ 2 ^ s' * y' - wordNum w' := by
      rw [hdiff_eq.1, pow_succ'] at hdvd_full
      exact (mul_dvd_mul_iff_left (by norm_num : 3 ≠ 0)).mp hdvd_full
    have hc' : wordCompat n s' w' y' := by
      unfold wordCompat
      obtain ⟨k, hk⟩ := hdvd'
      have : 2 ^ s' * y' = wordNum w' + 3 ^ n * k := by omega
      rw [this, Nat.add_mul_mod_self_left]
    have hx_eq : (2 ^ s * y - wordNum w) / 3 ^ (n + 1) = (2 ^ s' * y' - wordNum w') / 3 ^ n := by
      rw [hdiff_eq.1, pow_succ', Nat.mul_div_mul_left _ _ (by norm_num)]
    have ih := decode_word n s' w' hw'_mem y' hy'_odd hc' hlt'
    dsimp only at ih ⊢
    rw [hx_eq]
    set x := (2 ^ s' * y' - wordNum w') / 3 ^ n
    obtain ⟨heq', hxodd, hword', hstep'⟩ := ih
    refine ⟨?_, hxodd, ?_, ?_⟩
    · calc 3 ^ (n + 1) * x + wordNum w
          = 3 * (3 ^ n * x + wordNum w') + 2 ^ s' := by rw [pow_succ', hwn_eq]; ring
        _ = 3 * (2 ^ s' * y') + 2 ^ s' := by rw [heq']
        _ = 2 ^ s' * (3 * y' + 1) := by ring
        _ = 2 ^ s' * (2 ^ g * y) := by rw [hy'_eq]
        _ = 2 ^ s * y := by rw [hs_eq, pow_add]; ring
    · rw [oddWord_succ_cons, hstep', hgap_y', hword', ← hw_eq]
    · rw [Function.iterate_succ_apply', hstep', hstep_y']

theorem card_wordsOfSum_le : ∀ (n s : ℕ), (wordsOfSum n s).card ≤ 2 ^ s
  | 0, s => by
    unfold wordsOfSum
    calc ((Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 s)).filter (fun w => gapSum w = s)).card
        ≤ (Fintype.piFinset (fun _ : Fin 0 => Finset.Icc 1 s)).card := Finset.card_filter_le _ _
      _ = 1 := by simp
      _ ≤ 2 ^ s := Nat.one_le_pow _ _ (by norm_num)
  | n + 1, s => by
    let target := (Finset.Icc 1 s).sigma (fun g => wordsOfSum n (s - g))
    have hinj : (wordsOfSum (n + 1) s).card ≤ target.card := by
      apply Finset.card_le_card_of_injOn (fun w => ⟨w 0, Fin.tail w⟩)
      · intro w hw
        rw [Finset.mem_coe] at hw ⊢
        unfold wordsOfSum at hw
        rw [Finset.mem_filter, Fintype.mem_piFinset] at hw
        simp only [target, Finset.mem_sigma, Finset.mem_Icc]
        have hg := Finset.mem_Icc.mp (hw.1 0)
        refine ⟨hg, ?_⟩
        unfold wordsOfSum
        rw [Finset.mem_filter, Fintype.mem_piFinset]
        have hsum : w 0 + gapSum (Fin.tail w) = s := by
          have := hw.2
          rw [← Fin.cons_self_tail w, gapSum_cons] at this
          exact this
        refine ⟨fun i => Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp (hw.1 i.succ)).1, ?_⟩, by omega⟩
        have hle : Fin.tail w i ≤ gapSum (Fin.tail w) :=
          Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        omega
      · intro w₁ _ w₂ _ h
        have h0 : w₁ 0 = w₂ 0 := congrArg Sigma.fst h
        have ht : Fin.tail w₁ = Fin.tail w₂ := by
          simpa using congrArg Sigma.snd h
        rw [← Fin.cons_self_tail w₁, ← Fin.cons_self_tail w₂, h0, ht]
    have hsum_pow : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k ≤ 2 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, pow_succ]
        omega
    calc (wordsOfSum (n + 1) s).card
        ≤ target.card := hinj
      _ = ∑ g ∈ Finset.Icc 1 s, (wordsOfSum n (s - g)).card := Finset.card_sigma _ _
      _ ≤ ∑ g ∈ Finset.Icc 1 s, 2 ^ (s - g) :=
          Finset.sum_le_sum (fun g _ => card_wordsOfSum_le n (s - g))
      _ = ∑ k ∈ Finset.range s, 2 ^ k := by
          apply Finset.sum_bij' (fun g _ => s - g) (fun k _ => s - k)
          · intro g hg
            rw [Finset.mem_Icc] at hg
            rw [Finset.mem_range]
            omega
          · intro k hk
            rw [Finset.mem_range] at hk
            rw [Finset.mem_Icc]
            omega
          · intro g hg
            rw [Finset.mem_Icc] at hg
            omega
          · intro k hk
            rw [Finset.mem_range] at hk
            omega
          · intro g _
            rfl
      _ ≤ 2 ^ s := hsum_pow s

theorem sum_card_wordsOfSum_le (n : ℕ) :
    ∑ s ∈ Finset.Icc n (4 * n), (wordsOfSum n s).card ≤ 2 * 2 ^ (4 * n) := by
  have hsum_pow : ∀ m : ℕ, ∑ k ∈ Finset.range m, 2 ^ k ≤ 2 ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, pow_succ]
      omega
  have hsub : Finset.Icc n (4 * n) ⊆ Finset.range (4 * n + 1) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    omega
  calc ∑ s ∈ Finset.Icc n (4 * n), (wordsOfSum n s).card
      ≤ ∑ s ∈ Finset.Icc n (4 * n), 2 ^ s :=
        Finset.sum_le_sum (fun s _ => card_wordsOfSum_le n s)
    _ ≤ ∑ s ∈ Finset.range (4 * n + 1), 2 ^ s :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
    _ ≤ 2 ^ (4 * n + 1) := hsum_pow (4 * n + 1)
    _ = 2 * 2 ^ (4 * n) := by rw [pow_succ']

theorem sum_bool_weight : ∀ M : ℕ,
    ∑ v : Fin M → Bool, ∏ j : Fin M, (if v j then (1 : ℕ) else 3) = 4 ^ M
  | 0 => by simp
  | M + 1 => by
    let e : (Fin (M + 1) → Bool) ≃ Bool × (Fin M → Bool) :=
      { toFun := fun v => (v 0, fun j => v j.succ)
        invFun := fun p => Fin.cons p.1 p.2
        left_inv := fun v => by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun ⟨b, w⟩ => by
          ext
          · simp
          · simp }
    rw [Fintype.sum_equiv e _ (fun p => (if p.1 then (1 : ℕ) else 3) *
        ∏ j : Fin M, (if p.2 j then (1 : ℕ) else 3))]
    · rw [Fintype.sum_prod_type]
      simp only [← Finset.mul_sum, sum_bool_weight M, Fintype.sum_bool, ↓reduceIte,
        Bool.false_eq_true]
      rw [pow_succ']
      ring
    · intro v
      rw [Fin.prod_univ_succ]
      rfl

theorem card_low_weight_le (n : ℕ) :
    27 ^ n * ((Finset.univ : Finset (Fin (4 * n) → Bool)).filter (fun v =>
      ((Finset.univ : Finset (Fin (4 * n))).filter (fun j => v j = true)).card ≤ n)).card ≤
    16 ^ n * 2 ^ (4 * n) := by
  let S := (Finset.univ : Finset (Fin (4 * n) → Bool)).filter (fun v =>
    ((Finset.univ : Finset (Fin (4 * n))).filter (fun j => v j = true)).card ≤ n)
  have hterm : ∀ v ∈ S, 27 ^ n ≤ ∏ j : Fin (4 * n), (if v j then (1 : ℕ) else 3) := by
    intro v hv
    have hcard : ((Finset.univ : Finset (Fin (4 * n))).filter (fun j => v j = true)).card ≤ n :=
      (Finset.mem_filter.mp hv).2
    have hcomp : ((Finset.univ : Finset (Fin (4 * n))).filter (fun j => v j = true)).card +
        ((Finset.univ : Finset (Fin (4 * n))).filter (fun j => ¬v j = true)).card = 4 * n := by
      have := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (4 * n)))
        (fun j => v j = true) (fun _ => (1 : ℕ))
      simpa using this
    have hprod : ∏ j : Fin (4 * n), (if v j then (1 : ℕ) else 3) =
        3 ^ ((Finset.univ : Finset (Fin (4 * n))).filter (fun j => ¬v j = true)).card := by
      rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    rw [hprod, show (27 : ℕ) ^ n = 3 ^ (3 * n) by rw [pow_mul]; norm_num]
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  calc 27 ^ n * S.card
      = S.card * 27 ^ n := Nat.mul_comm _ _
    _ = ∑ _v ∈ S, 27 ^ n := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ v ∈ S, ∏ j : Fin (4 * n), (if v j then (1 : ℕ) else 3) := Finset.sum_le_sum hterm
    _ ≤ ∑ v : Fin (4 * n) → Bool, ∏ j : Fin (4 * n), (if v j then (1 : ℕ) else 3) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 4 ^ (4 * n) := sum_bool_weight (4 * n)
    _ = 16 ^ n * 2 ^ (4 * n) := by
        rw [show (16 : ℕ) = 2 ^ 4 by norm_num, ← pow_mul, ← pow_add,
          show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        congr 1
        omega

def badResidues (n : ℕ) : Finset (Fin (2 ^ (4 * n + 1))) :=
  (Finset.univ : Finset (Fin (2 ^ (4 * n + 1)))).filter (fun r =>
    parityVec (4 * n + 1) r.val 0 = true ∧
    ((Finset.univ : Finset (Fin (4 * n))).filter
      (fun j => parityVec (4 * n + 1) r.val j.succ = true)).card ≤ n)

theorem card_badResidues_le (n : ℕ) :
    27 ^ n * (badResidues n).card ≤ 16 ^ n * 2 ^ (4 * n) := by
  let S := (Finset.univ : Finset (Fin (4 * n) → Bool)).filter (fun v =>
    ((Finset.univ : Finset (Fin (4 * n))).filter (fun j => v j = true)).card ≤ n)
  have hle : (badResidues n).card ≤ S.card := by
    apply Finset.card_le_card_of_injOn (fun r j => parityVec (4 * n + 1) r.val j.succ)
    · intro r hr
      simp only [Finset.mem_coe, badResidues, S, Finset.mem_filter, Finset.mem_univ, true_and] at hr ⊢
      exact hr.2
    · intro r₁ hr₁ r₂ hr₂ h
      simp only [Finset.mem_coe, badResidues, Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
      apply Fin.ext
      apply parityVec_inj_lt (4 * n + 1) r₁.isLt r₂.isLt
      funext i
      refine Fin.cases ?_ ?_ i
      · rw [hr₁.1, hr₂.1]
      · intro j
        exact congrFun h j
  exact (Nat.mul_le_mul_left (27 ^ n) hle).trans (card_low_weight_le n)

/-- Exponential tail bound on odd `x ∈ [1, X]` with `n`-step gap sum exceeding `4n`. -/
theorem card_large_gap_le (n X : ℕ) :
    (((Finset.Icc 1 X).filter (fun x => x % 2 = 1 ∧ 4 * n < gapSum (oddWord n x))).card : ℝ) ≤
      (16 / 27 : ℝ) ^ n * ((X : ℝ) + ((2 ^ (4 * n) : ℕ) : ℝ)) := by
  let M := 2 ^ (4 * n + 1)
  have hMpos : 0 < M := by positivity
  let BadX := (Finset.Icc 1 X).filter (fun x => x % 2 = 1 ∧ 4 * n < gapSum (oddWord n x))
  have hinj : BadX.card ≤ (badResidues n ×ˢ Finset.range (X / M + 1)).card := by
    apply Finset.card_le_card_of_injOn
      (fun x => ((⟨x % M, Nat.mod_lt x hMpos⟩ : Fin M), x / M))
    · intro x hx
      simp only [Finset.mem_coe, BadX, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      obtain ⟨⟨_, hxX⟩, hxodd, hgap⟩ := hx
      rw [Finset.mem_product, Finset.mem_range]
      refine ⟨?_, Nat.lt_succ_of_le (Nat.div_le_div_right hxX)⟩
      simp only [badResidues, Finset.mem_filter, Finset.mem_univ, true_and]
      have hpm := parityVec_mod (4 * n + 1) x
      rw [hpm]
      refine ⟨by simp [parityVec, hxodd], ?_⟩
      let ones := (Finset.univ : Finset (Fin (4 * n))).filter
        (fun j => parityVec (4 * n + 1) x j.succ = true)
      have hcard : ones.card ≤ (Finset.univ : Finset (Fin n)).card := by
        by_cases hn : n = 0
        · subst hn
          simp [ones]
        · have hex : ∀ j ∈ ones, ∃ k : Fin n, j.val + 1 = gapSum (oddWord k.val x) := by
            intro j hj
            simp only [ones, Finset.mem_filter, Finset.mem_univ, true_and, parityVec,
              Fin.val_succ, decide_eq_true_eq] at hj
            exact shortcutStep_odd_lt_gapSum hxodd n (by omega) hj
          classical
          apply Finset.card_le_card_of_injOn
            (fun j => if h : j ∈ ones then Classical.choose (hex j h) else ⟨0, by omega⟩)
          · intro j _
            exact Finset.mem_coe.mpr (Finset.mem_univ _)
          · intro j₁ hj₁ j₂ hj₂ hEq
            rw [Finset.mem_coe] at hj₁ hj₂
            dsimp only at hEq
            rw [dite_eq_left hj₁, dite_eq_left hj₂] at hEq
            have hk1 := Classical.choose_spec (hex j₁ hj₁)
            have hk2 := Classical.choose_spec (hex j₂ hj₂)
            rw [hEq] at hk1
            apply Fin.ext
            omega
      simpa using hcard
    · intro x₁ _ x₂ _ h
      have hm : x₁ % M = x₂ % M := by
        have := congrArg (fun p => p.1.val) h
        simpa using this
      have hd : x₁ / M = x₂ / M := congrArg Prod.snd h
      have h1 := Nat.mod_add_div x₁ M
      have h2 := Nat.mod_add_div x₂ M
      rw [← h1, ← h2, hm, hd]
  rw [Finset.card_product, Finset.card_range] at hinj
  have hbadR : ((badResidues n).card : ℝ) ≤ (16 / 27 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ) := by
    have hnat := card_badResidues_le n
    have hR : ((27 ^ n : ℕ) : ℝ) * ((badResidues n).card : ℝ) ≤
        ((16 ^ n : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) := by exact_mod_cast hnat
    have h27 : (0 : ℝ) < (27 : ℝ) ^ n := by positivity
    rw [div_pow]
    calc ((badResidues n).card : ℝ)
        ≤ (16 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ) / (27 : ℝ) ^ n :=
          (le_div_iff₀ h27).mpr (by push_cast at hR ⊢; linarith)
      _ = (16 : ℝ) ^ n / (27 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ) := by ring
  have hdivR : (((X / M + 1 : ℕ) : ℝ)) ≤ (X : ℝ) / (M : ℝ) + 1 := by
    push_cast
    have : ((X / M : ℕ) : ℝ) ≤ (X : ℝ) / (M : ℝ) := Nat.cast_div_le
    linarith
  have hMR : (M : ℝ) = 2 * ((2 ^ (4 * n) : ℕ) : ℝ) := by
    dsimp [M]
    rw [pow_succ']
    push_cast
    ring
  have hBadXR : (BadX.card : ℝ) ≤ ((badResidues n).card : ℝ) * (((X / M + 1 : ℕ) : ℝ)) := by
    exact_mod_cast hinj
  calc (BadX.card : ℝ)
      ≤ ((badResidues n).card : ℝ) * (((X / M + 1 : ℕ) : ℝ)) := hBadXR
    _ ≤ ((16 / 27 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ)) * ((X : ℝ) / (M : ℝ) + 1) :=
        mul_le_mul hbadR hdivR (by positivity) (by positivity)
    _ = (16 / 27 : ℝ) ^ n * ((X : ℝ) / 2 + ((2 ^ (4 * n) : ℕ) : ℝ)) := by
        have hpos : (0 : ℝ) < ((2 ^ (4 * n) : ℕ) : ℝ) := by positivity
        rw [hMR]
        field_simp [hpos.ne']
    _ ≤ (16 / 27 : ℝ) ^ n * ((X : ℝ) + ((2 ^ (4 * n) : ℕ) : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        have : (0 : ℝ) ≤ (X : ℝ) := Nat.cast_nonneg X
        linarith

end CollatzConjecture.AffineCriterion
