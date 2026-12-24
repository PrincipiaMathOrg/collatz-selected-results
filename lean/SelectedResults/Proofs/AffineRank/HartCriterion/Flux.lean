import SelectedResults.Proofs.AffineRank.HartCriterion.Base

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionFlux`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- Real indicator of a boolean value: `1` for `true`, `0` for `false`. -/
def ind (b : Bool) : ℝ := if b then 1 else 0

lemma abs_ind_le_one (b : Bool) : |ind b| ≤ 1 := by
  cases b <;> simp [ind]

/-- Bernoulli's inequality for nonnegative real increments. -/
lemma bernoulli_nat {c : ℝ} (hc : 0 ≤ c) (k : ℕ) :
    1 + (k : ℝ) * c ≤ (1 + c) ^ k := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    push_cast
    nlinarith [mul_nonneg (Nat.cast_nonneg n) hc]

/-- Elementary bound `1 / x ≤ A^A / (log x)^A` for all `x > 1` and `A : ℕ`. -/
lemma inv_le_pow_div_log_pow (A : ℕ) {x : ℝ} (hx : 1 < x) :
    1 / x ≤ ((A : ℝ) ^ A) / (Real.log x) ^ A := by
  have hxpos : 0 < x := by linarith
  have hlogpos : 0 < Real.log x := Real.log_pos hx
  cases A with
  | zero =>
    simp only [Nat.cast_zero, pow_zero, div_one]
    rw [div_le_one hxpos]
    exact hx.le
  | succ m =>
    set A' : ℕ := m + 1
    have hApos : (0 : ℝ) < (A' : ℝ) := by positivity
    set t : ℝ := Real.log x / (A' : ℝ)
    have ht_nonneg : 0 ≤ t := div_nonneg hlogpos.le hApos.le
    have ht_exp : t ≤ Real.exp t := by linarith [Real.add_one_le_exp t]
    have hpow : t ^ A' ≤ (Real.exp t) ^ A' := pow_le_pow_left₀ ht_nonneg ht_exp A'
    have hexp_eq : (Real.exp t) ^ A' = x := by
      rw [← Real.exp_nat_mul]
      have hmul : (A' : ℝ) * t = Real.log x := mul_div_cancel₀ (Real.log x) hApos.ne'
      rw [hmul, Real.exp_log hxpos]
    rw [hexp_eq] at hpow
    have hpow' : (Real.log x) ^ A' / (A' : ℝ) ^ A' ≤ x := by
      simpa [t, div_pow] using hpow
    have hlogpow : (Real.log x) ^ A' ≤ (A' : ℝ) ^ A' * x := by
      have hApow_pos : 0 < (A' : ℝ) ^ A' := pow_pos hApos A'
      linarith [(div_le_iff₀ hApow_pos).mp hpow']
    rw [div_le_div_iff₀ hxpos (pow_pos hlogpos A')]
    linarith

lemma log_div_four_ge_half_log {x : ℝ} (hx : 16 ≤ x) :
    Real.log x / 2 ≤ Real.log (x / 4) := by
  have hxpos : 0 < x := by linarith
  rw [Real.log_div hxpos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
  have h16 : Real.log 16 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have h4 : Real.log 16 = 2 * Real.log 4 := by
    have : (16 : ℝ) = 4 ^ (2 : ℕ) := by norm_num
    rw [this, Real.log_pow]
    norm_num
  linarith

lemma mem_Ioc_floor_iff {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (m : ℕ) :
    m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b) ↔ a < (m : ℝ) ∧ (m : ℝ) ≤ b := by
  simp only [Finset.mem_Ioc, Nat.floor_lt ha, Nat.le_floor_iff hb]

lemma floor_add_int_eq {u : ℝ} {b : ℤ} (hu : 0 ≤ u) (hub : 0 ≤ u + (b : ℝ)) :
    (Nat.floor (u + (b : ℝ)) : ℤ) = (Nat.floor u : ℤ) + b := by
  set k : ℤ := (Nat.floor u : ℤ) + b
  have hk_le : (k : ℝ) ≤ u + (b : ℝ) := by
    simp only [k, Int.cast_add, Int.cast_natCast]
    linarith [Nat.floor_le hu]
  have hlt_k1 : u + (b : ℝ) < (k : ℝ) + 1 := by
    simp only [k, Int.cast_add, Int.cast_natCast]
    linarith [Nat.lt_floor_add_one u]
  have hk_nonneg : 0 ≤ k := by
    have h1 : (-1 : ℝ) < (k : ℝ) := by linarith
    have h2 : (-1 : ℤ) < k := by exact_mod_cast h1
    omega
  have hk_nat : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk_nonneg
  have hfloor : Nat.floor (u + (b : ℝ)) = k.toNat := by
    rw [Nat.floor_eq_iff hub]
    have hk_cast : (k.toNat : ℝ) = (k : ℝ) := by exact_mod_cast hk_nat
    rw [hk_cast]
    exact ⟨hk_le, hlt_k1⟩
  rw [hfloor, hk_nat]

lemma floor_add_half_le {u : ℝ} (hu : 0 ≤ u) :
    Nat.floor (u + 1 / 2) ≤ Nat.floor u + 1 := by
  have hlt : u + 1 / 2 < ((Nat.floor u + 2 : ℕ) : ℝ) := by
    push_cast
    linarith [Nat.lt_floor_add_one u]
  have hlt' : Nat.floor (u + 1 / 2) < Nat.floor u + 2 :=
    (Nat.floor_lt (by linarith)).mpr hlt
  omega

lemma Ioc_union_Ioc {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    Finset.Ioc a b ∪ Finset.Ioc b c = Finset.Ioc a c := by
  ext x
  simp only [Finset.mem_union, Finset.mem_Ioc]
  omega

lemma sum_Ioc_add_Ioc {α : Type*} [AddCommMonoid α] (f : ℕ → α) {a b c : ℕ}
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∑ x ∈ Finset.Ioc a b, f x) + (∑ x ∈ Finset.Ioc b c, f x) =
      ∑ x ∈ Finset.Ioc a c, f x := by
  rw [← Finset.sum_union, Ioc_union_Ioc hab hbc]
  rw [Finset.disjoint_left]
  intro x h1 h2
  simp only [Finset.mem_Ioc] at h1 h2
  omega

lemma sum_Ioc_eq_sub_Ioc_zero {α : Type*} [AddCommGroup α] (f : ℕ → α) {a b : ℕ}
    (hab : a ≤ b) :
    ∑ x ∈ Finset.Ioc a b, f x =
      (∑ x ∈ Finset.Ioc 0 b, f x) - (∑ x ∈ Finset.Ioc 0 a, f x) := by
  have h := sum_Ioc_add_Ioc f (Nat.zero_le a) hab
  exact eq_sub_of_add_eq' h

/-- Bounding the difference of two prefix sums over `Ioc 0 m₁` and `Ioc 0 m₂`. -/
lemma abs_sum_Ioc_zero_sub_le {φ : ℕ → ℝ} {m₁ m₂ : ℕ} {B_val : ℝ}
    (hφ : ∀ x, min m₁ m₂ < x → x ≤ max m₁ m₂ → |φ x| ≤ B_val) :
    |(∑ x ∈ Finset.Ioc 0 m₁, φ x) - (∑ x ∈ Finset.Ioc 0 m₂, φ x)| ≤
      ((max m₁ m₂ - min m₁ m₂ : ℕ) : ℝ) * B_val := by
  rcases le_total m₁ m₂ with hle | hle
  · have hmin : min m₁ m₂ = m₁ := min_eq_left hle
    have hmax : max m₁ m₂ = m₂ := max_eq_right hle
    rw [hmin, hmax] at hφ ⊢
    rw [← neg_sub, abs_neg, ← sum_Ioc_eq_sub_Ioc_zero φ hle]
    calc |∑ x ∈ Finset.Ioc m₁ m₂, φ x|
        ≤ ∑ x ∈ Finset.Ioc m₁ m₂, |φ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.Ioc m₁ m₂, B_val := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [Finset.mem_Ioc] at hx
          exact hφ x hx.1 hx.2
      _ = ((m₂ - m₁ : ℕ) : ℝ) * B_val := by
          simp [Nat.card_Ioc]
  · have hmin : min m₁ m₂ = m₂ := min_eq_right hle
    have hmax : max m₁ m₂ = m₁ := max_eq_left hle
    rw [hmin, hmax] at hφ ⊢
    rw [← sum_Ioc_eq_sub_Ioc_zero φ hle]
    calc |∑ x ∈ Finset.Ioc m₂ m₁, φ x|
        ≤ ∑ x ∈ Finset.Ioc m₂ m₁, |φ x| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.Ioc m₂ m₁, B_val := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [Finset.mem_Ioc] at hx
          exact hφ x hx.1 hx.2
      _ = ((m₁ - m₂ : ℕ) : ℝ) * B_val := by
          simp [Nat.card_Ioc]

/-- Prefix harmonic sum `∑_{1 ≤ m ≤ ⌊x⌋} h(m) / m`. -/
noncomputable def Hprefix (h : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc 0 (Nat.floor x), h m / (m : ℝ)

/-- Interval harmonic sum `∑_{a < m ≤ b} h(m) / m = ∑_{m ∈ Ioc ⌊a⌋ ⌊b⌋} h(m) / m`. -/
noncomputable def Hsum (h : ℕ → ℝ) (a b : ℝ) : ℝ :=
  ∑ m ∈ Finset.Ioc (Nat.floor a) (Nat.floor b), h m / (m : ℝ)

/-- Hart's flux operator `R_h(X) = ∑_{X/2 < m ≤ X} h(m)/m - ∑_{X < m ≤ 3X/2} h(m)/m`. -/
noncomputable def fluxR (h : ℕ → ℝ) (X : ℝ) : ℝ :=
  Hsum h (X / 2) X - Hsum h X (3 * X / 2)

lemma Hsum_eq_Hprefix_sub (h : ℕ → ℝ) {a b : ℝ} (hab : a ≤ b) :
    Hsum h a b = Hprefix h b - Hprefix h a :=
  sum_Ioc_eq_sub_Ioc_zero (fun m => h m / (m : ℝ)) (Nat.floor_mono hab)

lemma Hsum_add (h : ℕ → ℝ) {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) :
    Hsum h a c = Hsum h a b + Hsum h b c := by
  rw [Hsum_eq_Hprefix_sub h (hab.trans hbc), Hsum_eq_Hprefix_sub h hab,
    Hsum_eq_Hprefix_sub h hbc]
  ring

lemma Hsum_nonneg {h : ℕ → ℝ} (hh : ∀ m, 0 ≤ h m) (a b : ℝ) :
    0 ≤ Hsum h a b := by
  apply Finset.sum_nonneg
  intro m _
  exact div_nonneg (hh m) (Nat.cast_nonneg m)

lemma Hsum_mono_interval {h : ℕ → ℝ} (hh : ∀ m, 0 ≤ h m) {a' a b b' : ℝ}
    (ha : a' ≤ a) (hb : b ≤ b') :
    Hsum h a b ≤ Hsum h a' b' := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro m hm
    simp only [Finset.mem_Ioc] at hm ⊢
    exact ⟨lt_of_le_of_lt (Nat.floor_mono ha) hm.1, hm.2.trans (Nat.floor_mono hb)⟩
  · intro m _ _
    exact div_nonneg (hh m) (Nat.cast_nonneg m)

lemma fluxR_eq_Hprefix (h : ℕ → ℝ) {X : ℝ} (hX : 0 ≤ X) :
    fluxR h X = 2 * Hprefix h X - Hprefix h (X / 2) - Hprefix h (3 * X / 2) := by
  unfold fluxR
  rw [Hsum_eq_Hprefix_sub h (by linarith : X / 2 ≤ X),
    Hsum_eq_Hprefix_sub h (by linarith : X ≤ 3 * X / 2)]
  ring

lemma fluxR_sub_fluxR (h : ℕ → ℝ) {Y Z : ℝ} (hY : 0 ≤ Y) (hYZ : Y ≤ Z) :
    fluxR h Z - fluxR h Y =
      2 * Hsum h Y Z - Hsum h (Y / 2) (Z / 2) - Hsum h (3 * Y / 2) (3 * Z / 2) := by
  rw [fluxR_eq_Hprefix h (hY.trans hYZ), fluxR_eq_Hprefix h hY,
    Hsum_eq_Hprefix_sub h hYZ,
    Hsum_eq_Hprefix_sub h (by linarith : Y / 2 ≤ Z / 2),
    Hsum_eq_Hprefix_sub h (by linarith : 3 * Y / 2 ≤ 3 * Z / 2)]
  ring

lemma Hsum_sub_fn (h₁ h₂ : ℕ → ℝ) (a b : ℝ) :
    Hsum (fun n => h₁ n - h₂ n) a b = Hsum h₁ a b - Hsum h₂ a b := by
  unfold Hsum
  simp only [sub_div, Finset.sum_sub_distrib]

lemma fluxR_sub_fn (h₁ h₂ : ℕ → ℝ) (X : ℝ) :
    fluxR (fun n => h₁ n - h₂ n) X = fluxR h₁ X - fluxR h₂ X := by
  unfold fluxR
  rw [Hsum_sub_fn, Hsum_sub_fn]
  ring

lemma fluxR_congr_tail {h₁ h₂ : ℕ → ℝ} {N₀ : ℕ} (hEq : ∀ n ≥ N₀, h₁ n = h₂ n)
    {X : ℝ} (hX : 2 * (N₀ : ℝ) ≤ X) :
    fluxR h₁ X = fluxR h₂ X := by
  have hfloor : N₀ ≤ Nat.floor (X / 2) := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have hfloorX : N₀ ≤ Nat.floor X := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  unfold fluxR Hsum
  congr 1
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    rw [hEq n (by omega)]
  · apply Finset.sum_congr rfl
    intro n hn
    simp only [Finset.mem_Ioc] at hn
    rw [hEq n (by omega)]

/-- Geometric contraction for a bounded sequence satisfying `(10/9) U_n ≤ U_{n+1} + D / n^B`. -/
theorem geometric_price_bound {U : ℕ → ℝ} {M D : ℝ} {n₀ B : ℕ}
    (hn₀ : 1 ≤ n₀) (hD : 0 ≤ D)
    (hUbdd : ∀ n, U n ≤ M)
    (hstep : ∀ n ≥ n₀, (10 / 9 : ℝ) * U n ≤ U (n + 1) + D / (n : ℝ) ^ B) :
    ∀ n ≥ n₀, U n ≤ 9 * D / (n : ℝ) ^ B := by
  intro n hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hnB_pos : (0 : ℝ) < (n : ℝ) ^ B := pow_pos hn_pos B
  set c : ℝ := (9 / 10 : ℝ) * D / (n : ℝ) ^ B
  have hc_nonneg : 0 ≤ c := by positivity
  have h10c : 10 * c = 9 * D / (n : ℝ) ^ B := by simp only [c]; ring
  have hshift : ∀ j : ℕ, U (n + j) - 10 * c ≤ (9 / 10 : ℝ) * (U (n + j + 1) - 10 * c) := by
    intro j
    have hnj : n₀ ≤ n + j := by omega
    have hs := hstep (n + j) hnj
    have hpow_le : (n : ℝ) ^ B ≤ ((n + j : ℕ) : ℝ) ^ B :=
      pow_le_pow_left₀ hn_pos.le (by exact_mod_cast (Nat.le_add_right n j)) B
    have hdiv_le : D / ((n + j : ℕ) : ℝ) ^ B ≤ D / (n : ℝ) ^ B :=
      div_le_div_of_nonneg_left hD hnB_pos hpow_le
    have h10c' : 10 * c = 9 * (D / (n : ℝ) ^ B) := by simp only [c]; ring
    linarith [h10c', hs, hdiv_le]
  have hiter : ∀ k : ℕ, U n - 10 * c ≤ (9 / 10 : ℝ) ^ k * (U (n + k) - 10 * c) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : U (n + k) - 10 * c ≤ (9 / 10 : ℝ) * (U (n + (k + 1)) - 10 * c) := by
        simpa [Nat.add_assoc] using hshift k
      have hpow_nn : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ k := by positivity
      calc U n - 10 * c
          ≤ (9 / 10 : ℝ) ^ k * (U (n + k) - 10 * c) := ih
        _ ≤ (9 / 10 : ℝ) ^ k * ((9 / 10 : ℝ) * (U (n + (k + 1)) - 10 * c)) :=
            mul_le_mul_of_nonneg_left h1 hpow_nn
        _ = (9 / 10 : ℝ) ^ (k + 1) * (U (n + (k + 1)) - 10 * c) := by
            rw [pow_succ]; ring
  rw [← h10c]
  by_contra hgt
  have hgt' : 10 * c < U n := lt_of_not_ge hgt
  set δ : ℝ := U n - 10 * c
  have hδ : 0 < δ := sub_pos.mpr hgt'
  set k : ℕ := Nat.ceil (9 * M / δ) + 1
  have hiter_k : δ ≤ (9 / 10 : ℝ) ^ k * M := by
    have hUk : U (n + k) - 10 * c ≤ M := by linarith [hUbdd (n + k)]
    exact (hiter k).trans (mul_le_mul_of_nonneg_left hUk (by positivity))
  have hbern : 1 + (k : ℝ) * (1 / 9 : ℝ) ≤ (10 / 9 : ℝ) ^ k := by
    have h1 : (1 + (1 / 9 : ℝ)) = (10 / 9 : ℝ) := by norm_num
    rw [← h1]
    exact bernoulli_nat (by norm_num) k
  have hmul_le : δ * (1 + (k : ℝ) * (1 / 9 : ℝ)) ≤ M := by
    have hprod : ((9 / 10 : ℝ) ^ k * M) * (10 / 9 : ℝ) ^ k = M := by
      calc ((9 / 10 : ℝ) ^ k * M) * (10 / 9 : ℝ) ^ k
          = ((9 / 10 : ℝ) * (10 / 9 : ℝ)) ^ k * M := by rw [mul_pow]; ring
        _ = 1 ^ k * M := by norm_num
        _ = M := by simp
    calc δ * (1 + (k : ℝ) * (1 / 9 : ℝ))
        ≤ δ * (10 / 9 : ℝ) ^ k := mul_le_mul_of_nonneg_left hbern hδ.le
      _ ≤ ((9 / 10 : ℝ) ^ k * M) * (10 / 9 : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right hiter_k (by positivity)
      _ = M := hprod
  have hk_gt : 9 * M / δ < (k : ℝ) := by
    have hceil : 9 * M / δ ≤ (Nat.ceil (9 * M / δ) : ℝ) := Nat.le_ceil _
    have hk_cast : (k : ℝ) = (Nat.ceil (9 * M / δ) : ℝ) + 1 := by simp [k]
    linarith
  have hmul_gt : M < δ * (1 + (k : ℝ) * (1 / 9 : ℝ)) := by
    have h1 : 9 * M < (k : ℝ) * δ := (div_lt_iff₀ hδ).mp hk_gt
    linarith
  linarith

/-- Hart's four-bin lemma: from `W_i + W_{i+1} + W_{i+2} ≤ W_{i+3} + W_{i+4} + E / i^B`
and boundedness `0 ≤ W_i ≤ M`, deduce `W_i ≤ 12 * E / i^B`. -/
theorem four_bin_lemma {W : ℕ → ℝ} {M E : ℝ} {i₀ B : ℕ}
    (hi₀ : 1 ≤ i₀) (hE : 0 ≤ E)
    (hW0 : ∀ i, 0 ≤ W i) (hWbdd : ∀ i, W i ≤ M)
    (hbin : ∀ i ≥ i₀, W i + W (i + 1) + W (i + 2) ≤ W (i + 3) + W (i + 4) + E / (i : ℝ) ^ B) :
    ∀ i ≥ i₀, W i ≤ 12 * E / (i : ℝ) ^ B := by
  let U : ℕ → ℝ := fun i => 4 * W (i + 3) + 9 * W (i + 2) + 6 * W (i + 1) + 3 * W i
  have hUbdd : ∀ i, U i ≤ 22 * M := by
    intro i
    dsimp only [U]
    linarith [hWbdd (i + 3), hWbdd (i + 2), hWbdd (i + 1), hWbdd i]
  have hUstep : ∀ i ≥ i₀, (10 / 9 : ℝ) * U i ≤ U (i + 1) + (4 * E) / (i : ℝ) ^ B := by
    intro i hi
    have hb := hbin i hi
    dsimp only [U]
    have h0 := hW0 i
    have h1 := hW0 (i + 1)
    have h2 := hW0 (i + 2)
    have h3 := hW0 (i + 3)
    have h4E : (4 * E) / (i : ℝ) ^ B = 4 * (E / (i : ℝ) ^ B) := by ring
    rw [h4E]
    linarith
  have hU := geometric_price_bound hi₀ (by linarith : 0 ≤ 4 * E)
    hUbdd hUstep
  intro i hi
  have hUi := hU i hi
  have h3W : 3 * W i ≤ U i := by
    dsimp only [U]
    linarith [hW0 (i + 3), hW0 (i + 2), hW0 (i + 1)]
  have h36 : 9 * (4 * E) / (i : ℝ) ^ B = 3 * (12 * E / (i : ℝ) ^ B) := by ring
  linarith

/-- Discrete Abel summation (summation by parts) on `Ioc L U`. -/
lemma abel_sum_Ioc (S : ℕ → ℝ) {L U : ℕ} (hLU : L ≤ U) :
    ∑ x ∈ Finset.Ioc L U, (S x - S (x - 1)) / (x : ℝ) =
      S U / (U : ℝ) - S L / (L : ℝ) +
        ∑ x ∈ Finset.Ico L U, S x * (1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ)) := by
  induction U, hLU using Nat.le_induction with
  | base => simp
  | succ U hLU ih =>
    have hIoc : Finset.Ioc L (U + 1) = insert (U + 1) (Finset.Ioc L U) := by
      ext x
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have hnotIoc : U + 1 ∉ Finset.Ioc L U := by simp
    have hIco : Finset.Ico L (U + 1) = insert U (Finset.Ico L U) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotIco : U ∉ Finset.Ico L U := by simp
    rw [hIoc, Finset.sum_insert hnotIoc, ih, hIco, Finset.sum_insert hnotIco]
    simp only [Nat.add_sub_cancel]
    ring

/-- Weighted `1/x` equidistribution on intervals `Ioc L U`, deduced from `OddModEquidist g`
via Abel summation. -/
theorem oddMod_weighted_sum
    {g : ℕ → Bool} (heq : OddModEquidist g)
    {q : ℕ} [NeZero q] (hq : q % 2 = 1)
    (f : ZMod q → ℝ) (hsum : ∑ r : ZMod q, f r = 0)
    {M : ℝ} (hM : 0 < M) (hbdd : ∀ r, |f r| ≤ M)
    (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ L U : ℕ, 2 ≤ L → L ≤ U →
      |∑ x ∈ Finset.Ioc L U, f (x : ZMod q) * ind (g x) / (x : ℝ)| ≤
        C * (2 + (U : ℝ) / (L : ℝ)) / (Real.log (L : ℝ)) ^ A := by
  let f' : ZMod q → ℝ := fun r => f r / M
  have hf'_sum : ∑ r : ZMod q, f' r = 0 := by
    simp only [f', ← Finset.sum_div, hsum, zero_div]
  have hf'_bdd : ∀ r, |f' r| ≤ 1 := by
    intro r
    simp only [f', abs_div, abs_of_pos hM]
    exact (div_le_one hM).mpr (hbdd r)
  obtain ⟨C₀, hC₀, hbound⟩ := heq q hq f' hf'_sum hf'_bdd A
  refine ⟨M * C₀, mul_nonneg hM.le hC₀, ?_⟩
  let S : ℕ → ℝ := fun t => ∑ x ∈ Finset.Icc 1 t, f (x : ZMod q) * ind (g x)
  have hS_bound : ∀ t : ℕ, 2 ≤ t → |S t| ≤ M * C₀ * (t : ℝ) / (Real.log (t : ℝ)) ^ A := by
    intro t ht
    have hSt : S t = M * ∑ x ∈ Finset.Icc 1 t, f' (x : ZMod q) * (if g x then (1 : ℝ) else 0) := by
      simp only [S, f', ind, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      field_simp [hM.ne']
    rw [hSt, abs_mul, abs_of_pos hM]
    calc M * |∑ x ∈ Finset.Icc 1 t, f' (x : ZMod q) * (if g x then (1 : ℝ) else 0)|
        ≤ M * (C₀ * (t : ℝ) / (Real.log (t : ℝ)) ^ A) :=
          mul_le_mul_of_nonneg_left (hbound t ht) hM.le
      _ = M * C₀ * (t : ℝ) / (Real.log (t : ℝ)) ^ A := by ring
  have hS_diff : ∀ x : ℕ, 1 ≤ x → f (x : ZMod q) * ind (g x) = S x - S (x - 1) := by
    intro x hx
    have hIcc : Finset.Icc 1 x = insert x (Finset.Icc 1 (x - 1)) := by
      ext y
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnot : x ∉ Finset.Icc 1 (x - 1) := by
      simp only [Finset.mem_Icc]
      omega
    dsimp only [S]
    rw [hIcc, Finset.sum_insert hnot]
    ring
  intro L U hL hLU
  have hsum_eq :
      ∑ x ∈ Finset.Ioc L U, f (x : ZMod q) * ind (g x) / (x : ℝ) =
        ∑ x ∈ Finset.Ioc L U, (S x - S (x - 1)) / (x : ℝ) := by
    apply Finset.sum_congr rfl
    intro x hx
    simp only [Finset.mem_Ioc] at hx
    rw [hS_diff x (by omega)]
  rw [hsum_eq, abel_sum_Ioc S hLU]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hUpos : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hlogL_pos : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < L by omega))
  have hlogL_pow : 0 < (Real.log (L : ℝ)) ^ A := pow_pos hlogL_pos A
  have hMC : 0 ≤ M * C₀ := mul_nonneg hM.le hC₀
  have hterm_div : ∀ t : ℕ, L ≤ t →
      |S t| / (t : ℝ) ≤ M * C₀ / (Real.log (L : ℝ)) ^ A := by
    intro t ht
    have ht2 : 2 ≤ t := by omega
    have htpos : (0 : ℝ) < (t : ℝ) := by exact_mod_cast (show 0 < t by omega)
    have hlogt : Real.log (L : ℝ) ≤ Real.log (t : ℝ) :=
      Real.log_le_log hLpos (by exact_mod_cast ht)
    have hpow_le : (Real.log (L : ℝ)) ^ A ≤ (Real.log (t : ℝ)) ^ A :=
      pow_le_pow_left₀ hlogL_pos.le hlogt A
    calc |S t| / (t : ℝ)
        ≤ (M * C₀ * (t : ℝ) / (Real.log (t : ℝ)) ^ A) / (t : ℝ) :=
          div_le_div_of_nonneg_right (hS_bound t ht2) htpos.le
      _ = M * C₀ / (Real.log (t : ℝ)) ^ A := by
          field_simp [htpos.ne']
      _ ≤ M * C₀ / (Real.log (L : ℝ)) ^ A :=
          div_le_div_of_nonneg_left hMC hlogL_pow hpow_le
  have hSU : |S U / (U : ℝ)| ≤ M * C₀ / (Real.log (L : ℝ)) ^ A := by
    rw [abs_div, abs_of_pos hUpos]
    exact hterm_div U hLU
  have hSL : |S L / (L : ℝ)| ≤ M * C₀ / (Real.log (L : ℝ)) ^ A := by
    rw [abs_div, abs_of_pos hLpos]
    exact hterm_div L le_rfl
  have hSsum :
      |∑ x ∈ Finset.Ico L U, S x * (1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ))| ≤
        (M * C₀ / (Real.log (L : ℝ)) ^ A) * ((U : ℝ) / (L : ℝ)) := by
    calc |∑ x ∈ Finset.Ico L U, S x * (1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ))|
        ≤ ∑ x ∈ Finset.Ico L U, |S x * (1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Finset.Ico L U, (M * C₀ / (Real.log (L : ℝ)) ^ A) * (1 / (L : ℝ)) := by
          apply Finset.sum_le_sum
          intro x hx
          simp only [Finset.mem_Ico] at hx
          have hxpos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
          have hx1pos : (0 : ℝ) < ((x + 1 : ℕ) : ℝ) := by positivity
          have hdiff_eq : 1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ) =
              1 / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) := by
            push_cast
            field_simp
            ring
          have hdiff_pos : 0 < 1 / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)) := by positivity
          rw [hdiff_eq, abs_mul, abs_of_pos hdiff_pos]
          have h1 : |S x| / (x : ℝ) ≤ M * C₀ / (Real.log (L : ℝ)) ^ A := hterm_div x hx.1
          have h2 : 1 / ((x + 1 : ℕ) : ℝ) ≤ 1 / (L : ℝ) :=
            one_div_le_one_div_of_le hLpos (by exact_mod_cast (show L ≤ x + 1 by omega))
          calc |S x| * (1 / ((x : ℝ) * ((x + 1 : ℕ) : ℝ)))
              = (|S x| / (x : ℝ)) * (1 / ((x + 1 : ℕ) : ℝ)) := by ring
            _ ≤ (M * C₀ / (Real.log (L : ℝ)) ^ A) * (1 / (L : ℝ)) :=
                mul_le_mul h1 h2 (by positivity) (by positivity)
      _ = ((U - L : ℕ) : ℝ) * ((M * C₀ / (Real.log (L : ℝ)) ^ A) * (1 / (L : ℝ))) := by
          simp [Nat.card_Ico]
      _ ≤ (U : ℝ) * ((M * C₀ / (Real.log (L : ℝ)) ^ A) * (1 / (L : ℝ))) := by
          apply mul_le_mul_of_nonneg_right
          · exact_mod_cast Nat.sub_le U L
          · positivity
      _ = (M * C₀ / (Real.log (L : ℝ)) ^ A) * ((U : ℝ) / (L : ℝ)) := by ring
  calc |S U / (U : ℝ) - S L / (L : ℝ) +
          ∑ x ∈ Finset.Ico L U, S x * (1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ))|
      ≤ |S U / (U : ℝ) - S L / (L : ℝ)| +
          |∑ x ∈ Finset.Ico L U, S x * (1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ))| :=
        abs_add_le _ _
    _ ≤ (|S U / (U : ℝ)| + |S L / (L : ℝ)|) +
          |∑ x ∈ Finset.Ico L U, S x * (1 / (x : ℝ) - 1 / ((x + 1 : ℕ) : ℝ))| := by
        linarith [abs_sub (S U / (U : ℝ)) (S L / (L : ℝ))]
    _ ≤ (M * C₀ / (Real.log (L : ℝ)) ^ A + M * C₀ / (Real.log (L : ℝ)) ^ A) +
          (M * C₀ / (Real.log (L : ℝ)) ^ A) * ((U : ℝ) / (L : ℝ)) := by
        linarith
    _ = M * C₀ * (2 + (U : ℝ) / (L : ℝ)) / (Real.log (L : ℝ)) ^ A := by ring

/-- Normalization `P.norm` is idempotent because its slope is already odd. -/
lemma AffineForm.norm_norm (P : AffineForm) : P.norm.norm = P.norm := by
  have hodd : P.norm.a % 2 = 1 := P.norm_odd
  conv_lhs => unfold AffineForm.norm
  have hne : P.norm.a % 2 ≠ 0 := by omega
  simp [hne]

/-- For an odd-slope affine form `P(n) = a n + b`, comparing the harmonic sum of `g ∘ P`
on `(α, β]` against the harmonic sum of `g` on `(a α, a β]`. -/
theorem Hsum_affine_approx
    {g : ℕ → Bool} (heq : OddModEquidist g)
    (P : AffineForm) (hodd : P.a % 2 = 1) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ α₀ : ℝ, 2 ≤ α₀ ∧ ∀ α β : ℝ, α₀ ≤ α → α ≤ β → β ≤ 2 * α →
      |Hsum (fun n => ind (g (P.evalNat n))) α β -
        Hsum (fun x => ind (g x)) ((P.a : ℝ) * α) ((P.a : ℝ) * β)| ≤
        C / (Real.log α) ^ A := by
  let a : ℕ := P.a
  let b : ℤ := P.b
  have ha_pos : 0 < a := P.ha
  have ha_ge1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha_pos
  have : NeZero a := ⟨ha_pos.ne'⟩
  let f : ZMod a → ℝ := fun r => (if r = (b : ZMod a) then (a : ℝ) else 0) - 1
  have hf_sum : ∑ r : ZMod a, f r = 0 := by
    simp only [f, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card]
    ring
  have hf_bdd : ∀ r : ZMod a, |f r| ≤ (a : ℝ) := by
    intro r
    dsimp only [f]
    split_ifs
    · rw [abs_of_nonneg (by linarith)]
      linarith
    · rw [zero_sub, abs_neg, abs_one]
      exact ha_ge1
  obtain ⟨Ceq, hCeq, heq_bound⟩ :=
    oddMod_weighted_sum heq hodd f hf_sum (by positivity : (0 : ℝ) < (a : ℝ)) hf_bdd A
  let α₀ : ℝ := max (4 * ((b.natAbs : ℝ) + 1)) 16
  let C : ℝ := 8 * (b.natAbs : ℝ) * (A : ℝ) ^ A + Ceq * 6 * (2 : ℝ) ^ A
  refine ⟨C, by positivity, α₀, by simp only [α₀]; linarith [le_max_right (4 * ((b.natAbs : ℝ) + 1)) (16 : ℝ)], ?_⟩
  intro α β hα hαβ hβα
  have hα16 : 16 ≤ α := (le_max_right _ _).trans hα
  have hαb : 4 * ((b.natAbs : ℝ) + 1) ≤ α := (le_max_left _ _).trans hα
  have hαpos : 0 < α := by linarith
  have hβpos : 0 < β := by linarith
  have hlogα_pos : 0 < Real.log α := Real.log_pos (by linarith)
  have hb_abs : |(b : ℝ)| = (b.natAbs : ℝ) := by
    rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
  have hb_ge : -(b.natAbs : ℝ) ≤ (b : ℝ) := by linarith [neg_abs_le (b : ℝ), hb_abs]
  have hb_le : (b : ℝ) ≤ (b.natAbs : ℝ) := by linarith [le_abs_self (b : ℝ), hb_abs]
  have haα_ge_α : α ≤ (a : ℝ) * α := le_mul_of_one_le_left hαpos.le ha_ge1
  have haα_nn : 0 ≤ (a : ℝ) * α := by positivity
  have haαb_ge : (a : ℝ) * α / 2 ≤ (a : ℝ) * α + (b : ℝ) := by linarith
  have haαb_nn : 0 ≤ (a : ℝ) * α + (b : ℝ) := by linarith
  have haβ_ge_haα : (a : ℝ) * α ≤ (a : ℝ) * β := mul_le_mul_of_nonneg_left hαβ (Nat.cast_nonneg a)
  have haβb_nn : 0 ≤ (a : ℝ) * β + (b : ℝ) := by linarith
  -- Helper: on `Ioc ⌊α⌋ ⌊β⌋`, `P.eval n` is positive and `P.evalNat n = a * n + b`.
  have heval_pos : ∀ n ∈ Finset.Ioc (Nat.floor α) (Nat.floor β),
      (P.evalNat n : ℤ) = (a : ℤ) * (n : ℤ) + b ∧
      (a : ℝ) * α / 2 ≤ (P.evalNat n : ℝ) ∧
      α < (n : ℝ) := by
    intro n hn
    rw [mem_Ioc_floor_iff hαpos.le hβpos.le] at hn
    have han_ge : (a : ℝ) * α ≤ (a : ℝ) * (n : ℝ) :=
      mul_le_mul_of_nonneg_left hn.1.le (Nat.cast_nonneg a)
    have hP_real : (a : ℝ) * α / 2 ≤ (a : ℝ) * (n : ℝ) + (b : ℝ) := by linarith
    have hP_nonneg : (0 : ℤ) ≤ P.eval (n : ℤ) := by
      have h1 : (0 : ℝ) ≤ ((P.eval (n : ℤ) : ℤ) : ℝ) := by
        simp only [AffineForm.eval, Int.cast_add, Int.cast_mul, Int.cast_natCast]
        change 0 ≤ (a : ℝ) * (n : ℝ) + (b : ℝ)
        linarith
      exact_mod_cast h1
    have hcastZ : (P.evalNat n : ℤ) = (a : ℤ) * (n : ℤ) + b :=
      AffineForm.evalNat_cast_eq hP_nonneg
    have hcastR : (P.evalNat n : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by
      exact_mod_cast hcastZ
    exact ⟨hcastZ, by linarith, hn.1⟩
  -- Step 1: Replace `1 / n` by `a / P.evalNat n`.
  let T₁ : ℝ := ∑ n ∈ Finset.Ioc (Nat.floor α) (Nat.floor β),
    ind (g (P.evalNat n)) * ((a : ℝ) / (P.evalNat n : ℝ))
  have hstep1 : |Hsum (fun n => ind (g (P.evalNat n))) α β - T₁| ≤
      4 * (b.natAbs : ℝ) / α := by
    unfold Hsum
    rw [← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Ioc (Nat.floor α) (Nat.floor β),
            (ind (g (P.evalNat n)) / (n : ℝ) -
              ind (g (P.evalNat n)) * ((a : ℝ) / (P.evalNat n : ℝ)))|
        ≤ ∑ n ∈ Finset.Ioc (Nat.floor α) (Nat.floor β),
            |ind (g (P.evalNat n)) / (n : ℝ) -
              ind (g (P.evalNat n)) * ((a : ℝ) / (P.evalNat n : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ Finset.Ioc (Nat.floor α) (Nat.floor β),
            2 * (b.natAbs : ℝ) / (α * α) := by
          apply Finset.sum_le_sum
          intro n hn
          obtain ⟨hcastZ, hPge, hnα⟩ := heval_pos n hn
          have hcastR : (P.evalNat n : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by
            exact_mod_cast hcastZ
          have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
          have hP_pos : (0 : ℝ) < (P.evalNat n : ℝ) := by linarith
          have hdiff : ind (g (P.evalNat n)) / (n : ℝ) -
              ind (g (P.evalNat n)) * ((a : ℝ) / (P.evalNat n : ℝ)) =
              ind (g (P.evalNat n)) * ((b : ℝ) / ((n : ℝ) * (P.evalNat n : ℝ))) := by
            field_simp [hn_pos.ne', hP_pos.ne']
            rw [hcastR]
            ring
          rw [hdiff, abs_mul, abs_div, abs_of_pos (mul_pos hn_pos hP_pos), hb_abs]
          have hdenom : α * (α / 2) ≤ (n : ℝ) * (P.evalNat n : ℝ) := by
            have hPge2 : α / 2 ≤ (P.evalNat n : ℝ) := by linarith
            exact mul_le_mul hnα.le hPge2 (by positivity) (by positivity)
          calc |ind (g (P.evalNat n))| * ((b.natAbs : ℝ) / ((n : ℝ) * (P.evalNat n : ℝ)))
              ≤ 1 * ((b.natAbs : ℝ) / (α * (α / 2))) := by
                apply mul_le_mul (abs_ind_le_one _)
                · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hdenom
                · positivity
                · norm_num
            _ = 2 * (b.natAbs : ℝ) / (α * α) := by ring
      _ = (((Nat.floor β - Nat.floor α : ℕ) : ℝ)) * (2 * (b.natAbs : ℝ) / (α * α)) := by
          simp [Nat.card_Ioc]
      _ ≤ (2 * α) * (2 * (b.natAbs : ℝ) / (α * α)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard : ((Nat.floor β - Nat.floor α : ℕ) : ℝ) ≤ β := by
            calc ((Nat.floor β - Nat.floor α : ℕ) : ℝ)
                ≤ (Nat.floor β : ℝ) := by exact_mod_cast Nat.sub_le _ _
              _ ≤ β := Nat.floor_le hβpos.le
          linarith
      _ = 4 * (b.natAbs : ℝ) / α := by
          field_simp [hαpos.ne']
          ring
  -- Step 2: Reindex `T₁` via `x = P.evalNat n`.
  let φ : ℕ → ℝ := fun x =>
    if (x : ZMod a) = (b : ZMod a) then (a : ℝ) * ind (g x) / (x : ℝ) else 0
  have hT₁_eq : T₁ = ∑ x ∈ Finset.Ioc (Nat.floor ((a : ℝ) * α + (b : ℝ)))
      (Nat.floor ((a : ℝ) * β + (b : ℝ))), φ x := by
    have hfilt :
        ∑ x ∈ Finset.Ioc (Nat.floor ((a : ℝ) * α + (b : ℝ)))
          (Nat.floor ((a : ℝ) * β + (b : ℝ))), φ x =
        ∑ x ∈ (Finset.Ioc (Nat.floor ((a : ℝ) * α + (b : ℝ)))
          (Nat.floor ((a : ℝ) * β + (b : ℝ)))).filter (fun (x : ℕ) => (x : ZMod a) = (b : ZMod a)),
          (a : ℝ) * ind (g x) / (x : ℝ) := by
      rw [Finset.sum_filter]
    rw [hfilt]
    dsimp only [T₁]
    apply Finset.sum_nbij (fun n => P.evalNat n)
    · intro n hn
      obtain ⟨hcastZ, _, _⟩ := heval_pos n hn
      rw [mem_Ioc_floor_iff hαpos.le hβpos.le] at hn
      have hcastR : (P.evalNat n : ℝ) = (a : ℝ) * (n : ℝ) + (b : ℝ) := by exact_mod_cast hcastZ
      rw [Finset.mem_filter, mem_Ioc_floor_iff haαb_nn haβb_nn]
      have ha_posR : (0 : ℝ) < (a : ℝ) := by positivity
      have h1 : (a : ℝ) * α < (a : ℝ) * (n : ℝ) := mul_lt_mul_of_pos_left hn.1 ha_posR
      have h2 : (a : ℝ) * (n : ℝ) ≤ (a : ℝ) * β := mul_le_mul_of_nonneg_left hn.2 ha_posR.le
      refine ⟨⟨by linarith, by linarith⟩, ?_⟩
      have hZ : ((P.evalNat n : ℤ) : ZMod a) = (((a : ℤ) * (n : ℤ) + b : ℤ) : ZMod a) :=
        congrArg (Int.cast : ℤ → ZMod a) hcastZ
      simpa [Int.cast_add, Int.cast_mul] using hZ
    · intro n₁ hn₁ n₂ hn₂ hEq
      dsimp only at hEq
      have h1 := (heval_pos n₁ hn₁).1
      have h2 := (heval_pos n₂ hn₂).1
      have hZ : (a : ℤ) * (n₁ : ℤ) + b = (a : ℤ) * (n₂ : ℤ) + b := by
        rw [← h1, ← h2, hEq]
      have haZ : (a : ℤ) ≠ 0 := by exact_mod_cast ha_pos.ne'
      have : (n₁ : ℤ) = (n₂ : ℤ) := mul_left_cancel₀ haZ (by linarith)
      exact_mod_cast this
    · intro x hx
      rw [Finset.mem_coe, Finset.mem_filter, mem_Ioc_floor_iff haαb_nn haβb_nn] at hx
      obtain ⟨⟨hx_gt, hx_le⟩, hx_mod⟩ := hx
      have hdvd : (a : ℤ) ∣ (x : ℤ) - b := by
        have hsub : (((x : ℤ) - b : ℤ) : ZMod a) = 0 := by
          push_cast
          exact sub_eq_zero.mpr hx_mod
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd ((x : ℤ) - b) a).mp hsub
      obtain ⟨k, hk⟩ := hdvd
      have hxZ : (x : ℤ) = (a : ℤ) * k + b := by linarith
      have hxR : (x : ℝ) = (a : ℝ) * (k : ℝ) + (b : ℝ) := by exact_mod_cast hxZ
      have ha_posR : (0 : ℝ) < (a : ℝ) := by positivity
      have hk_gt : α < (k : ℝ) := lt_of_mul_lt_mul_left (by linarith : (a : ℝ) * α < (a : ℝ) * (k : ℝ)) ha_posR.le
      have hk_le : (k : ℝ) ≤ β := le_of_mul_le_mul_left (by linarith : (a : ℝ) * (k : ℝ) ≤ (a : ℝ) * β) ha_posR
      have hk_nn : 0 ≤ k := by
        have : (0 : ℝ) ≤ (k : ℝ) := by linarith
        exact_mod_cast this
      let n : ℕ := k.toNat
      have hn_cast : (n : ℤ) = k := Int.toNat_of_nonneg hk_nn
      have hn_castR : (n : ℝ) = (k : ℝ) := by exact_mod_cast hn_cast
      refine ⟨n, ?_, ?_⟩
      · rw [Finset.mem_coe, mem_Ioc_floor_iff hαpos.le hβpos.le]
        exact ⟨by linarith, by linarith⟩
      · unfold AffineForm.evalNat AffineForm.eval
        change (((a : ℤ) * (n : ℤ) + b).toNat) = x
        rw [hn_cast, ← hxZ]
        exact Int.toNat_natCast x
    · intro n _
      ring
  -- Step 3: Shift endpoints from `(a*α + b, a*β + b]` to `(a*α, a*β]`.
  let T₂ : ℝ := ∑ x ∈ Finset.Ioc (Nat.floor ((a : ℝ) * α)) (Nat.floor ((a : ℝ) * β)), φ x
  have hstep3 : |T₁ - T₂| ≤ 4 * (b.natAbs : ℝ) / α := by
    set L₁ := Nat.floor ((a : ℝ) * α + (b : ℝ))
    set U₁ := Nat.floor ((a : ℝ) * β + (b : ℝ))
    set L₂ := Nat.floor ((a : ℝ) * α)
    set U₂ := Nat.floor ((a : ℝ) * β)
    have hL₁U₁ : L₁ ≤ U₁ := Nat.floor_mono (by linarith)
    have hL₂U₂ : L₂ ≤ U₂ := Nat.floor_mono haβ_ge_haα
    have hT₁_sub : T₁ = (∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₁, φ x) := by
      rw [hT₁_eq, sum_Ioc_eq_sub_Ioc_zero φ hL₁U₁]
    have hT₂_sub : T₂ = (∑ x ∈ Finset.Ioc 0 U₂, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x) :=
      sum_Ioc_eq_sub_Ioc_zero φ hL₂U₂
    have hLdiff : max L₁ L₂ - min L₁ L₂ = b.natAbs := by
      have hZ : (L₁ : ℤ) = (L₂ : ℤ) + b := floor_add_int_eq (by positivity) haαb_nn
      omega
    have hUdiff : max U₁ U₂ - min U₁ U₂ = b.natAbs := by
      have hZ : (U₁ : ℤ) = (U₂ : ℤ) + b := floor_add_int_eq (by positivity) haβb_nn
      omega
    have hφ_bound : ∀ x : ℕ, min L₁ L₂ < x → |φ x| ≤ 2 / α := by
      intro x hx
      have hx_gt : (a : ℝ) * α / 2 < (x : ℝ) := by
        have hmin_le : min ((a : ℝ) * α + (b : ℝ)) ((a : ℝ) * α) < (x : ℝ) := by
          rcases le_total L₁ L₂ with h | h
          · rw [min_eq_left h] at hx
            have h1 : (a : ℝ) * α + (b : ℝ) < (x : ℝ) := (Nat.floor_lt haαb_nn).mp hx
            exact lt_of_le_of_lt (min_le_left _ _) h1
          · rw [min_eq_right h] at hx
            have h1 : (a : ℝ) * α < (x : ℝ) := (Nat.floor_lt (by positivity)).mp hx
            exact lt_of_le_of_lt (min_le_right _ _) h1
        have hmin_ge : (a : ℝ) * α / 2 ≤ min ((a : ℝ) * α + (b : ℝ)) ((a : ℝ) * α) :=
          le_min haαb_ge (by linarith)
        linarith
      have hxpos : (0 : ℝ) < (x : ℝ) := by linarith
      dsimp only [φ]
      split_ifs
      · rw [abs_div, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (a : ℝ)), abs_of_pos hxpos]
        calc (a : ℝ) * |ind (g x)| / (x : ℝ)
            ≤ (a : ℝ) * 1 / ((a : ℝ) * α / 2) :=
              div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left (abs_ind_le_one _) (by positivity))
                (by positivity) hx_gt.le
          _ = 2 / α := by field_simp [ha_pos.ne', hαpos.ne']
      · rw [abs_zero]
        positivity
    have hmin_LU : min L₁ L₂ ≤ min U₁ U₂ := min_le_min hL₁U₁ hL₂U₂
    have hboundU := abs_sum_Ioc_zero_sub_le (φ := φ) (m₁ := U₁) (m₂ := U₂) (B_val := 2 / α)
      (fun x hx _ => hφ_bound x (lt_of_le_of_lt hmin_LU hx))
    have hboundL := abs_sum_Ioc_zero_sub_le (φ := φ) (m₁ := L₁) (m₂ := L₂) (B_val := 2 / α)
      (fun x hx _ => hφ_bound x hx)
    rw [hUdiff] at hboundU
    rw [hLdiff] at hboundL
    rw [hT₁_sub, hT₂_sub]
    have hrearr :
        ((∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₁, φ x)) -
        ((∑ x ∈ Finset.Ioc 0 U₂, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x)) =
        ((∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 U₂, φ x)) -
        ((∑ x ∈ Finset.Ioc 0 L₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x)) := by ring
    rw [hrearr]
    calc |((∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 U₂, φ x)) -
            ((∑ x ∈ Finset.Ioc 0 L₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x))|
        ≤ |(∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 U₂, φ x)| +
            |(∑ x ∈ Finset.Ioc 0 L₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x)| := abs_sub _ _
      _ ≤ (b.natAbs : ℝ) * (2 / α) + (b.natAbs : ℝ) * (2 / α) := by linarith
      _ = 4 * (b.natAbs : ℝ) / α := by ring
  -- Step 4: Apply `oddMod_weighted_sum` to `T₂ - Hsum (ind ∘ g) (a*α) (a*β)`.
  have hstep4 : |T₂ - Hsum (fun x => ind (g x)) ((a : ℝ) * α) ((a : ℝ) * β)| ≤
      Ceq * 6 * (2 : ℝ) ^ A / (Real.log α) ^ A := by
    set L := Nat.floor ((a : ℝ) * α)
    set U := Nat.floor ((a : ℝ) * β)
    have hdiff_eq : T₂ - Hsum (fun x => ind (g x)) ((a : ℝ) * α) ((a : ℝ) * β) =
        ∑ x ∈ Finset.Ioc L U, f (x : ZMod a) * ind (g x) / (x : ℝ) := by
      dsimp only [T₂, Hsum, φ, f]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    rw [hdiff_eq]
    have hL2 : 2 ≤ L := (Nat.le_floor_iff haα_nn).mpr (by push_cast; linarith)
    have hLU : L ≤ U := Nat.floor_mono haβ_ge_haα
    have hLge : (a : ℝ) * α / 2 ≤ (L : ℝ) := by
      have := Nat.lt_floor_add_one ((a : ℝ) * α)
      linarith
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    have hUL_le : (U : ℝ) / (L : ℝ) ≤ 4 := by
      rw [div_le_iff₀ hLpos]
      have hUle : (U : ℝ) ≤ (a : ℝ) * β := Nat.floor_le (by positivity)
      have haβ_le : (a : ℝ) * β ≤ 2 * ((a : ℝ) * α) := by
        have := mul_le_mul_of_nonneg_left hβα (Nat.cast_nonneg a)
        linarith
      linarith
    have hlogL_ge : Real.log α / 2 ≤ Real.log (L : ℝ) := by
      have h1 : α / 4 ≤ (L : ℝ) := by linarith
      exact (log_div_four_ge_half_log hα16).trans (Real.log_le_log (by linarith) h1)
    have hlogL_pos : 0 < Real.log (L : ℝ) := by linarith
    have hpow_le : (Real.log α) ^ A ≤ (2 : ℝ) ^ A * (Real.log (L : ℝ)) ^ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlogα_pos.le (by linarith) A
    calc |∑ x ∈ Finset.Ioc L U, f (x : ZMod a) * ind (g x) / (x : ℝ)|
        ≤ Ceq * (2 + (U : ℝ) / (L : ℝ)) / (Real.log (L : ℝ)) ^ A := heq_bound L U hL2 hLU
      _ ≤ Ceq * 6 / (Real.log (L : ℝ)) ^ A := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_left (by linarith) hCeq
      _ ≤ Ceq * 6 * (2 : ℝ) ^ A / (Real.log α) ^ A := by
          rw [div_le_div_iff₀ (pow_pos hlogL_pos A) (pow_pos hlogα_pos A)]
          calc Ceq * 6 * (Real.log α) ^ A
              ≤ Ceq * 6 * ((2 : ℝ) ^ A * (Real.log (L : ℝ)) ^ A) :=
                mul_le_mul_of_nonneg_left hpow_le (by positivity)
            _ = Ceq * 6 * (2 : ℝ) ^ A * (Real.log (L : ℝ)) ^ A := by ring
  -- Combine Steps 1, 3, and 4.
  have hinv : 1 / α ≤ ((A : ℝ) ^ A) / (Real.log α) ^ A :=
    inv_le_pow_div_log_pow A (by linarith)
  have h8 : 8 * (b.natAbs : ℝ) / α ≤ 8 * (b.natAbs : ℝ) * (A : ℝ) ^ A / (Real.log α) ^ A := by
    calc 8 * (b.natAbs : ℝ) / α
        = 8 * (b.natAbs : ℝ) * (1 / α) := by ring
      _ ≤ 8 * (b.natAbs : ℝ) * (((A : ℝ) ^ A) / (Real.log α) ^ A) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = 8 * (b.natAbs : ℝ) * (A : ℝ) ^ A / (Real.log α) ^ A := by ring
  calc |Hsum (fun n => ind (g (P.evalNat n))) α β -
          Hsum (fun x => ind (g x)) ((a : ℝ) * α) ((a : ℝ) * β)|
      = |(Hsum (fun n => ind (g (P.evalNat n))) α β - T₁) + (T₁ - T₂) +
          (T₂ - Hsum (fun x => ind (g x)) ((a : ℝ) * α) ((a : ℝ) * β))| := by ring_nf
    _ ≤ |Hsum (fun n => ind (g (P.evalNat n))) α β - T₁| + |T₁ - T₂| +
          |T₂ - Hsum (fun x => ind (g x)) ((a : ℝ) * α) ((a : ℝ) * β)| := by
        linarith [abs_add_le (Hsum (fun n => ind (g (P.evalNat n))) α β - T₁) (T₁ - T₂),
          abs_add_le ((Hsum (fun n => ind (g (P.evalNat n))) α β - T₁) + (T₁ - T₂))
            (T₂ - Hsum (fun x => ind (g x)) ((a : ℝ) * α) ((a : ℝ) * β))]
    _ ≤ 4 * (b.natAbs : ℝ) / α + 4 * (b.natAbs : ℝ) / α +
          Ceq * 6 * (2 : ℝ) ^ A / (Real.log α) ^ A := by linarith
    _ = 8 * (b.natAbs : ℝ) / α + Ceq * 6 * (2 : ℝ) ^ A / (Real.log α) ^ A := by ring
    _ ≤ 8 * (b.natAbs : ℝ) * (A : ℝ) ^ A / (Real.log α) ^ A +
          Ceq * 6 * (2 : ℝ) ^ A / (Real.log α) ^ A := by linarith
    _ = C / (Real.log α) ^ A := by simp only [C]; ring

/-- Comparing `fluxR (ind ∘ g ∘ P)` against `fluxR (ind ∘ g)` at scale `P.norm.a * X`. -/
theorem fluxR_affine_approx
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P : AffineForm) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |fluxR (fun n => ind (g (P.evalNat n))) X -
        fluxR (fun x => ind (g x)) ((P.norm.a : ℝ) * X)| ≤
        C / (Real.log X) ^ A := by
  obtain ⟨N₀, hN₀⟩ := AffineForm.same_norm_eventually_eq hdef P.norm_norm.symm
  obtain ⟨C₁, hC₁, α₀, hα₀, happrox⟩ := Hsum_affine_approx heq P.norm P.norm_odd A
  refine ⟨C₁ * ((2 : ℝ) ^ A + 1), by positivity, max (max (2 * (N₀ : ℝ)) (2 * α₀)) 16,
    by linarith [le_max_right (max (2 * (N₀ : ℝ)) (2 * α₀)) (16 : ℝ)], ?_⟩
  intro X hX
  have hXN : 2 * (N₀ : ℝ) ≤ X :=
    (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXα : 2 * α₀ ≤ X :=
    (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hnorm_eq : fluxR (fun n => ind (g (P.evalNat n))) X =
      fluxR (fun n => ind (g (P.norm.evalNat n))) X := by
    apply fluxR_congr_tail _ hXN
    intro n hn
    rw [hN₀ n hn]
  rw [hnorm_eq]
  unfold fluxR
  have h1 := happrox (X / 2) X (by linarith) (by linarith) (by linarith)
  have h2 := happrox X (3 * X / 2) (by linarith) (by linarith) (by linarith)
  have hmul1 : (P.norm.a : ℝ) * (X / 2) = (P.norm.a : ℝ) * X / 2 := by ring
  have hmul2 : (P.norm.a : ℝ) * (3 * X / 2) = 3 * ((P.norm.a : ℝ) * X) / 2 := by ring
  rw [hmul1] at h1
  rw [hmul2] at h2
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlogHalf_ge : Real.log X / 2 ≤ Real.log (X / 2) := by
    exact (log_div_four_ge_half_log hX16).trans
      (Real.log_le_log (by linarith) (by linarith))
  have hlogHalf_pos : 0 < Real.log (X / 2) := by linarith
  have hpow_le : (Real.log X) ^ A ≤ (2 : ℝ) ^ A * (Real.log (X / 2)) ^ A := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlogX_pos.le (by linarith) A
  have h1' :
      |Hsum (fun n => ind (g (P.norm.evalNat n))) (X / 2) X -
        Hsum (fun x => ind (g x)) ((P.norm.a : ℝ) * X / 2) ((P.norm.a : ℝ) * X)| ≤
      C₁ * (2 : ℝ) ^ A / (Real.log X) ^ A := by
    calc _ ≤ C₁ / (Real.log (X / 2)) ^ A := h1
      _ ≤ C₁ * (2 : ℝ) ^ A / (Real.log X) ^ A := by
          rw [div_le_div_iff₀ (pow_pos hlogHalf_pos A) (pow_pos hlogX_pos A)]
          calc C₁ * (Real.log X) ^ A
              ≤ C₁ * ((2 : ℝ) ^ A * (Real.log (X / 2)) ^ A) :=
                mul_le_mul_of_nonneg_left hpow_le hC₁
            _ = C₁ * (2 : ℝ) ^ A * (Real.log (X / 2)) ^ A := by ring
  have hrearr :
      (Hsum (fun n => ind (g (P.norm.evalNat n))) (X / 2) X -
        Hsum (fun n => ind (g (P.norm.evalNat n))) X (3 * X / 2)) -
      (Hsum (fun x => ind (g x)) ((P.norm.a : ℝ) * X / 2) ((P.norm.a : ℝ) * X) -
        Hsum (fun x => ind (g x)) ((P.norm.a : ℝ) * X) (3 * ((P.norm.a : ℝ) * X) / 2)) =
      (Hsum (fun n => ind (g (P.norm.evalNat n))) (X / 2) X -
        Hsum (fun x => ind (g x)) ((P.norm.a : ℝ) * X / 2) ((P.norm.a : ℝ) * X)) -
      (Hsum (fun n => ind (g (P.norm.evalNat n))) X (3 * X / 2) -
        Hsum (fun x => ind (g x)) ((P.norm.a : ℝ) * X) (3 * ((P.norm.a : ℝ) * X) / 2)) := by
    ring
  rw [hrearr]
  calc _ ≤ |Hsum (fun n => ind (g (P.norm.evalNat n))) (X / 2) X -
              Hsum (fun x => ind (g x)) ((P.norm.a : ℝ) * X / 2) ((P.norm.a : ℝ) * X)| +
           |Hsum (fun n => ind (g (P.norm.evalNat n))) X (3 * X / 2) -
              Hsum (fun x => ind (g x)) ((P.norm.a : ℝ) * X) (3 * ((P.norm.a : ℝ) * X) / 2)| :=
        abs_sub _ _
    _ ≤ C₁ * (2 : ℝ) ^ A / (Real.log X) ^ A + C₁ / (Real.log X) ^ A := by linarith
    _ = C₁ * ((2 : ℝ) ^ A + 1) / (Real.log X) ^ A := by ring

lemma shortcutStep_of_even {m : ℕ} (hm : m % 2 = 0) : shortcutStep m = m / 2 := by
  have h1 : (shortcutStep m : ℤ) = T (m : ℤ) := (T_natCast m).symm
  have h2 : T (m : ℤ) = (m : ℤ) / 2 := T_of_even (by omega)
  omega

lemma shortcutStep_of_odd {m : ℕ} (hm : m % 2 = 1) : shortcutStep m = (3 * m + 1) / 2 := by
  have h1 : (shortcutStep m : ℤ) = T (m : ℤ) := (T_natCast m).symm
  have h2 : T (m : ℤ) = (3 * (m : ℤ) + 1) / 2 := T_of_odd (by omega)
  omega

/-- Comparing `R_g(Z) - R_g(Y)` for large `Y ≤ Z ≤ K * Y` via even cancellation,
the odd substitution `y = (3m+1)/2 ≡ 2 (mod 3)`, and `OddModEquidist g` at `q = 3`. -/
theorem fluxR_scale_diff
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (K : ℝ) (hK : 1 ≤ K) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ Y₀ : ℝ, 2 ≤ Y₀ ∧ ∀ Y Z : ℝ, Y₀ ≤ Y → Y ≤ Z → Z ≤ K * Y →
      |fluxR (fun x => ind (g x)) Z - fluxR (fun x => ind (g x)) Y| ≤
        C / (Real.log Y) ^ A := by
  obtain ⟨D₀, hD₀⟩ := hdef
  let f₃ : ZMod 3 → ℝ := fun r => (if r = (2 : ZMod 3) then (3 : ℝ) else 0) - 1
  have hf₃_sum : ∑ r : ZMod 3, f₃ r = 0 := by
    simp only [f₃, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, ZMod.card]
    norm_num
  have hf₃_bdd : ∀ r : ZMod 3, |f₃ r| ≤ 3 := by
    intro r
    dsimp only [f₃]
    split_ifs <;> norm_num
  obtain ⟨C₃, hC₃, heq₃⟩ :=
    oddMod_weighted_sum heq (q := 3) (by decide) f₃ hf₃_sum (by norm_num : (0 : ℝ) < 3) hf₃_bdd A
  let Y₀ : ℝ := max ((D₀ : ℝ) + 1) 4
  let C : ℝ := (3 * K + 4) * (A : ℝ) ^ A + C₃ * (2 + 3 / 2 * K)
  refine ⟨C, by positivity, Y₀, by simp only [Y₀]; linarith [le_max_right ((D₀ : ℝ) + 1) (4 : ℝ)], ?_⟩
  intro Y Z hY hYZ hZK
  have hY4 : 4 ≤ Y := (le_max_right _ _).trans hY
  have hYD : (D₀ : ℝ) + 1 ≤ Y := (le_max_left _ _).trans hY
  have hYpos : 0 < Y := by linarith
  have hZpos : 0 < Z := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  -- Express `fluxR Z - fluxR Y` via the exact 3-interval identity and split `Ioc ⌊Y⌋ ⌊Z⌋` by parity.
  rw [fluxR_sub_fluxR (fun x => ind (g x)) hYpos.le hYZ]
  have hsplit : Hsum (fun x => ind (g x)) Y Z =
      (∑ m ∈ (Finset.Ioc (Nat.floor Y) (Nat.floor Z)).filter (fun m => m % 2 = 0),
        ind (g m) / (m : ℝ)) +
      (∑ m ∈ (Finset.Ioc (Nat.floor Y) (Nat.floor Z)).filter (fun m => m % 2 = 1),
        ind (g m) / (m : ℝ)) := by
    unfold Hsum
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.Ioc (Nat.floor Y) (Nat.floor Z))
      (fun m => m % 2 = 0)]
    congr 1
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext m
    simp only [Finset.mem_filter]
    exact and_congr_right (fun _ => by omega)
  -- Part 1: Exact even cancellation.
  have heven :
      2 * (∑ m ∈ (Finset.Ioc (Nat.floor Y) (Nat.floor Z)).filter (fun m => m % 2 = 0),
        ind (g m) / (m : ℝ)) =
      Hsum (fun x => ind (g x)) (Y / 2) (Z / 2) := by
    rw [Finset.mul_sum]
    unfold Hsum
    apply Finset.sum_nbij (fun m => m / 2)
    · intro m hm
      rw [Finset.mem_filter, mem_Ioc_floor_iff hYpos.le hZpos.le] at hm
      rw [mem_Ioc_floor_iff (by linarith) (by linarith)]
      have hm2 : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show m = 2 * (m / 2) by omega)
      constructor <;> linarith
    · intro m₁ hm₁ m₂ hm₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
      dsimp only at hEq
      omega
    · intro k hk
      rw [Finset.mem_coe, mem_Ioc_floor_iff (by linarith) (by linarith)] at hk
      refine ⟨2 * k, ?_, by dsimp only; omega⟩
      rw [Finset.mem_coe, Finset.mem_filter, mem_Ioc_floor_iff hYpos.le hZpos.le]
      push_cast
      exact ⟨⟨by linarith, by linarith⟩, by omega⟩
    · intro m hm
      rw [Finset.mem_filter, mem_Ioc_floor_iff hYpos.le hZpos.le] at hm
      have hmD : D₀ ≤ m := by
        have : (D₀ : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this.le
      have hg : g (m / 2) = g m := by
        rw [← shortcutStep_of_even hm.2]
        exact hD₀ m hmD
      have hm2 : (m : ℝ) = 2 * ((m / 2 : ℕ) : ℝ) := by
        exact_mod_cast (show m = 2 * (m / 2) by omega)
      dsimp only
      rw [hg, hm2]
      ring
  -- Part 2: Exact odd substitution `y = (3m+1)/2 ≡ 2 (mod 3)`.
  let S_odd : Finset ℕ :=
    (Finset.Ioc (Nat.floor (3 * Y / 2 + 1 / 2)) (Nat.floor (3 * Z / 2 + 1 / 2))).filter
      (fun y => y % 3 = 2)
  have hodd_subst :
      2 * (∑ m ∈ (Finset.Ioc (Nat.floor Y) (Nat.floor Z)).filter (fun m => m % 2 = 1),
        ind (g m) / (m : ℝ)) =
      ∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1) := by
    rw [Finset.mul_sum]
    apply Finset.sum_nbij (fun m => (3 * m + 1) / 2)
    · intro m hm
      rw [Finset.mem_filter, mem_Ioc_floor_iff hYpos.le hZpos.le] at hm
      rw [Finset.mem_filter, mem_Ioc_floor_iff (by linarith) (by linarith)]
      have hy : 2 * (((3 * m + 1) / 2 : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by
        exact_mod_cast (show 2 * ((3 * m + 1) / 2) = 3 * m + 1 by omega)
      exact ⟨⟨by linarith, by linarith⟩, by omega⟩
    · intro m₁ hm₁ m₂ hm₂ hEq
      rw [Finset.mem_coe, Finset.mem_filter] at hm₁ hm₂
      dsimp only at hEq
      omega
    · intro y hy
      rw [Finset.mem_coe, Finset.mem_filter, mem_Ioc_floor_iff (by linarith) (by linarith)] at hy
      let m : ℕ := (2 * y - 1) / 3
      have hm3 : 3 * m = 2 * y - 1 := by omega
      have hmod1 : m % 2 = 1 := by omega
      have hback : (3 * m + 1) / 2 = y := by omega
      have hmR : 3 * (m : ℝ) = 2 * (y : ℝ) - 1 := by
        have hy1 : 1 ≤ 2 * y := by omega
        have : (3 * m : ℕ) + 1 = 2 * y := by omega
        have hcast : (3 : ℝ) * (m : ℝ) + 1 = 2 * (y : ℝ) := by exact_mod_cast this
        linarith
      refine ⟨m, ?_, hback⟩
      rw [Finset.mem_coe, Finset.mem_filter, mem_Ioc_floor_iff hYpos.le hZpos.le]
      exact ⟨⟨by linarith, by linarith⟩, hmod1⟩
    · intro m hm
      rw [Finset.mem_filter, mem_Ioc_floor_iff hYpos.le hZpos.le] at hm
      have hmD : D₀ ≤ m := by
        have : (D₀ : ℝ) < (m : ℝ) := by linarith
        exact_mod_cast this.le
      have hg : g ((3 * m + 1) / 2) = g m := by
        rw [← shortcutStep_of_odd hm.2]
        exact hD₀ m hmD
      have hy : 2 * (((3 * m + 1) / 2 : ℕ) : ℝ) - 1 = 3 * (m : ℝ) := by
        have h1 : 2 * ((3 * m + 1) / 2) = 3 * m + 1 := by omega
        have h2 : 2 * (((3 * m + 1) / 2 : ℕ) : ℝ) = 3 * (m : ℝ) + 1 := by exact_mod_cast h1
        linarith
      rw [hg, hy]
      ring
  have hdiff_reduced :
      2 * Hsum (fun x => ind (g x)) Y Z -
        Hsum (fun x => ind (g x)) (Y / 2) (Z / 2) -
        Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2) =
      (∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1)) -
        Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2) := by
    rw [hsplit]
    linarith [heven, hodd_subst]
  rw [hdiff_reduced]
  -- Part 3: Replace `6 / (2y - 1)` by `3 / y`.
  let T₁ : ℝ := ∑ y ∈ S_odd, 3 * ind (g y) / (y : ℝ)
  have hweight :
      |(∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1)) - T₁| ≤ 3 * K / Y := by
    dsimp only [T₁]
    rw [← Finset.sum_sub_distrib]
    calc |∑ y ∈ S_odd, (6 * ind (g y) / (2 * (y : ℝ) - 1) - 3 * ind (g y) / (y : ℝ))|
        ≤ ∑ y ∈ S_odd, |6 * ind (g y) / (2 * (y : ℝ) - 1) - 3 * ind (g y) / (y : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _y ∈ S_odd, 4 / (3 * Y * Y) := by
          apply Finset.sum_le_sum
          intro y hy
          rw [Finset.mem_filter, mem_Ioc_floor_iff (by linarith) (by linarith)] at hy
          have hy_ge : 3 * Y / 2 < (y : ℝ) := by linarith
          have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
          have h2y1_ge : (y : ℝ) ≤ 2 * (y : ℝ) - 1 := by linarith
          have h2y1_pos : (0 : ℝ) < 2 * (y : ℝ) - 1 := by linarith
          have hdiff : 6 * ind (g y) / (2 * (y : ℝ) - 1) - 3 * ind (g y) / (y : ℝ) =
              ind (g y) * (3 / ((y : ℝ) * (2 * (y : ℝ) - 1))) := by
            field_simp [h2y1_pos.ne', hy_pos.ne']
            ring
          rw [hdiff, abs_mul,
            abs_of_pos (show (0 : ℝ) < 3 / ((y : ℝ) * (2 * (y : ℝ) - 1)) by positivity)]
          have hdenom : (3 * Y / 2) * (3 * Y / 2) ≤ (y : ℝ) * (2 * (y : ℝ) - 1) := by
            nlinarith
          calc |ind (g y)| * (3 / ((y : ℝ) * (2 * (y : ℝ) - 1)))
              ≤ 1 * (3 / ((3 * Y / 2) * (3 * Y / 2))) := by
                apply mul_le_mul (abs_ind_le_one _)
                · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) hdenom
                · positivity
                · norm_num
            _ = 4 / (3 * Y * Y) := by
                field_simp [hYpos.ne']
                ring
      _ = (S_odd.card : ℝ) * (4 / (3 * Y * Y)) := by simp
      _ ≤ (2 * K * Y) * (4 / (3 * Y * Y)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have hcard1 : S_odd.card ≤ Nat.floor (3 * Z / 2 + 1 / 2) := by
            calc S_odd.card
                ≤ (Finset.Ioc (Nat.floor (3 * Y / 2 + 1 / 2))
                    (Nat.floor (3 * Z / 2 + 1 / 2))).card := Finset.card_filter_le _ _
              _ = Nat.floor (3 * Z / 2 + 1 / 2) - Nat.floor (3 * Y / 2 + 1 / 2) := by
                  simp [Nat.card_Ioc]
              _ ≤ Nat.floor (3 * Z / 2 + 1 / 2) := Nat.sub_le _ _
          have hcard2 : (S_odd.card : ℝ) ≤ 3 * Z / 2 + 1 / 2 :=
            (by exact_mod_cast hcard1 : (S_odd.card : ℝ) ≤ _).trans (Nat.floor_le (by linarith))
          nlinarith
      _ ≤ 3 * K / Y := by
          have h8 : (2 * K * Y) * (4 / (3 * Y * Y)) = 8 * K / (3 * Y) := by
            field_simp [hYpos.ne']
            ring
          rw [h8]
          have : 8 * K / (3 * Y) ≤ 9 * K / (3 * Y) := by
            apply div_le_div_of_nonneg_right _ (by positivity)
            linarith
          linarith [show 9 * K / (3 * Y) = 3 * K / Y by ring]
  -- Part 4: Shift endpoints from `3*Y/2 + 1/2, 3*Z/2 + 1/2` to `3*Y/2, 3*Z/2`.
  let φ : ℕ → ℝ := fun y => if y % 3 = 2 then 3 * ind (g y) / (y : ℝ) else 0
  let T₂ : ℝ := ∑ y ∈ Finset.Ioc (Nat.floor (3 * Y / 2)) (Nat.floor (3 * Z / 2)), φ y
  have hT₁_φ : T₁ = ∑ y ∈ Finset.Ioc (Nat.floor (3 * Y / 2 + 1 / 2))
      (Nat.floor (3 * Z / 2 + 1 / 2)), φ y := by
    dsimp only [T₁, S_odd, φ]
    rw [Finset.sum_filter]
  have hshift : |T₁ - T₂| ≤ 4 / Y := by
    set L₁ := Nat.floor (3 * Y / 2 + 1 / 2)
    set U₁ := Nat.floor (3 * Z / 2 + 1 / 2)
    set L₂ := Nat.floor (3 * Y / 2)
    set U₂ := Nat.floor (3 * Z / 2)
    have hL₁U₁ : L₁ ≤ U₁ := Nat.floor_mono (by linarith)
    have hL₂U₂ : L₂ ≤ U₂ := Nat.floor_mono (by linarith)
    have hL₂_le_L₁ : L₂ ≤ L₁ := Nat.floor_mono (by linarith)
    have hU₂_le_U₁ : U₂ ≤ U₁ := Nat.floor_mono (by linarith)
    have hL₁_le : L₁ ≤ L₂ + 1 := floor_add_half_le (by linarith)
    have hU₁_le : U₁ ≤ U₂ + 1 := floor_add_half_le (by linarith)
    have hφ_bound : ∀ y : ℕ, L₂ < y → |φ y| ≤ 2 / Y := by
      intro y hy
      have hy_gt : 3 * Y / 2 < (y : ℝ) := (Nat.floor_lt (by linarith)).mp hy
      have hy_pos : (0 : ℝ) < (y : ℝ) := by linarith
      dsimp only [φ]
      split_ifs
      · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_of_pos hy_pos]
        calc 3 * |ind (g y)| / (y : ℝ)
            ≤ 3 * 1 / (3 * Y / 2) :=
              div_le_div₀ (by norm_num) (mul_le_mul_of_nonneg_left (abs_ind_le_one _) (by norm_num))
                (by positivity) hy_gt.le
          _ = 2 / Y := by field_simp [hYpos.ne']
      · rw [abs_zero]
        positivity
    have hboundU := abs_sum_Ioc_zero_sub_le (φ := φ) (m₁ := U₁) (m₂ := U₂) (B_val := 2 / Y)
      (fun y hy _ => hφ_bound y (lt_of_le_of_lt (by rw [min_eq_right hU₂_le_U₁]; exact hL₂U₂) hy))
    have hboundL := abs_sum_Ioc_zero_sub_le (φ := φ) (m₁ := L₁) (m₂ := L₂) (B_val := 2 / Y)
      (fun y hy _ => hφ_bound y (by rw [min_eq_right hL₂_le_L₁] at hy; exact hy))
    have hUdiff : ((max U₁ U₂ - min U₁ U₂ : ℕ) : ℝ) ≤ 1 := by
      rw [max_eq_left hU₂_le_U₁, min_eq_right hU₂_le_U₁]
      exact_mod_cast (show U₁ - U₂ ≤ 1 by omega)
    have hLdiff : ((max L₁ L₂ - min L₁ L₂ : ℕ) : ℝ) ≤ 1 := by
      rw [max_eq_left hL₂_le_L₁, min_eq_right hL₂_le_L₁]
      exact_mod_cast (show L₁ - L₂ ≤ 1 by omega)
    rw [hT₁_φ, sum_Ioc_eq_sub_Ioc_zero φ hL₁U₁]
    dsimp only [T₂]
    rw [sum_Ioc_eq_sub_Ioc_zero φ hL₂U₂]
    have hrearr :
        ((∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₁, φ x)) -
        ((∑ x ∈ Finset.Ioc 0 U₂, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x)) =
        ((∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 U₂, φ x)) -
        ((∑ x ∈ Finset.Ioc 0 L₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x)) := by ring
    rw [hrearr]
    have hBU : |(∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 U₂, φ x)| ≤ 2 / Y := by
      calc _ ≤ ((max U₁ U₂ - min U₁ U₂ : ℕ) : ℝ) * (2 / Y) := hboundU
        _ ≤ 1 * (2 / Y) := mul_le_mul_of_nonneg_right hUdiff (by positivity)
        _ = 2 / Y := one_mul _
    have hBL : |(∑ x ∈ Finset.Ioc 0 L₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x)| ≤ 2 / Y := by
      calc _ ≤ ((max L₁ L₂ - min L₁ L₂ : ℕ) : ℝ) * (2 / Y) := hboundL
        _ ≤ 1 * (2 / Y) := mul_le_mul_of_nonneg_right hLdiff (by positivity)
        _ = 2 / Y := one_mul _
    calc _ ≤ |(∑ x ∈ Finset.Ioc 0 U₁, φ x) - (∑ x ∈ Finset.Ioc 0 U₂, φ x)| +
             |(∑ x ∈ Finset.Ioc 0 L₁, φ x) - (∑ x ∈ Finset.Ioc 0 L₂, φ x)| := abs_sub _ _
      _ ≤ 2 / Y + 2 / Y := by linarith
      _ = 4 / Y := by ring
  -- Part 5: Apply `oddMod_weighted_sum` at modulus `q = 3`.
  have hmod3 : |T₂ - Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2)| ≤
      C₃ * (2 + 3 / 2 * K) / (Real.log Y) ^ A := by
    set L := Nat.floor (3 * Y / 2)
    set U := Nat.floor (3 * Z / 2)
    have hdiff_eq : T₂ - Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2) =
        ∑ y ∈ Finset.Ioc L U, f₃ (y : ZMod 3) * ind (g y) / (y : ℝ) := by
      dsimp only [T₂, Hsum, φ, f₃]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro y _
      have hiff : y % 3 = 2 ↔ (y : ZMod 3) = (2 : ZMod 3) := by
        have h := ZMod.natCast_eq_natCast_iff' y 2 3
        simpa using h.symm
      by_cases h2 : y % 3 = 2
      · rw [ite_eq_left h2, ite_eq_left (hiff.mp h2)]
        ring
      · rw [ite_eq_right h2, ite_eq_right (fun hc => h2 (hiff.mpr hc))]
        ring
    rw [hdiff_eq]
    have hL2 : 2 ≤ L := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
    have hLU : L ≤ U := Nat.floor_mono (by linarith)
    have hLgeY : Y ≤ (L : ℝ) := by
      have := Nat.lt_floor_add_one (3 * Y / 2)
      linarith
    have hLpos : (0 : ℝ) < (L : ℝ) := by linarith
    have hUL_le : (U : ℝ) / (L : ℝ) ≤ 3 / 2 * K := by
      rw [div_le_iff₀ hLpos]
      have hUle : (U : ℝ) ≤ 3 * Z / 2 := Nat.floor_le (by linarith)
      nlinarith
    have hlog_le : Real.log Y ≤ Real.log (L : ℝ) := Real.log_le_log hYpos hLgeY
    have hpow_le : (Real.log Y) ^ A ≤ (Real.log (L : ℝ)) ^ A :=
      pow_le_pow_left₀ hlogY_pos.le hlog_le A
    calc |∑ y ∈ Finset.Ioc L U, f₃ (y : ZMod 3) * ind (g y) / (y : ℝ)|
        ≤ C₃ * (2 + (U : ℝ) / (L : ℝ)) / (Real.log (L : ℝ)) ^ A := heq₃ L U hL2 hLU
      _ ≤ C₃ * (2 + 3 / 2 * K) / (Real.log (L : ℝ)) ^ A := by
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
      _ ≤ C₃ * (2 + 3 / 2 * K) / (Real.log Y) ^ A :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hlogY_pos A) hpow_le
  -- Combine Parts 3, 4, 5.
  have hinv : 1 / Y ≤ ((A : ℝ) ^ A) / (Real.log Y) ^ A :=
    inv_le_pow_div_log_pow A (by linarith)
  have herr_inv : (3 * K + 4) / Y ≤ (3 * K + 4) * (A : ℝ) ^ A / (Real.log Y) ^ A := by
    calc (3 * K + 4) / Y
        = (3 * K + 4) * (1 / Y) := by ring
      _ ≤ (3 * K + 4) * (((A : ℝ) ^ A) / (Real.log Y) ^ A) :=
          mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = (3 * K + 4) * (A : ℝ) ^ A / (Real.log Y) ^ A := by ring
  calc |(∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1)) -
          Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2)|
      = |((∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1)) - T₁) + (T₁ - T₂) +
          (T₂ - Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2))| := by ring_nf
    _ ≤ |(∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1)) - T₁| + |T₁ - T₂| +
          |T₂ - Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2)| := by
        linarith [abs_add_le ((∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1)) - T₁) (T₁ - T₂),
          abs_add_le (((∑ y ∈ S_odd, 6 * ind (g y) / (2 * (y : ℝ) - 1)) - T₁) + (T₁ - T₂))
            (T₂ - Hsum (fun x => ind (g x)) (3 * Y / 2) (3 * Z / 2))]
    _ ≤ 3 * K / Y + 4 / Y + C₃ * (2 + 3 / 2 * K) / (Real.log Y) ^ A := by linarith
    _ = (3 * K + 4) / Y + C₃ * (2 + 3 / 2 * K) / (Real.log Y) ^ A := by ring
    _ ≤ (3 * K + 4) * (A : ℝ) ^ A / (Real.log Y) ^ A +
          C₃ * (2 + 3 / 2 * K) / (Real.log Y) ^ A := by linarith
    _ = C / (Real.log Y) ^ A := by simp only [C]; ring

/-- Hart's flux cancellation `(3)`: `R_{g ∘ P}(X) - R_{g ∘ Q}(X) = O_A((log X)^{-A})`. -/
theorem flux_cancellation
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |fluxR (fun n => ind (g (P.evalNat n))) X -
        fluxR (fun n => ind (g (Q.evalNat n))) X| ≤
        C / (Real.log X) ^ A := by
  obtain ⟨CP, hCP, XP, hXP, hP⟩ := fluxR_affine_approx hdef heq P A
  obtain ⟨CQ, hCQ, XQ, hXQ, hQ⟩ := fluxR_affine_approx hdef heq Q A
  let a₁ : ℕ := P.norm.a
  let a₂ : ℕ := Q.norm.a
  have ha₁ : 0 < a₁ := P.norm.ha
  have ha₂ : 0 < a₂ := Q.norm.ha
  let K : ℝ := (max a₁ a₂ : ℝ) / (min a₁ a₂ : ℝ)
  have hmin_pos : (0 : ℝ) < (min a₁ a₂ : ℝ) := by exact_mod_cast lt_min ha₁ ha₂
  have hK : 1 ≤ K := by
    dsimp only [K]
    rw [one_le_div hmin_pos]
    exact_mod_cast min_le_max
  obtain ⟨CS, hCS, YS, hYS, hS⟩ := fluxR_scale_diff hdef heq K hK A
  refine ⟨CP + CQ + CS, by positivity, max (max XP XQ) YS,
    by linarith [hYS, le_max_right (max XP XQ) YS], ?_⟩
  intro X hX
  have hXP' : XP ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hXQ' : XQ ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hXS' : YS ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  let Y : ℝ := (min a₁ a₂ : ℝ) * X
  let Z : ℝ := (max a₁ a₂ : ℝ) * X
  have hmin_ge1 : (1 : ℝ) ≤ (min a₁ a₂ : ℝ) := by
    have : 1 ≤ min a₁ a₂ := le_min ha₁ ha₂
    exact_mod_cast this
  have hYgeX : X ≤ Y := by dsimp only [Y]; nlinarith
  have hYgeYS : YS ≤ Y := hXS'.trans hYgeX
  have hYZ : Y ≤ Z := by
    dsimp only [Y, Z]
    have : (min a₁ a₂ : ℝ) ≤ (max a₁ a₂ : ℝ) := by exact_mod_cast min_le_max
    nlinarith
  have hZK : Z ≤ K * Y := by
    dsimp only [Y, Z, K]
    have : (max a₁ a₂ : ℝ) / (min a₁ a₂ : ℝ) * ((min a₁ a₂ : ℝ) * X) = (max a₁ a₂ : ℝ) * X := by
      field_simp [hmin_pos.ne']
    linarith
  have hS_bound :
      |fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X) - fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X)| ≤
        CS / (Real.log X) ^ A := by
    have hlog_le : Real.log X ≤ Real.log Y := Real.log_le_log hXpos hYgeX
    have hpow_le : (Real.log X) ^ A ≤ (Real.log Y) ^ A :=
      pow_le_pow_left₀ hlogX_pos.le hlog_le A
    have hZY_eq :
        |fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X) - fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X)| =
        |fluxR (fun x => ind (g x)) Z - fluxR (fun x => ind (g x)) Y| := by
      rcases le_total a₁ a₂ with hle | hle
      · have hmin : (min a₁ a₂ : ℝ) = (a₁ : ℝ) := by exact_mod_cast min_eq_left hle
        have hmax : (max a₁ a₂ : ℝ) = (a₂ : ℝ) := by exact_mod_cast max_eq_right hle
        dsimp only [Y, Z]
        rw [hmin, hmax, abs_sub_comm]
      · have hmin : (min a₁ a₂ : ℝ) = (a₂ : ℝ) := by exact_mod_cast min_eq_right hle
        have hmax : (max a₁ a₂ : ℝ) = (a₁ : ℝ) := by exact_mod_cast max_eq_left hle
        dsimp only [Y, Z]
        rw [hmin, hmax]
    rw [hZY_eq]
    exact (hS Y Z hYgeYS hYZ hZK).trans
      (div_le_div_of_nonneg_left hCS (pow_pos hlogX_pos A) hpow_le)
  have hP' := hP X hXP'
  have hQ' := hQ X hXQ'
  calc |fluxR (fun n => ind (g (P.evalNat n))) X - fluxR (fun n => ind (g (Q.evalNat n))) X|
      = |(fluxR (fun n => ind (g (P.evalNat n))) X -
            fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X)) +
         (fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X) -
            fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X)) +
         (fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X) -
            fluxR (fun n => ind (g (Q.evalNat n))) X)| := by ring_nf
    _ ≤ |fluxR (fun n => ind (g (P.evalNat n))) X -
            fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X)| +
        |fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X) -
            fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X)| +
        |fluxR (fun n => ind (g (Q.evalNat n))) X -
            fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X)| := by
        have h1 := abs_add_le
          (fluxR (fun n => ind (g (P.evalNat n))) X - fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X))
          (fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X) - fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X))
        have h2 := abs_add_le
          ((fluxR (fun n => ind (g (P.evalNat n))) X - fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X)) +
           (fluxR (fun x => ind (g x)) ((a₁ : ℝ) * X) - fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X)))
          (fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X) - fluxR (fun n => ind (g (Q.evalNat n))) X)
        rw [abs_sub_comm (fluxR (fun x => ind (g x)) ((a₂ : ℝ) * X))] at h2
        linarith
    _ ≤ CP / (Real.log X) ^ A + CS / (Real.log X) ^ A + CQ / (Real.log X) ^ A := by
        linarith
    _ = (CP + CQ + CS) / (Real.log X) ^ A := by ring

/-- A rare orientation `(true, false)` contributes `O((log X)^{-B})` to `fluxR`. -/
lemma fluxR_rare_orient_bound
    {g : ℕ → Bool} {P Q : AffineForm} {B : ℕ}
    (hrare : RareOrient g P Q true false B) :
    let e : ℕ → ℝ := fun n =>
      if g (P.evalNat n) = true ∧ g (Q.evalNat n) = false then 1 else 0
    ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℝ, 2 ≤ X₀ ∧ ∀ X : ℝ, X₀ ≤ X →
      |fluxR e X| ≤ C / (Real.log X) ^ B := by
  intro e
  obtain ⟨Cr, hCr, N₀, hN₀, hbound⟩ := hrare
  refine ⟨3 * (2 : ℝ) ^ B * Cr, by positivity, max (2 * (N₀ : ℝ) + 2) 16,
    by linarith [le_max_right (2 * (N₀ : ℝ) + 2) (16 : ℝ)], ?_⟩
  intro X hX
  have hX16 : 16 ≤ X := (le_max_right _ _).trans hX
  have hXN : 2 * (N₀ : ℝ) + 2 ≤ X := (le_max_left _ _).trans hX
  have he_nn : ∀ n, 0 ≤ e n := by
    intro n; dsimp only [e]; split_ifs <;> norm_num
  have habs_le : |fluxR e X| ≤ Hsum e (X / 2) (3 * X / 2) := by
    unfold fluxR
    have h1 : 0 ≤ Hsum e (X / 2) X := Hsum_nonneg he_nn _ _
    have h2 : 0 ≤ Hsum e X (3 * X / 2) := Hsum_nonneg he_nn _ _
    have hadd : Hsum e (X / 2) (3 * X / 2) = Hsum e (X / 2) X + Hsum e X (3 * X / 2) :=
      Hsum_add e (by linarith) (by linarith)
    rw [hadd, abs_le]
    constructor <;> linarith
  let N₁ : ℕ := Nat.floor (X / 2)
  have hN₁_ge_N₀ : N₀ ≤ N₁ := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have hN₁_ge_4 : 4 ≤ N₁ := (Nat.le_floor_iff (by linarith)).mpr (by linarith)
  have hN₁_pos : (0 : ℝ) < (N₁ : ℝ) := by exact_mod_cast (show 0 < N₁ by omega)
  have hN₁_ge_X4 : X / 4 ≤ (N₁ : ℝ) := by
    have := Nat.lt_floor_add_one (X / 2)
    linarith
  have hsub : Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)) ⊆
      Finset.Ico N₁ (2 * N₁) ∪ Finset.Ico (2 * N₁) (2 * (2 * N₁)) := by
    intro n hn
    rw [mem_Ioc_floor_iff (by linarith) (by linarith)] at hn
    simp only [Finset.mem_union, Finset.mem_Ico]
    have hlt_N1 : N₁ < n := (Nat.floor_lt (by linarith)).mpr hn.1
    have hlt_4N1 : n < 4 * N₁ := by
      have hX2 : X / 2 < (N₁ : ℝ) + 1 := Nat.lt_floor_add_one (X / 2)
      have hn_lt : (n : ℝ) < (4 * N₁ : ℝ) := by
        have hN4 : (4 : ℝ) ≤ (N₁ : ℝ) := by exact_mod_cast hN₁_ge_4
        linarith
      exact_mod_cast hn_lt
    by_cases h2 : n < 2 * N₁
    · left; omega
    · right; omega
  have hsum_count : ∀ N : ℕ,
      (∑ n ∈ Finset.Ico N (2 * N), e n) = (orientCount g P Q true false N : ℝ) := by
    intro N
    unfold orientCount
    simp only [e, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hH_le : Hsum e (X / 2) (3 * X / 2) ≤
      (1 / (N₁ : ℝ)) *
        ((orientCount g P Q true false N₁ : ℝ) + (orientCount g P Q true false (2 * N₁) : ℝ)) := by
    unfold Hsum
    calc ∑ n ∈ Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)), e n / (n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)),
            (1 / (N₁ : ℝ)) * e n := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Ioc] at hn
          have hn_ge : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show N₁ ≤ n by omega)
          calc e n / (n : ℝ)
              = (1 / (n : ℝ)) * e n := by ring
            _ ≤ (1 / (N₁ : ℝ)) * e n :=
                mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hN₁_pos hn_ge) (he_nn n)
      _ = (1 / (N₁ : ℝ)) * ∑ n ∈ Finset.Ioc (Nat.floor (X / 2)) (Nat.floor (3 * X / 2)), e n := by
          rw [← Finset.mul_sum]
      _ ≤ (1 / (N₁ : ℝ)) *
            ∑ n ∈ Finset.Ico N₁ (2 * N₁) ∪ Finset.Ico (2 * N₁) (2 * (2 * N₁)), e n := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => he_nn n)
      _ = (1 / (N₁ : ℝ)) *
            ((∑ n ∈ Finset.Ico N₁ (2 * N₁), e n) +
             (∑ n ∈ Finset.Ico (2 * N₁) (2 * (2 * N₁)), e n)) := by
          rw [Finset.sum_union]
          rw [Finset.disjoint_left]
          intro n h1 h2
          simp only [Finset.mem_Ico] at h1 h2
          omega
      _ = (1 / (N₁ : ℝ)) *
            ((orientCount g P Q true false N₁ : ℝ) +
             (orientCount g P Q true false (2 * N₁) : ℝ)) := by
          rw [hsum_count N₁, hsum_count (2 * N₁)]
  have hlogN₁_pos : 0 < Real.log (N₁ : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < N₁ by omega))
  have hlogX_pos : 0 < Real.log X := Real.log_pos (by linarith)
  have hlog2N₁ : Real.log (N₁ : ℝ) ≤ Real.log ((2 * N₁ : ℕ) : ℝ) :=
    Real.log_le_log hN₁_pos (by exact_mod_cast (show N₁ ≤ 2 * N₁ by omega))
  have hpow2N₁ : (Real.log (N₁ : ℝ)) ^ B ≤ (Real.log ((2 * N₁ : ℕ) : ℝ)) ^ B :=
    pow_le_pow_left₀ hlogN₁_pos.le hlog2N₁ B
  have hb1 := hbound N₁ hN₁_ge_N₀
  have hb2 := hbound (2 * N₁) (by omega)
  have hb2' : (orientCount g P Q true false (2 * N₁) : ℝ) ≤
      Cr * (2 * (N₁ : ℝ)) / (Real.log (N₁ : ℝ)) ^ B := by
    calc (orientCount g P Q true false (2 * N₁) : ℝ)
        ≤ Cr * ((2 * N₁ : ℕ) : ℝ) / (Real.log ((2 * N₁ : ℕ) : ℝ)) ^ B := hb2
      _ = Cr * (2 * (N₁ : ℝ)) / (Real.log ((2 * N₁ : ℕ) : ℝ)) ^ B := by push_cast; ring
      _ ≤ Cr * (2 * (N₁ : ℝ)) / (Real.log (N₁ : ℝ)) ^ B :=
          div_le_div_of_nonneg_left (by positivity) (pow_pos hlogN₁_pos B) hpow2N₁
  have hlogN₁_ge : Real.log X / 2 ≤ Real.log (N₁ : ℝ) :=
    (log_div_four_ge_half_log hX16).trans (Real.log_le_log (by linarith) hN₁_ge_X4)
  have hpowX : (Real.log X) ^ B ≤ (2 : ℝ) ^ B * (Real.log (N₁ : ℝ)) ^ B := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlogX_pos.le (by linarith) B
  calc |fluxR e X|
      ≤ (1 / (N₁ : ℝ)) *
          (Cr * (N₁ : ℝ) / (Real.log (N₁ : ℝ)) ^ B +
           Cr * (2 * (N₁ : ℝ)) / (Real.log (N₁ : ℝ)) ^ B) := by
        exact habs_le.trans (hH_le.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity)))
    _ = 3 * Cr / (Real.log (N₁ : ℝ)) ^ B := by
        field_simp [hN₁_pos.ne']
        ring
    _ ≤ 3 * (2 : ℝ) ^ B * Cr / (Real.log X) ^ B := by
        rw [div_le_div_iff₀ (pow_pos hlogN₁_pos B) (pow_pos hlogX_pos B)]
        calc 3 * Cr * (Real.log X) ^ B
            ≤ 3 * Cr * ((2 : ℝ) ^ B * (Real.log (N₁ : ℝ)) ^ B) :=
              mul_le_mul_of_nonneg_left hpowX (by positivity)
          _ = 3 * (2 : ℝ) ^ B * Cr * (Real.log (N₁ : ℝ)) ^ B := by ring

/-- Swapping `P, Q` and `c₁, c₂` preserves `orientCount`. -/
lemma orientCount_swap (g : ℕ → Bool) (P Q : AffineForm) (c₁ c₂ : Bool) (X : ℕ) :
    orientCount g P Q c₁ c₂ X = orientCount g Q P c₂ c₁ X := by
  unfold orientCount
  congr 1
  ext n
  simp only [Finset.mem_filter]
  exact and_congr_right (fun _ => and_comm)

/-- Swapping `P, Q` and `c₁, c₂` preserves `RareOrient`. -/
lemma RareOrient.swap {g : ℕ → Bool} {P Q : AffineForm} {c₁ c₂ : Bool} {B : ℕ}
    (h : RareOrient g P Q c₁ c₂ B) : RareOrient g Q P c₂ c₁ B := by
  obtain ⟨C, hC, X₀, hX₀, hb⟩ := h
  refine ⟨C, hC, X₀, hX₀, fun X hX => ?_⟩
  rw [orientCount_swap]
  exact hb X hX

/-- Part I §1 main theorem: if `(true, false)` is rare at rate `(log X)^{-B}`,
then `(false, true)` is also rare at rate `(log X)^{-B}`. -/
theorem both_orientations_rare
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) (B : ℕ)
    (hrare : RareOrient g P Q true false B) :
    RareOrient g P Q false true B := by
  let e : ℕ → ℝ := fun n =>
    if g (P.evalNat n) = true ∧ g (Q.evalNat n) = false then 1 else 0
  let d : ℕ → ℝ := fun n =>
    if g (P.evalNat n) = false ∧ g (Q.evalNat n) = true then 1 else 0
  have hd_nn : ∀ n, 0 ≤ d n := by
    intro n; dsimp only [d]; split_ifs <;> norm_num
  have hd_le1 : ∀ n, d n ≤ 1 := by
    intro n; dsimp only [d]; split_ifs <;> norm_num
  have hde : ∀ n, d n - e n = ind (g (Q.evalNat n)) - ind (g (P.evalNat n)) := by
    intro n
    dsimp only [d, e, ind]
    cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> norm_num
  have hflux_d_eq : ∀ X : ℝ,
      fluxR d X =
        fluxR (fun n => ind (g (Q.evalNat n))) X -
        fluxR (fun n => ind (g (P.evalNat n))) X +
        fluxR e X := by
    intro X
    have h1 : fluxR (fun n => d n - e n) X =
        fluxR (fun n => ind (g (Q.evalNat n)) - ind (g (P.evalNat n))) X := by
      have : (fun n => d n - e n) = (fun n => ind (g (Q.evalNat n)) - ind (g (P.evalNat n))) :=
        funext hde
      rw [this]
    rw [fluxR_sub_fn, fluxR_sub_fn] at h1
    linarith
  obtain ⟨Cf, hCf, Xf, hXf, hflux_cancel⟩ := flux_cancellation hdef heq P Q B
  obtain ⟨Ce, hCe, Xe, hXe, hflux_e⟩ := fluxR_rare_orient_bound hrare
  let Ctot : ℝ := Cf + Ce
  let Xtot : ℝ := max Xf Xe
  have hXtot2 : 2 ≤ Xtot := hXf.trans (le_max_left _ _)
  have hflux_d : ∀ X : ℝ, Xtot ≤ X → fluxR d X ≤ Ctot / (Real.log X) ^ B := by
    intro X hX
    rw [hflux_d_eq X]
    have h1 := hflux_cancel X ((le_max_left _ _).trans hX)
    have h2 := hflux_e X ((le_max_right _ _).trans hX)
    have h1' : fluxR (fun n => ind (g (Q.evalNat n))) X -
        fluxR (fun n => ind (g (P.evalNat n))) X ≤ Cf / (Real.log X) ^ B := by
      rw [abs_sub_comm] at h1
      exact (le_abs_self _).trans h1
    have h2' : fluxR e X ≤ Ce / (Real.log X) ^ B := (le_abs_self _).trans h2
    calc _ ≤ Cf / (Real.log X) ^ B + Ce / (Real.log X) ^ B := by linarith
      _ = Ctot / (Real.log X) ^ B := by simp only [Ctot]; ring
  -- Define `r = 5/4` bins `W i = Hsum d (r^i) (r^(i+1))`.
  let r : ℝ := 5 / 4
  have hr_pos : 0 < r := by norm_num [r]
  have hr_gt1 : 1 < r := by norm_num [r]
  have hlogr_pos : 0 < Real.log r := Real.log_pos hr_gt1
  let W : ℕ → ℝ := fun i => Hsum d (r ^ i) (r ^ (i + 1))
  have hW0 : ∀ i, 0 ≤ W i := fun i => Hsum_nonneg hd_nn _ _
  have hWbdd : ∀ i, W i ≤ 5 / 4 := by
    intro i
    dsimp only [W, Hsum]
    have hri_pos : 0 < r ^ i := pow_pos hr_pos i
    calc ∑ n ∈ Finset.Ioc (Nat.floor (r ^ i)) (Nat.floor (r ^ (i + 1))), d n / (n : ℝ)
        ≤ ∑ _n ∈ Finset.Ioc (Nat.floor (r ^ i)) (Nat.floor (r ^ (i + 1))), (1 / r ^ i) := by
          apply Finset.sum_le_sum
          intro n hn
          rw [mem_Ioc_floor_iff hri_pos.le (pow_nonneg hr_pos.le _)] at hn
          calc d n / (n : ℝ)
              ≤ 1 / (n : ℝ) := div_le_div_of_nonneg_right (hd_le1 n) (by linarith)
            _ ≤ 1 / r ^ i := one_div_le_one_div_of_le hri_pos hn.1.le
      _ = ((Nat.floor (r ^ (i + 1)) - Nat.floor (r ^ i) : ℕ) : ℝ) * (1 / r ^ i) := by
          simp [Nat.card_Ioc]
      _ ≤ r ^ (i + 1) * (1 / r ^ i) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          calc ((Nat.floor (r ^ (i + 1)) - Nat.floor (r ^ i) : ℕ) : ℝ)
              ≤ (Nat.floor (r ^ (i + 1)) : ℝ) := by exact_mod_cast Nat.sub_le _ _
            _ ≤ r ^ (i + 1) := Nat.floor_le (pow_nonneg hr_pos.le _)
      _ = 5 / 4 := by
          rw [pow_succ]
          field_simp [hri_pos.ne']
          norm_num [r]
  -- Four-bin inequality from `r^3 < 2` and `3/2 < r^2`.
  have hbin_flux : ∀ i : ℕ,
      W i + W (i + 1) + W (i + 2) ≤ W (i + 3) + W (i + 4) + fluxR d (r ^ (i + 3)) := by
    intro i
    have hri_nn : 0 ≤ r ^ i := pow_nonneg hr_pos.le i
    have hr_le : ∀ k : ℕ, r ^ k ≤ r ^ (k + 1) := fun k => by
      rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k]
    have hLHS : W i + W (i + 1) + W (i + 2) = Hsum d (r ^ i) (r ^ (i + 3)) := by
      dsimp only [W]
      rw [← Hsum_add d (hr_le i) (hr_le (i + 1)),
        ← Hsum_add d ((hr_le i).trans (hr_le (i + 1))) (hr_le (i + 2))]
    have hRHS : W (i + 3) + W (i + 4) = Hsum d (r ^ (i + 3)) (r ^ (i + 5)) := by
      dsimp only [W]
      rw [← Hsum_add d (hr_le (i + 3)) (hr_le (i + 4))]
    have hleft_mono : Hsum d (r ^ i) (r ^ (i + 3)) ≤
        Hsum d (r ^ (i + 3) / 2) (r ^ (i + 3)) := by
      apply Hsum_mono_interval hd_nn _ le_rfl
      have hr3 : r ^ (i + 3) = r ^ i * (125 / 64 : ℝ) := by
        rw [pow_add]; norm_num [r]
      linarith
    have hright_mono : Hsum d (r ^ (i + 3)) (3 * r ^ (i + 3) / 2) ≤
        Hsum d (r ^ (i + 3)) (r ^ (i + 5)) := by
      apply Hsum_mono_interval hd_nn le_rfl
      have hr2 : r ^ (i + 5) = r ^ (i + 3) * (25 / 16 : ℝ) := by
        rw [show i + 5 = (i + 3) + 2 by omega, pow_add]; norm_num [r]
      nlinarith [pow_nonneg hr_pos.le (i + 3)]
    rw [hLHS, hRHS]
    unfold fluxR
    linarith
  -- Choose `i₀ ≥ 1` so `Xtot ≤ r ^ (i₀ + 3)`.
  let i₀ : ℕ := max 1 (Nat.ceil (4 * Xtot))
  have hi₀_ge1 : 1 ≤ i₀ := le_max_left _ _
  have hri₀ : Xtot ≤ r ^ (i₀ + 3) := by
    have hbern := bernoulli_nat (c := (1 / 4 : ℝ)) (by norm_num) (i₀ + 3)
    have hr1 : (1 + (1 / 4 : ℝ)) = r := by norm_num [r]
    rw [hr1] at hbern
    have hceil : 4 * Xtot ≤ (i₀ : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil (4 * Xtot)))
    push_cast at hbern
    linarith
  let E : ℝ := Ctot / (Real.log r) ^ B
  have hE_nn : 0 ≤ E := by positivity
  have hbin : ∀ i ≥ i₀, W i + W (i + 1) + W (i + 2) ≤ W (i + 3) + W (i + 4) + E / (i : ℝ) ^ B := by
    intro i hi
    have hri_ge : Xtot ≤ r ^ (i + 3) :=
      hri₀.trans (pow_le_pow_right₀ hr_gt1.le (by omega))
    have hfd := hflux_d (r ^ (i + 3)) hri_ge
    have hlog_eq : Real.log (r ^ (i + 3)) = ((i + 3 : ℕ) : ℝ) * Real.log r := Real.log_pow r (i + 3)
    have hipos : (0 : ℝ) < (i : ℝ) := by exact_mod_cast (show 0 < i by omega)
    have hlog_ge : (i : ℝ) * Real.log r ≤ Real.log (r ^ (i + 3)) := by
      rw [hlog_eq]
      have : (i : ℝ) ≤ ((i + 3 : ℕ) : ℝ) := by exact_mod_cast (show i ≤ i + 3 by omega)
      nlinarith
    have hpow_ge : ((i : ℝ) * Real.log r) ^ B ≤ (Real.log (r ^ (i + 3))) ^ B :=
      pow_le_pow_left₀ (by positivity) hlog_ge B
    have hfd' : fluxR d (r ^ (i + 3)) ≤ E / (i : ℝ) ^ B := by
      calc fluxR d (r ^ (i + 3))
          ≤ Ctot / (Real.log (r ^ (i + 3))) ^ B := hfd
        _ ≤ Ctot / ((i : ℝ) * Real.log r) ^ B :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
        _ = E / (i : ℝ) ^ B := by
            simp only [E, mul_pow]
            field_simp [(pow_pos hlogr_pos B).ne', (pow_pos hipos B).ne']
    exact (hbin_flux i).trans (by linarith)
  have hW_decay := four_bin_lemma hi₀_ge1 hE_nn hW0 hWbdd hbin
  -- Convert `W i = O(i^{-B})` back to `RareOrient g P Q false true B`.
  let K_idx : ℕ := max i₀ 2 + 1
  let X₀ : ℕ := max 2 (Nat.ceil (r ^ K_idx))
  let C_out : ℝ := 12 * (12 * E) * (2 * Real.log r) ^ B
  refine ⟨C_out, by positivity, X₀, le_max_left _ _, ?_⟩
  intro X hX
  have hX2 : 2 ≤ X := (le_max_left _ _).trans hX
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (show 0 < X by omega)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hX_ge_rK : r ^ K_idx ≤ (X : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right 2 _).trans hX)
  let m : ℕ := Nat.floor (Real.log (X : ℝ) / Real.log r)
  have hm_ge_K : K_idx ≤ m := by
    rw [Nat.le_floor_iff (div_nonneg hlogX_pos.le hlogr_pos.le)]
    rw [le_div_iff₀ hlogr_pos]
    have hlogK : (K_idx : ℝ) * Real.log r = Real.log (r ^ K_idx) := (Real.log_pow r K_idx).symm
    rw [hlogK]
    exact Real.log_le_log (pow_pos hr_pos K_idx) hX_ge_rK
  let j : ℕ := m - 1
  have hj_ge_i₀ : i₀ ≤ j := by omega
  have hj_ge_2 : 2 ≤ j := by omega
  have hj_succ : j + 1 = m := by omega
  have hj_pos : (0 : ℝ) < (j : ℝ) := by exact_mod_cast (show 0 < j by omega)
  have hrm_le_X : r ^ m ≤ (X : ℝ) := by
    have h1 : (m : ℝ) * Real.log r ≤ Real.log (X : ℝ) :=
      (le_div_iff₀ hlogr_pos).mp (Nat.floor_le (div_nonneg hlogX_pos.le hlogr_pos.le))
    rw [← Real.log_pow] at h1
    have h2 := Real.exp_le_exp.mpr h1
    rwa [Real.exp_log (pow_pos hr_pos m), Real.exp_log hXpos] at h2
  have hX_lt_rm1 : (X : ℝ) < r ^ (m + 1) := by
    have h1 : Real.log (X : ℝ) < ((m + 1 : ℕ) : ℝ) * Real.log r := by
      have := (div_lt_iff₀ hlogr_pos).mp (Nat.lt_floor_add_one (Real.log (X : ℝ) / Real.log r))
      push_cast
      exact this
    rw [← Real.log_pow] at h1
    have h2 := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log hXpos, Real.exp_log (pow_pos hr_pos (m + 1))] at h2
  have hrj_lt_X : r ^ j < (X : ℝ) := by
    have hlt : r ^ j < r ^ (j + 1) := by
      rw [pow_succ]; nlinarith [pow_pos hr_pos j]
    rw [hj_succ] at hlt
    linarith
  have h2X_lt_rj6 : 2 * (X : ℝ) < r ^ (j + 6) := by
    have hr4 : (2 : ℝ) < r ^ 4 := by norm_num [r]
    have hpow : r ^ (j + 6) = r ^ (m + 1) * r ^ 4 := by
      rw [show j + 6 = (m + 1) + 4 by omega, pow_add]
    rw [hpow]
    nlinarith [pow_pos hr_pos (m + 1)]
  have hsub : Finset.Ico X (2 * X) ⊆
      Finset.Ioc (Nat.floor (r ^ j)) (Nat.floor (r ^ (j + 6))) := by
    intro n hn
    simp only [Finset.mem_Ico] at hn
    rw [mem_Ioc_floor_iff (pow_nonneg hr_pos.le j) (pow_nonneg hr_pos.le (j + 6))]
    have hn_ge : (X : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn.1
    have hn_lt : (n : ℝ) < 2 * (X : ℝ) := by exact_mod_cast hn.2
    exact ⟨by linarith, by linarith⟩
  have hcount_eq : (orientCount g P Q false true X : ℝ) = ∑ n ∈ Finset.Ico X (2 * X), d n := by
    unfold orientCount
    simp only [d, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have hcount_le_H : (orientCount g P Q false true X : ℝ) ≤
      2 * (X : ℝ) * Hsum d (r ^ j) (r ^ (j + 6)) := by
    rw [hcount_eq]
    unfold Hsum
    rw [Finset.mul_sum]
    calc ∑ n ∈ Finset.Ico X (2 * X), d n
        ≤ ∑ n ∈ Finset.Ico X (2 * X), 2 * (X : ℝ) * (d n / (n : ℝ)) := by
          apply Finset.sum_le_sum
          intro n hn
          simp only [Finset.mem_Ico] at hn
          have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
          have hn_le : (n : ℝ) ≤ 2 * (X : ℝ) := by exact_mod_cast hn.2.le
          have h1 : 1 ≤ 2 * (X : ℝ) / (n : ℝ) := (one_le_div hn_pos).mpr hn_le
          calc d n = 1 * d n := (one_mul _).symm
            _ ≤ (2 * (X : ℝ) / (n : ℝ)) * d n := mul_le_mul_of_nonneg_right h1 (hd_nn n)
            _ = 2 * (X : ℝ) * (d n / (n : ℝ)) := by ring
      _ ≤ ∑ n ∈ Finset.Ioc (Nat.floor (r ^ j)) (Nat.floor (r ^ (j + 6))),
            2 * (X : ℝ) * (d n / (n : ℝ)) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg hsub
          intro n _ _
          exact mul_nonneg (by positivity) (div_nonneg (hd_nn n) (Nat.cast_nonneg n))
  have hH_split : Hsum d (r ^ j) (r ^ (j + 6)) =
      W j + W (j + 1) + W (j + 2) + W (j + 3) + W (j + 4) + W (j + 5) := by
    have hr_le : ∀ k : ℕ, r ^ k ≤ r ^ (k + 1) := fun k => by
      rw [pow_succ]; nlinarith [pow_nonneg hr_pos.le k]
    have hr_le_add : ∀ a b : ℕ, a ≤ b → r ^ a ≤ r ^ b := fun a b hab =>
      pow_le_pow_right₀ hr_gt1.le hab
    dsimp only [W]
    rw [Hsum_add d (hr_le_add j (j + 5) (by omega)) (hr_le (j + 5)),
      Hsum_add d (hr_le_add j (j + 4) (by omega)) (hr_le (j + 4)),
      Hsum_add d (hr_le_add j (j + 3) (by omega)) (hr_le (j + 3)),
      Hsum_add d (hr_le_add j (j + 2) (by omega)) (hr_le (j + 2)),
      Hsum_add d (hr_le j) (hr_le (j + 1))]
  have hWt : ∀ t : ℕ, W (j + t) ≤ 12 * E / (j : ℝ) ^ B := by
    intro t
    have h1 := hW_decay (j + t) (by omega)
    have hpow : (j : ℝ) ^ B ≤ ((j + t : ℕ) : ℝ) ^ B :=
      pow_le_pow_left₀ hj_pos.le (by exact_mod_cast (Nat.le_add_right j t)) B
    exact h1.trans (div_le_div_of_nonneg_left (by positivity) (pow_pos hj_pos B) hpow)
  have hH_bound : Hsum d (r ^ j) (r ^ (j + 6)) ≤ 6 * (12 * E) / (j : ℝ) ^ B := by
    rw [hH_split]
    have h0 := hWt 0
    have h1 := hWt 1
    have h2 := hWt 2
    have h3 := hWt 3
    have h4 := hWt 4
    have h5 := hWt 5
    simp only [Nat.add_zero] at h0
    have h6 : 6 * (12 * E) / (j : ℝ) ^ B = 6 * (12 * E / (j : ℝ) ^ B) := by ring
    rw [h6]
    linarith
  have hlogX_le : Real.log (X : ℝ) ≤ (2 * Real.log r) * (j : ℝ) := by
    have h1 : Real.log (X : ℝ) ≤ Real.log (r ^ (j + 2)) := by
      have : (X : ℝ) ≤ r ^ (j + 2) := by
        rw [show j + 2 = m + 1 by omega]
        exact hX_lt_rm1.le
      exact Real.log_le_log hXpos this
    rw [Real.log_pow] at h1
    have hj2 : ((j + 2 : ℕ) : ℝ) ≤ 2 * (j : ℝ) := by
      exact_mod_cast (show j + 2 ≤ 2 * j by omega)
    nlinarith
  have hpow_log : (Real.log (X : ℝ)) ^ B ≤ (2 * Real.log r) ^ B * (j : ℝ) ^ B := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ hlogX_pos.le hlogX_le B
  have hinv_j : 1 / (j : ℝ) ^ B ≤ (2 * Real.log r) ^ B / (Real.log (X : ℝ)) ^ B := by
    rw [div_le_div_iff₀ (pow_pos hj_pos B) (pow_pos hlogX_pos B)]
    linarith
  calc (orientCount g P Q false true X : ℝ)
      ≤ 2 * (X : ℝ) * (6 * (12 * E) / (j : ℝ) ^ B) :=
        hcount_le_H.trans (mul_le_mul_of_nonneg_left hH_bound (by positivity))
    _ = 12 * (12 * E) * (X : ℝ) * (1 / (j : ℝ) ^ B) := by ring
    _ ≤ 12 * (12 * E) * (X : ℝ) * ((2 * Real.log r) ^ B / (Real.log (X : ℝ)) ^ B) :=
        mul_le_mul_of_nonneg_left hinv_j (by positivity)
    _ = C_out * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by simp only [C_out]; ring

/-- Symmetric version of `both_orientations_rare`: if `(false, true)` is rare at rate
`(log X)^{-B}`, then `(true, false)` is also rare at rate `(log X)^{-B}`. -/
theorem both_orientations_rare_symm
    {g : ℕ → Bool} (hdef : HasFinDefects g) (heq : OddModEquidist g)
    (P Q : AffineForm) (B : ℕ)
    (hrare : RareOrient g P Q false true B) :
    RareOrient g P Q true false B :=
  (both_orientations_rare hdef heq Q P B hrare.swap).swap

end CollatzConjecture.AffineCriterion
