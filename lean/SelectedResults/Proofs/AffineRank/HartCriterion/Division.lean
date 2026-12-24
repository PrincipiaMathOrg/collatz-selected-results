import SelectedResults.Proofs.AffineRank.HartCriterion.Base

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionDivision`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset

/-- Number of odd `T`-steps taken by `x : ℤ` during `k` iterations of `T`. -/
def oddCount : ℕ → ℤ → ℕ
  | 0, _ => 0
  | k + 1, x => (if x % 2 = 0 then 0 else 1) + oddCount k (T x)

theorem T_zero : T 0 = 0 := by
  unfold T; decide

theorem T_iter_zero (k : ℕ) : T^[k] 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, T_zero, ih]

theorem oddCount_zero (k : ℕ) : oddCount k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [oddCount, T_zero, ih]

/-- Linearity of `T^[k]` on progressions `2^k * y + E`. -/
theorem T_iter_add_pow_two : ∀ (k : ℕ) (y E : ℤ),
    T^[k] ((2 : ℤ) ^ k * y + E) = (3 : ℤ) ^ oddCount k E * y + T^[k] E
  | 0, y, E => by simp [oddCount]
  | k + 1, y, E => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, oddCount]
    have hpow : (2 : ℤ) ^ (k + 1) * y + E = 2 * ((2 : ℤ) ^ k * y) + E := by ring
    by_cases hE : E % 2 = 0
    · rw [ite_eq_left hE, zero_add]
      have hpar : ((2 : ℤ) ^ (k + 1) * y + E) % 2 = 0 := by rw [hpow]; omega
      have hT : T ((2 : ℤ) ^ (k + 1) * y + E) = (2 : ℤ) ^ k * y + T E := by
        rw [T_of_even hpar, T_of_even hE, hpow]
        omega
      rw [hT, T_iter_add_pow_two k y (T E)]
    · have hE1 : E % 2 = 1 := by omega
      rw [ite_eq_right hE]
      have hpar : ((2 : ℤ) ^ (k + 1) * y + E) % 2 = 1 := by rw [hpow]; omega
      have hT : T ((2 : ℤ) ^ (k + 1) * y + E) = (2 : ℤ) ^ k * (3 * y) + T E := by
        rw [T_of_odd hpar, T_of_odd hE1, hpow]
        have h3 : 3 * (2 * ((2 : ℤ) ^ k * y) + E) + 1 =
            2 * ((2 : ℤ) ^ k * (3 * y)) + (3 * E + 1) := by ring
        rw [h3]
        omega
      rw [hT, T_iter_add_pow_two k (3 * y) (T E), pow_add, pow_one]
      ring

theorem T_iter_pow_two_mul (k : ℕ) (y : ℤ) : T^[k] ((2 : ℤ) ^ k * y) = y := by
  have h := T_iter_add_pow_two k y 0
  simp [oddCount_zero, T_iter_zero] at h
  exact h

theorem T_iter_of_oddCount_eq_zero : ∀ (k : ℕ) (x : ℤ), oddCount k x = 0 →
    (2 : ℤ) ^ k * T^[k] x = x
  | 0, x, _ => by simp
  | k + 1, x, h => by
    unfold oddCount at h
    have hx : x % 2 = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at h
      omega
    rw [ite_eq_left hx, zero_add] at h
    rw [Function.iterate_succ_apply]
    have ih := T_iter_of_oddCount_eq_zero k (T x) h
    have hTx : 2 * T x = x := by rw [T_of_even hx]; omega
    calc (2 : ℤ) ^ (k + 1) * T^[k] (T x)
        = 2 * ((2 : ℤ) ^ k * T^[k] (T x)) := by ring
      _ = 2 * T x := by rw [ih]
      _ = x := hTx

theorem pow_two_dvd_of_oddCount_eq_zero {k : ℕ} {E : ℤ} (h : oddCount k E = 0) :
    (2 : ℤ) ^ k ∣ E :=
  ⟨T^[k] E, (T_iter_of_oddCount_eq_zero k E h).symm⟩

theorem oddCount_pos_of_not_dvd {k : ℕ} {E : ℤ} (h : ¬ ((2 : ℤ) ^ k ∣ E)) :
    1 ≤ oddCount k E := by
  by_contra h0
  have hz : oddCount k E = 0 := by omega
  exact h (pow_two_dvd_of_oddCount_eq_zero hz)

theorem not_three_dvd_T_of_odd {x : ℤ} (h : x % 2 = 1) : ¬ ((3 : ℤ) ∣ T x) := by
  intro ⟨q, hq⟩
  have hT : 2 * T x = 3 * x + 1 := by rw [T_of_odd h]; omega
  omega

theorem not_three_dvd_T_iter_of_oddCount_pos : ∀ (k : ℕ) (E : ℤ),
    1 ≤ oddCount k E → ¬ ((3 : ℤ) ∣ T^[k] E)
  | 0, _, h => by simp [oddCount] at h
  | k + 1, E, h => by
    rw [Function.iterate_succ_apply]
    by_cases hk : 1 ≤ oddCount k (T E)
    · exact not_three_dvd_T_iter_of_oddCount_pos k (T E) hk
    · have hk0 : oddCount k (T E) = 0 := by omega
      have hE : E % 2 = 1 := by
        unfold oddCount at h
        by_contra hne
        have he : E % 2 = 0 := by omega
        rw [ite_eq_left he, hk0] at h
        omega
      have hnot3 : ¬ ((3 : ℤ) ∣ T E) := not_three_dvd_T_of_odd hE
      have heq : (2 : ℤ) ^ k * T^[k] (T E) = T E := T_iter_of_oddCount_eq_zero k (T E) hk0
      intro hdvd
      exact hnot3 (heq ▸ dvd_mul_of_dvd_right hdvd _)

/-- Reduced odd-slope affine forms `(P₁, Q₁)` obtained from `(P, Q)` with nonzero
cross-determinant `Q₁.a * P₁.b - P₁.a * Q₁.b ≠ 0`. -/
structure ReducedPair (P Q : AffineForm) where
  P₁ : AffineForm
  Q₁ : AffineForm
  hP₁_odd : P₁.a % 2 = 1
  hQ₁_odd : Q₁.a % 2 = 1
  hdet : (Q₁.a : ℤ) * P₁.b - (P₁.a : ℤ) * Q₁.b ≠ 0
  s_mul : ℕ
  s_add : ℕ
  hs_mul_pos : 1 ≤ s_mul
  hs_mul_le : s_mul ≤ 2
  hs_add_le : s_add ≤ 1
  kP : ℕ
  kQ : ℕ
  hP_eval : ∀ n : ℤ, T^[kP] (P.eval ((s_mul : ℤ) * n + (s_add : ℤ))) = P₁.eval n
  hQ_eval : ∀ n : ℤ, T^[kQ] (Q.eval ((s_mul : ℤ) * n + (s_add : ℤ))) = Q₁.eval n

/-- Construct a `ReducedPair P Q` whenever `P.norm ≠ Q.norm`. -/
def reducePair (P Q : AffineForm) (hne : P.norm ≠ Q.norm) : ReducedPair P Q := by
  let P₀ := P.norm
  let Q₀ := Q.norm
  have hP₀_odd : P₀.a % 2 = 1 := P.norm_odd
  have hQ₀_odd : Q₀.a % 2 = 1 := Q.norm_odd
  by_cases hdet0 : (Q₀.a : ℤ) * P₀.b - (P₀.a : ℤ) * Q₀.b ≠ 0
  · exact {
      P₁ := P₀
      Q₁ := Q₀
      hP₁_odd := hP₀_odd
      hQ₁_odd := hQ₀_odd
      hdet := hdet0
      s_mul := 1
      s_add := 0
      hs_mul_pos := le_refl 1
      hs_mul_le := by omega
      hs_add_le := by omega
      kP := AffineForm.twoVal P.a
      kQ := AffineForm.twoVal Q.a
      hP_eval := fun n => by simpa using P.norm_eval n
      hQ_eval := fun n => by simpa using Q.norm_eval n
    }
  · push Not at hdet0
    have heq_det : (Q₀.a : ℤ) * P₀.b = (P₀.a : ℤ) * Q₀.b := sub_eq_zero.mp hdet0
    have ha_ne : P₀.a ≠ Q₀.a := by
      intro ha
      have hPpos : (0 : ℤ) < (P₀.a : ℤ) := by exact_mod_cast P₀.ha
      have hb : P₀.b = Q₀.b := by
        rw [ha] at heq_det
        have hQpos : (0 : ℤ) < (Q₀.a : ℤ) := by exact_mod_cast Q₀.ha
        exact mul_left_cancel₀ hQpos.ne' heq_det
      apply hne
      cases hP : P.norm with
      | mk a1 b1 h1 =>
        cases hQ : Q.norm with
        | mk a2 b2 h2 =>
          simp only [P₀, Q₀, hP, hQ] at ha hb
          subst ha; subst hb; rfl
    have hpar_eq : P₀.b % 2 = Q₀.b % 2 := by
      have h1 : ((Q₀.a : ℤ) * P₀.b) % 2 = ((P₀.a : ℤ) * Q₀.b) % 2 := congrArg (· % 2) heq_det
      rw [Int.mul_emod (Q₀.a : ℤ), Int.mul_emod (P₀.a : ℤ)] at h1
      have hQ1 : (Q₀.a : ℤ) % 2 = 1 := by omega
      have hP1 : (P₀.a : ℤ) % 2 = 1 := by omega
      rw [hQ1, hP1] at h1
      omega
    let e : ℕ := if P₀.b % 2 = 0 then 1 else 0
    have he_le : e ≤ 1 := by dsimp [e]; split_ifs <;> omega
    have hPb_odd : ((P₀.a : ℤ) * (e : ℤ) + P₀.b) % 2 = 1 := by
      dsimp [e]
      split_ifs with hb
      · rw [Int.add_emod, Int.mul_emod]; omega
      · rw [Int.add_emod, Int.mul_emod]; omega
    have hQb_odd : ((Q₀.a : ℤ) * (e : ℤ) + Q₀.b) % 2 = 1 := by
      dsimp [e]
      split_ifs with hb
      · rw [Int.add_emod, Int.mul_emod]; omega
      · rw [Int.add_emod, Int.mul_emod]; omega
    let P₁ : AffineForm := ⟨3 * P₀.a, (3 * ((P₀.a : ℤ) * (e : ℤ) + P₀.b) + 1) / 2, by
      have := P₀.ha; omega⟩
    let Q₁ : AffineForm := ⟨3 * Q₀.a, (3 * ((Q₀.a : ℤ) * (e : ℤ) + Q₀.b) + 1) / 2, by
      have := Q₀.ha; omega⟩
    have hdet1 : (Q₁.a : ℤ) * P₁.b - (P₁.a : ℤ) * Q₁.b ≠ 0 := by
      intro h0
      have hP1b : 2 * P₁.b = 3 * ((P₀.a : ℤ) * (e : ℤ) + P₀.b) + 1 := by
        dsimp [P₁]; omega
      have hQ1b : 2 * Q₁.b = 3 * ((Q₀.a : ℤ) * (e : ℤ) + Q₀.b) + 1 := by
        dsimp [Q₁]; omega
      have h2 : 2 * ((Q₁.a : ℤ) * P₁.b - (P₁.a : ℤ) * Q₁.b) = 0 := by rw [h0]; ring
      have hcalc : 2 * ((Q₁.a : ℤ) * P₁.b - (P₁.a : ℤ) * Q₁.b) =
          3 * ((Q₀.a : ℤ) - (P₀.a : ℤ)) := by
        have hQa : (Q₁.a : ℤ) = 3 * (Q₀.a : ℤ) := by dsimp [Q₁]
        have hPa : (P₁.a : ℤ) = 3 * (P₀.a : ℤ) := by dsimp [P₁]
        calc 2 * ((Q₁.a : ℤ) * P₁.b - (P₁.a : ℤ) * Q₁.b)
            = (Q₁.a : ℤ) * (2 * P₁.b) - (P₁.a : ℤ) * (2 * Q₁.b) := by ring
          _ = 3 * (Q₀.a : ℤ) * (3 * ((P₀.a : ℤ) * (e : ℤ) + P₀.b) + 1) -
              3 * (P₀.a : ℤ) * (3 * ((Q₀.a : ℤ) * (e : ℤ) + Q₀.b) + 1) := by
                rw [hQa, hPa, hP1b, hQ1b]
          _ = 9 * ((Q₀.a : ℤ) * P₀.b - (P₀.a : ℤ) * Q₀.b) +
              3 * ((Q₀.a : ℤ) - (P₀.a : ℤ)) := by ring
          _ = 3 * ((Q₀.a : ℤ) - (P₀.a : ℤ)) := by rw [heq_det]; ring
      rw [hcalc] at h2
      omega
    exact {
      P₁ := P₁
      Q₁ := Q₁
      hP₁_odd := by dsimp [P₁]; omega
      hQ₁_odd := by dsimp [Q₁]; omega
      hdet := hdet1
      s_mul := 2
      s_add := e
      hs_mul_pos := by omega
      hs_mul_le := by omega
      hs_add_le := he_le
      kP := AffineForm.twoVal P.a + 1
      kQ := AffineForm.twoVal Q.a + 1
      hP_eval := fun n => by
        rw [Function.iterate_succ_apply', P.norm_eval]
        change T (P₀.eval (2 * n + (e : ℤ))) = P₁.eval n
        have hrew : P₀.eval (2 * n + (e : ℤ)) =
            2 * ((P₀.a : ℤ) * n) + ((P₀.a : ℤ) * (e : ℤ) + P₀.b) := by
          unfold AffineForm.eval; ring
        have hpar : P₀.eval (2 * n + (e : ℤ)) % 2 = 1 := by rw [hrew]; omega
        rw [T_of_odd hpar, hrew]
        unfold AffineForm.eval
        dsimp [P₁]
        have h3 : 3 * (2 * ((P₀.a : ℤ) * n) + ((P₀.a : ℤ) * (e : ℤ) + P₀.b)) + 1 =
            2 * (3 * (P₀.a : ℤ) * n) + (3 * ((P₀.a : ℤ) * (e : ℤ) + P₀.b) + 1) := by ring
        rw [h3]
        omega
      hQ_eval := fun n => by
        rw [Function.iterate_succ_apply', Q.norm_eval]
        change T (Q₀.eval (2 * n + (e : ℤ))) = Q₁.eval n
        have hrew : Q₀.eval (2 * n + (e : ℤ)) =
            2 * ((Q₀.a : ℤ) * n) + ((Q₀.a : ℤ) * (e : ℤ) + Q₀.b) := by
          unfold AffineForm.eval; ring
        have hpar : Q₀.eval (2 * n + (e : ℤ)) % 2 = 1 := by rw [hrew]; omega
        rw [T_of_odd hpar, hrew]
        unfold AffineForm.eval
        dsimp [Q₁]
        have h3 : 3 * (2 * ((Q₀.a : ℤ) * n) + ((Q₀.a : ℤ) * (e : ℤ) + Q₀.b)) + 1 =
            2 * (3 * (Q₀.a : ℤ) * n) + (3 * ((Q₀.a : ℤ) * (e : ℤ) + Q₀.b) + 1) := by ring
        rw [h3]
        omega
    }

theorem exists_pow_two_sub_one_dvd {u : ℕ} (hu_pos : 0 < u) (hu_odd : u % 2 = 1) :
    ∃ l₀ : ℕ, 1 ≤ l₀ ∧ u ∣ 2 ^ l₀ - 1 := by
  let f : Fin (u + 1) → Fin u := fun k => ⟨2 ^ k.val % u, Nat.mod_lt _ hu_pos⟩
  have hlt : Fintype.card (Fin u) < Fintype.card (Fin (u + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hlt
  have hval : 2 ^ i.val % u = 2 ^ j.val % u := congrArg Fin.val heq
  wlog hlt_ij : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    exact this j i hne.symm heq.symm hval.symm hgt
  refine ⟨j.val - i.val, by omega, ?_⟩
  have hdvd_diff : u ∣ 2 ^ j.val - 2 ^ i.val := by
    have hle : 2 ^ i.val ≤ 2 ^ j.val := Nat.pow_le_pow_right (by omega) hlt_ij.le
    exact (Nat.modEq_iff_dvd' hle).mp hval
  have hfac : 2 ^ j.val - 2 ^ i.val = 2 ^ i.val * (2 ^ (j.val - i.val) - 1) := by
    have hpow : 2 ^ j.val = 2 ^ i.val * 2 ^ (j.val - i.val) := by
      rw [← pow_add, Nat.add_sub_of_le hlt_ij.le]
    rw [hpow, Nat.mul_sub_left_distrib, mul_one]
  rw [hfac] at hdvd_diff
  have hcop : Nat.Coprime u (2 ^ i.val) := by
    apply Nat.Coprime.pow_right
    rw [Nat.coprime_comm]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
  exact hcop.dvd_of_dvd_mul_left hdvd_diff

theorem pow_sub_one_dvd_pow_mul_sub_one (a m : ℕ) (ha : 1 ≤ a) :
    a - 1 ∣ a ^ m - 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : 1 ≤ a ^ m := Nat.one_le_pow m a ha
    have hrew : a ^ (m + 1) - 1 = a * (a ^ m - 1) + (a - 1) := by
      rw [pow_succ', Nat.mul_sub_left_distrib, mul_one]
      have : a ≤ a * a ^ m := Nat.le_mul_of_pos_right a (by omega)
      omega
    rw [hrew]
    exact dvd_add (dvd_mul_of_dvd_right ih a) (dvd_refl _)

theorem exists_good_exp {u : ℕ} (hu_pos : 0 < u) (hu_odd : u % 2 = 1)
    {Δ : ℤ} (hΔ : Δ ≠ 0) :
    ∃ l : ℕ, 1 ≤ l ∧ u ∣ 2 ^ l - 1 ∧ ¬ ((2 : ℤ) ^ l ∣ Δ) := by
  obtain ⟨l₀, hl₀, hdvd0⟩ := exists_pow_two_sub_one_dvd hu_pos hu_odd
  let m := Δ.natAbs + 1
  refine ⟨l₀ * m, Nat.mul_pos hl₀ (by omega), ?_, ?_⟩
  · rw [pow_mul]
    exact dvd_trans hdvd0 (pow_sub_one_dvd_pow_mul_sub_one (2 ^ l₀) m (Nat.one_le_pow l₀ 2 (by omega)))
  · intro hdvd
    have hdvd_nat : 2 ^ (l₀ * m) ∣ Δ.natAbs := by
      have h1 : ((2 ^ (l₀ * m) : ℕ) : ℤ) ∣ Δ := by simpa using hdvd
      exact Int.natCast_dvd.mp h1
    have hpos : 0 < Δ.natAbs := Int.natAbs_pos.mpr hΔ
    have hle : 2 ^ (l₀ * m) ≤ Δ.natAbs := Nat.le_of_dvd hpos hdvd_nat
    have hlt1 : Δ.natAbs < 2 ^ m := by
      have := Nat.lt_two_pow_self (n := Δ.natAbs)
      have : 2 ^ Δ.natAbs ≤ 2 ^ m := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    have hle2 : 2 ^ m ≤ 2 ^ (l₀ * m) :=
      Nat.pow_le_pow_right (by omega) (Nat.le_mul_of_pos_left m hl₀)
    omega

/-- Bundled §2 division parameters and identities for a pair `P, Q` with `P.norm ≠ Q.norm`. -/
structure DivisionData (P Q : AffineForm) where
  red : ReducedPair P Q
  l : ℕ
  hl : 1 ≤ l
  q_div : ℕ
  hq_div : (red.P₁.a : ℤ) * (q_div : ℤ) = (2 : ℤ) ^ l - 1
  E : ℤ
  hE : E = (q_div : ℤ) * ((red.Q₁.a : ℤ) * red.P₁.b - (red.P₁.a : ℤ) * red.Q₁.b)
  j : ℕ
  hj : 1 ≤ j
  b₀ : ℤ
  hb₀_not_dvd : ¬ ((3 : ℤ) ∣ b₀)
  M : ℕ
  hM_def : M = 3 ^ j * red.Q₁.a
  hM_pos : 1 ≤ M
  hM_odd : M % 2 = 1
  r₀ : ℤ
  hr₀_def : r₀ = (3 : ℤ) ^ j * red.Q₁.b + b₀
  hr₀_not_dvd : ¬ ((3 : ℤ) ∣ r₀)
  hP_iter : ∀ n : ℤ,
      T^[l] (red.P₁.eval ((2 : ℤ) ^ l * n + (q_div : ℤ) * red.P₁.b)) = red.P₁.eval n
  hQ_iter : ∀ n : ℤ,
      T^[l] (red.Q₁.eval ((2 : ℤ) ^ l * n + (q_div : ℤ) * red.P₁.b)) =
        (3 : ℤ) ^ j * red.Q₁.eval n + b₀

theorem exists_divisionData (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    Nonempty (DivisionData P Q) := by
  let red := reducePair P Q hne
  let Δ : ℤ := (red.Q₁.a : ℤ) * red.P₁.b - (red.P₁.a : ℤ) * red.Q₁.b
  obtain ⟨l, hl, hdvd, hndvd⟩ := exists_good_exp red.P₁.ha red.hP₁_odd red.hdet
  let q_div : ℕ := (2 ^ l - 1) / red.P₁.a
  have hq_nat : red.P₁.a * q_div = 2 ^ l - 1 := Nat.mul_div_cancel' hdvd
  have hq_div : (red.P₁.a : ℤ) * (q_div : ℤ) = (2 : ℤ) ^ l - 1 := by
    have h1 : 1 ≤ 2 ^ l := Nat.one_le_pow l 2 (by omega)
    have h2 : ((red.P₁.a * q_div : ℕ) : ℤ) = ((2 ^ l - 1 : ℕ) : ℤ) := congrArg Nat.cast hq_nat
    push_cast [h1] at h2
    exact h2
  let E : ℤ := (q_div : ℤ) * Δ
  have hE_not_dvd : ¬ ((2 : ℤ) ^ l ∣ E) := by
    intro h2E
    have hmul : (red.P₁.a : ℤ) * E = ((2 : ℤ) ^ l - 1) * Δ := by
      dsimp [E]
      calc (red.P₁.a : ℤ) * ((q_div : ℤ) * Δ)
          = ((red.P₁.a : ℤ) * (q_div : ℤ)) * Δ := by ring
        _ = ((2 : ℤ) ^ l - 1) * Δ := by rw [hq_div]
    have h2mul : (2 : ℤ) ^ l ∣ ((2 : ℤ) ^ l - 1) * Δ := by
      rw [← hmul]; exact dvd_mul_of_dvd_right h2E _
    have hsub : Δ = (2 : ℤ) ^ l * Δ - ((2 : ℤ) ^ l - 1) * Δ := by ring
    apply hndvd
    change (2 : ℤ) ^ l ∣ Δ
    rw [hsub]
    exact dvd_sub (dvd_mul_right _ _) h2mul
  let j := oddCount l E
  have hj : 1 ≤ j := oddCount_pos_of_not_dvd hE_not_dvd
  let b₀ := T^[l] E
  have hb₀ : ¬ ((3 : ℤ) ∣ b₀) := not_three_dvd_T_iter_of_oddCount_pos l E hj
  let M := 3 ^ j * red.Q₁.a
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.pow_pos (by omega)) red.Q₁.ha
  have h3pow_odd : 3 ^ j % 2 = 1 := by
    induction j with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih]
  have hM_odd : M % 2 = 1 := by
    dsimp [M]
    rw [Nat.mul_mod, h3pow_odd, red.hQ₁_odd]
  let r₀ : ℤ := (3 : ℤ) ^ j * red.Q₁.b + b₀
  have hr₀ : ¬ ((3 : ℤ) ∣ r₀) := by
    intro hd
    have h3j : (3 : ℤ) ∣ (3 : ℤ) ^ j := dvd_pow_self 3 (by omega)
    have hterm : (3 : ℤ) ∣ (3 : ℤ) ^ j * red.Q₁.b := dvd_mul_of_dvd_left h3j _
    have : (3 : ℤ) ∣ b₀ := by
      have hb : b₀ = r₀ - (3 : ℤ) ^ j * red.Q₁.b := by dsimp [r₀]; ring
      rw [hb]; exact dvd_sub hd hterm
    exact hb₀ this
  refine ⟨{
    red := red
    l := l
    hl := hl
    q_div := q_div
    hq_div := hq_div
    E := E
    hE := rfl
    j := j
    hj := hj
    b₀ := b₀
    hb₀_not_dvd := hb₀
    M := M
    hM_def := rfl
    hM_pos := hM_pos
    hM_odd := hM_odd
    r₀ := r₀
    hr₀_def := rfl
    hr₀_not_dvd := hr₀
    hP_iter := fun n => by
      have hev : red.P₁.eval ((2 : ℤ) ^ l * n + (q_div : ℤ) * red.P₁.b) =
          (2 : ℤ) ^ l * red.P₁.eval n := by
        unfold AffineForm.eval
        calc (red.P₁.a : ℤ) * ((2 : ℤ) ^ l * n + (q_div : ℤ) * red.P₁.b) + red.P₁.b
            = (2 : ℤ) ^ l * ((red.P₁.a : ℤ) * n) +
              ((red.P₁.a : ℤ) * (q_div : ℤ) + 1) * red.P₁.b := by ring
          _ = (2 : ℤ) ^ l * ((red.P₁.a : ℤ) * n + red.P₁.b) := by rw [hq_div]; ring
      rw [hev, T_iter_pow_two_mul]
    hQ_iter := fun n => by
      have hev : red.Q₁.eval ((2 : ℤ) ^ l * n + (q_div : ℤ) * red.P₁.b) =
          (2 : ℤ) ^ l * red.Q₁.eval n + E := by
        unfold AffineForm.eval
        dsimp [E, Δ]
        have h1 : (red.Q₁.a : ℤ) * ((2 : ℤ) ^ l * n + (q_div : ℤ) * red.P₁.b) + red.Q₁.b -
            ((2 : ℤ) ^ l * ((red.Q₁.a : ℤ) * n + red.Q₁.b) +
              (q_div : ℤ) * ((red.Q₁.a : ℤ) * red.P₁.b - (red.P₁.a : ℤ) * red.Q₁.b)) =
            ((red.P₁.a : ℤ) * (q_div : ℤ) - ((2 : ℤ) ^ l - 1)) * red.Q₁.b := by ring
        rw [hq_div] at h1
        linarith
      rw [hev, T_iter_add_pow_two]
  }⟩

namespace DivisionData

variable {P Q : AffineForm} (D : DivisionData P Q)

/-- Reduced parameter `n = (Z - r₀) / M`. -/
def nParam (Z : ℤ) : ℤ := (Z - D.r₀) / (D.M : ℤ)

/-- Shifted parameter `n' = 2^l * n + q_div * v`. -/
def nPrime (Z : ℤ) : ℤ := (2 : ℤ) ^ D.l * D.nParam Z + (D.q_div : ℤ) * D.red.P₁.b

/-- Original parameter `s_mul * n + s_add` feeding into `P` and `Q`. -/
def origParam (n : ℤ) : ℤ := (D.red.s_mul : ℤ) * n + (D.red.s_add : ℤ)

theorem div_step_identities {Z : ℤ} (hdvd : (D.M : ℤ) ∣ Z - D.r₀) :
    (3 : ℤ) ^ D.j ∣ Z - D.b₀ ∧
    (Z - D.b₀) / (3 : ℤ) ^ D.j = D.red.Q₁.eval (D.nParam Z) ∧
    T^[D.l] (D.red.Q₁.eval (D.nPrime Z)) = Z ∧
    T^[D.l] (D.red.P₁.eval (D.nPrime Z)) = D.red.P₁.eval (D.nParam Z) := by
  have hMne : (D.M : ℤ) ≠ 0 := by have := D.hM_pos; omega
  have hZeq : Z = (D.M : ℤ) * D.nParam Z + D.r₀ := by
    unfold nParam
    have := Int.mul_ediv_cancel' hdvd
    linarith
  have h3ne : (3 : ℤ) ^ D.j ≠ 0 := pow_ne_zero D.j (by norm_num)
  have hZsub : Z - D.b₀ = (3 : ℤ) ^ D.j * D.red.Q₁.eval (D.nParam Z) := by
    conv_lhs => rw [hZeq, D.hM_def, D.hr₀_def]
    unfold AffineForm.eval
    push_cast
    ring
  refine ⟨⟨D.red.Q₁.eval (D.nParam Z), hZsub⟩, ?_, ?_, ?_⟩
  · rw [hZsub, Int.mul_ediv_cancel_left _ h3ne]
  · rw [nPrime, D.hQ_iter]
    linarith
  · rw [nPrime, D.hP_iter]

/-- Charging lemma (§2): if the extra division `(4)` changes the label `g` at `Z ≡ r₀ (mod M)`
and both charged parameters lie above all defects of `g`, then `g ∘ P ≠ g ∘ Q` at one of the
two original affine parameters `origParam (nParam Z)` or `origParam (nPrime Z)`. -/
theorem charging {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {Z : ℤ} (hdvd : (D.M : ℤ) ∣ Z - D.r₀)
    (hn0 : 0 ≤ D.origParam (D.nParam Z))
    (hn'0 : 0 ≤ D.origParam (D.nPrime Z))
    (hP1 : ((2 ^ D.red.kP * D₀ : ℕ) : ℤ) ≤ P.eval (D.origParam (D.nParam Z)))
    (hQ1 : ((2 ^ D.red.kQ * D₀ : ℕ) : ℤ) ≤ Q.eval (D.origParam (D.nParam Z)))
    (hP2 : ((2 ^ (D.red.kP + D.l) * D₀ : ℕ) : ℤ) ≤ P.eval (D.origParam (D.nPrime Z)))
    (hQ2 : ((2 ^ (D.red.kQ + D.l) * D₀ : ℕ) : ℤ) ≤ Q.eval (D.origParam (D.nPrime Z)))
    (hchg : g Z.toNat ≠ g (((Z - D.b₀) / (3 : ℤ) ^ D.j).toNat)) :
    g (P.evalNat (D.origParam (D.nParam Z)).toNat) ≠
      g (Q.evalNat (D.origParam (D.nParam Z)).toNat) ∨
    g (P.evalNat (D.origParam (D.nPrime Z)).toNat) ≠
      g (Q.evalNat (D.origParam (D.nPrime Z)).toNat) := by
  obtain ⟨_, hQdiv, hQZ, hPP⟩ := D.div_step_identities hdvd
  let m1 : ℕ := (D.origParam (D.nParam Z)).toNat
  let m2 : ℕ := (D.origParam (D.nPrime Z)).toNat
  have hm1 : (m1 : ℤ) = D.origParam (D.nParam Z) := Int.toNat_of_nonneg hn0
  have hm2 : (m2 : ℤ) = D.origParam (D.nPrime Z) := Int.toNat_of_nonneg hn'0
  have hP1_nn : 0 ≤ P.eval (m1 : ℤ) := by rw [hm1]; exact le_trans (Nat.cast_nonneg _) hP1
  have hQ1_nn : 0 ≤ Q.eval (m1 : ℤ) := by rw [hm1]; exact le_trans (Nat.cast_nonneg _) hQ1
  have hP2_nn : 0 ≤ P.eval (m2 : ℤ) := by rw [hm2]; exact le_trans (Nat.cast_nonneg _) hP2
  have hQ2_nn : 0 ≤ Q.eval (m2 : ℤ) := by rw [hm2]; exact le_trans (Nat.cast_nonneg _) hQ2
  have hP1_nat : 2 ^ D.red.kP * D₀ ≤ P.evalNat m1 := by
    have := AffineForm.evalNat_cast_eq hP1_nn; rw [hm1] at this; omega
  have hQ1_nat : 2 ^ D.red.kQ * D₀ ≤ Q.evalNat m1 := by
    have := AffineForm.evalNat_cast_eq hQ1_nn; rw [hm1] at this; omega
  have hP2_nat : 2 ^ (D.red.kP + D.l) * D₀ ≤ P.evalNat m2 := by
    have := AffineForm.evalNat_cast_eq hP2_nn; rw [hm2] at this; omega
  have hQ2_nat : 2 ^ (D.red.kQ + D.l) * D₀ ≤ Q.evalNat m2 := by
    have := AffineForm.evalNat_cast_eq hQ2_nn; rw [hm2] at this; omega
  -- Evaluate the iterates in ℤ and match to `shortcutStep` iterates in ℕ
  have hP1_step : (shortcutStep^[D.red.kP] (P.evalNat m1) : ℤ) = D.red.P₁.eval (D.nParam Z) := by
    rw [← T_iter_natCast, AffineForm.evalNat_cast_eq hP1_nn, hm1, origParam, D.red.hP_eval]
  have hQ1_step : (shortcutStep^[D.red.kQ] (Q.evalNat m1) : ℤ) = (Z - D.b₀) / (3 : ℤ) ^ D.j := by
    rw [← T_iter_natCast, AffineForm.evalNat_cast_eq hQ1_nn, hm1, origParam, D.red.hQ_eval, hQdiv]
  have hP2_step : (shortcutStep^[D.red.kP + D.l] (P.evalNat m2) : ℤ) =
      D.red.P₁.eval (D.nParam Z) := by
    rw [← T_iter_natCast, AffineForm.evalNat_cast_eq hP2_nn, hm2, origParam,
      Nat.add_comm D.red.kP D.l, Function.iterate_add_apply, D.red.hP_eval, hPP]
  have hQ2_step : (shortcutStep^[D.red.kQ + D.l] (Q.evalNat m2) : ℤ) = Z := by
    rw [← T_iter_natCast, AffineForm.evalNat_cast_eq hQ2_nn, hm2, origParam,
      Nat.add_comm D.red.kQ D.l, Function.iterate_add_apply, D.red.hQ_eval, hQZ]
  have hP_eq : shortcutStep^[D.red.kP] (P.evalNat m1) =
      shortcutStep^[D.red.kP + D.l] (P.evalNat m2) := by
    apply Int.ofNat_inj.mp; rw [hP1_step, hP2_step]
  have hQ1_eq : shortcutStep^[D.red.kQ] (Q.evalNat m1) = ((Z - D.b₀) / (3 : ℤ) ^ D.j).toNat := by
    apply Int.ofNat_inj.mp
    rw [hQ1_step, Int.toNat_of_nonneg (by rw [← hQ1_step]; exact Nat.cast_nonneg _)]
  have hQ2_eq : shortcutStep^[D.red.kQ + D.l] (Q.evalNat m2) = Z.toNat := by
    apply Int.ofNat_inj.mp
    rw [hQ2_step, Int.toNat_of_nonneg (by rw [← hQ2_step]; exact Nat.cast_nonneg _)]
  have hgP1 := hdef.iter_eq hP1_nat
  have hgQ1 := hdef.iter_eq hQ1_nat
  have hgP2 := hdef.iter_eq hP2_nat
  have hgQ2 := hdef.iter_eq hQ2_nat
  rw [hQ1_eq] at hgQ1
  rw [hQ2_eq] at hgQ2
  by_contra hboth
  push Not at hboth
  obtain ⟨h1, h2⟩ := hboth
  apply hchg
  calc g Z.toNat
      = g (Q.evalNat m2) := hgQ2
    _ = g (P.evalNat m2) := h2.symm
    _ = g (shortcutStep^[D.red.kP + D.l] (P.evalNat m2)) := hgP2.symm
    _ = g (shortcutStep^[D.red.kP] (P.evalNat m1)) := by rw [hP_eq]
    _ = g (P.evalNat m1) := hgP1
    _ = g (Q.evalNat m1) := h1
    _ = g (((Z - D.b₀) / (3 : ℤ) ^ D.j).toNat) := hgQ1.symm

end DivisionData

/-- Inverse of `2` in `ZMod M` when `M` is odd. -/
def inv2Mod (M : ℕ) : ZMod M := (((M + 1) / 2 : ℕ) : ZMod M)

theorem two_mul_inv2Mod {M : ℕ} (hM : M % 2 = 1) : (2 : ZMod M) * inv2Mod M = 1 := by
  unfold inv2Mod
  have h : 2 * ((M + 1) / 2) = M + 1 := by omega
  have hcast : ((2 * ((M + 1) / 2) : ℕ) : ZMod M) = ((M + 1 : ℕ) : ZMod M) := congrArg Nat.cast h
  push_cast at hcast
  simpa using hcast

theorem inv2Mod_mul_two {M : ℕ} (hM : M % 2 = 1) : inv2Mod M * (2 : ZMod M) = 1 := by
  rw [mul_comm]; exact two_mul_inv2Mod hM

/-- Formal Collatz map on `ZMod M`: `false ↦ x / 2`, `true ↦ (3x + 1) / 2`. -/
def modStep (M : ℕ) (b : Bool) (x : ZMod M) : ZMod M :=
  if b then inv2Mod M * (3 * x + 1) else inv2Mod M * x

/-- Apply a chronological list of formal parity steps on `ZMod M`. -/
def applyModWord (M : ℕ) : List Bool → ZMod M → ZMod M
  | [], x => x
  | b :: bs, x => applyModWord M bs (modStep M b x)

theorem applyModWord_append (M : ℕ) (w₁ w₂ : List Bool) (x : ZMod M) :
    applyModWord M (w₁ ++ w₂) x = applyModWord M w₂ (applyModWord M w₁ x) := by
  induction w₁ generalizing x with
  | nil => rfl
  | cons b bs ih => simp [applyModWord, ih]

theorem applyModWord_replicate (M : ℕ) (k : ℕ) (b : Bool) (x : ZMod M) :
    applyModWord M (List.replicate k b) x = (modStep M b)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate_succ, applyModWord, Function.iterate_succ_apply, ih]

/-- Reduction of `T z` modulo an odd `M` matches `modStep`. -/
theorem T_cast_zmod {M : ℕ} (hM : M % 2 = 1) (z : ℤ) :
    ((T z : ℤ) : ZMod M) = modStep M (decide (z % 2 ≠ 0)) (z : ZMod M) := by
  by_cases hz : z % 2 = 0
  · have hdec : decide (z % 2 ≠ 0) = false := by simp [hz]
    rw [hdec, modStep, ite_eq_right (by decide)]
    have h2 : (2 : ℤ) * T z = z := by rw [T_of_even hz]; omega
    have hc : (((2 : ℤ) * T z : ℤ) : ZMod M) = (z : ZMod M) := congrArg Int.cast h2
    calc ((T z : ℤ) : ZMod M)
        = (inv2Mod M * 2) * ((T z : ℤ) : ZMod M) := by rw [inv2Mod_mul_two hM, one_mul]
      _ = inv2Mod M * (2 * ((T z : ℤ) : ZMod M)) := by ring
      _ = inv2Mod M * (z : ZMod M) := by rw [← hc]; push_cast; rfl
  · have hz1 : z % 2 = 1 := by omega
    have hdec : decide (z % 2 ≠ 0) = true := by simp [hz]
    rw [hdec, modStep, ite_eq_left rfl]
    have h2 : (2 : ℤ) * T z = 3 * z + 1 := by rw [T_of_odd hz1]; omega
    have hc : (((2 : ℤ) * T z : ℤ) : ZMod M) = ((3 * z + 1 : ℤ) : ZMod M) := congrArg Int.cast h2
    calc ((T z : ℤ) : ZMod M)
        = (inv2Mod M * 2) * ((T z : ℤ) : ZMod M) := by rw [inv2Mod_mul_two hM, one_mul]
      _ = inv2Mod M * (2 * ((T z : ℤ) : ZMod M)) := by ring
      _ = inv2Mod M * (3 * (z : ZMod M) + 1) := by
          have : (2 : ZMod M) * ((T z : ℤ) : ZMod M) = 3 * (z : ZMod M) + 1 := by
            push_cast at hc; exact hc
          rw [this]

theorem castHom_inv2Mod {M d : ℕ} (hd : d ∣ M) (hM : M % 2 = 1) :
    ZMod.castHom hd (ZMod d) (inv2Mod M) = inv2Mod d := by
  have hd_odd : d % 2 = 1 := by
    obtain ⟨k, rfl⟩ := hd
    by_contra hne
    have : d % 2 = 0 := by omega
    have : (d * k) % 2 = 0 := by rw [Nat.mul_mod, this]; simp
    omega
  have h1 : (2 : ZMod d) * ZMod.castHom hd (ZMod d) (inv2Mod M) = 1 := by
    have h := congrArg (ZMod.castHom hd (ZMod d)) (two_mul_inv2Mod hM)
    rwa [map_mul, map_ofNat, map_one] at h
  calc ZMod.castHom hd (ZMod d) (inv2Mod M)
      = (inv2Mod d * 2) * ZMod.castHom hd (ZMod d) (inv2Mod M) := by
          rw [inv2Mod_mul_two hd_odd, one_mul]
    _ = inv2Mod d * (2 * ZMod.castHom hd (ZMod d) (inv2Mod M)) := by ring
    _ = inv2Mod d := by rw [h1, mul_one]

theorem castHom_modStep {M d : ℕ} (hd : d ∣ M) (hM : M % 2 = 1) (b : Bool) (x : ZMod M) :
    ZMod.castHom hd (ZMod d) (modStep M b x) = modStep d b (ZMod.castHom hd (ZMod d) x) := by
  cases b
  · simp only [modStep, Bool.false_eq_true, ↓reduceIte, map_mul, castHom_inv2Mod hd hM]
  · simp only [modStep, ↓reduceIte, map_mul, map_add, map_ofNat, map_one, castHom_inv2Mod hd hM]

theorem castHom_applyModWord {M d : ℕ} (hd : d ∣ M) (hM : M % 2 = 1) (w : List Bool) (x : ZMod M) :
    ZMod.castHom hd (ZMod d) (applyModWord M w x) =
      applyModWord d w (ZMod.castHom hd (ZMod d) x) := by
  induction w generalizing x with
  | nil => rfl
  | cons b bs ih => simp [applyModWord, castHom_modStep hd hM, ih]

theorem modStep_true_neg_one {M : ℕ} (hM : M % 2 = 1) :
    modStep M true (-1 : ZMod M) = -1 := by
  simp only [modStep, ite_true]
  calc inv2Mod M * (3 * (-1 : ZMod M) + 1)
      = -(inv2Mod M * 2) := by ring
    _ = -1 := by rw [inv2Mod_mul_two hM]

theorem modStep_true_iter_neg_one {M : ℕ} (hM : M % 2 = 1) (k : ℕ) :
    applyModWord M (List.replicate k true) (-1 : ZMod M) = -1 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, applyModWord, modStep_true_neg_one hM, ih]

/-- Factor any odd positive integer as `3^e * M'` with `M'` coprime to `6`. -/
theorem factor_three_part : ∀ (M : ℕ), 0 < M → M % 2 = 1 →
    ∃ e M' : ℕ, M = 3 ^ e * M' ∧ M' % 2 = 1 ∧ M' % 3 ≠ 0 := by
  intro M
  induction M using Nat.strong_induction_on with
  | ind M ih =>
    intro hpos hodd
    by_cases h3 : M % 3 = 0
    · have hdiv_pos : 0 < M / 3 := by omega
      have hdiv_lt : M / 3 < M := Nat.div_lt_self hpos (by omega)
      have hM_eq : 3 * (M / 3) = M := by omega
      have hdiv_odd : (M / 3) % 2 = 1 := by omega
      obtain ⟨e, M', heq, hM'2, hM'3⟩ := ih (M / 3) hdiv_lt hdiv_pos hdiv_odd
      refine ⟨e + 1, M', ?_, hM'2, hM'3⟩
      calc M = 3 * (M / 3) := hM_eq.symm
        _ = 3 * (3 ^ e * M') := by rw [heq]
        _ = 3 ^ (e + 1) * M' := by ring
    · exact ⟨0, M, by simp, hodd, h3⟩

/-- Any bijection on a finite type has a positive power equal to the identity. -/
theorem exists_iter_eq_id_of_bijective {α : Type*} [Fintype α] [DecidableEq α] {f : α → α}
    (hf : Function.Bijective f) :
    ∃ m : ℕ, 1 ≤ m ∧ ∀ x : α, f^[m] x = x := by
  have hfin : Fintype.card (α → α) < Fintype.card (Fin (Fintype.card (α → α) + 1)) := by simp
  obtain ⟨i, j, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (Fintype.card (α → α) + 1) => f^[k.val]) hfin
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hne (Fin.ext h)
      omega
    exact this j i hne.symm heq.symm hgt
  refine ⟨j.val - i.val, by omega, fun x => ?_⟩
  have hfx : f^[i.val] (f^[j.val - i.val] x) = f^[i.val] x := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hlt.le]
    exact (congrFun heq x).symm
  exact (hf.1.iterate i.val) hfx

/-- Iterating a word `k` times corresponds to `List.flatten (List.replicate k w)`. -/
def repeatWord (k : ℕ) (w : List Bool) : List Bool :=
  (List.replicate k w).flatten

theorem applyModWord_repeatWord (M : ℕ) (k : ℕ) (w : List Bool) (x : ZMod M) :
    applyModWord M (repeatWord k w) x = (applyModWord M w)^[k] x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    unfold repeatWord
    rw [List.replicate_succ, List.flatten_cons, applyModWord_append, Function.iterate_succ_apply]
    exact ih (applyModWord M w x)

/-- Modulo `M'` coprime to `6`, the two formal maps act transitively on `ZMod M'`. -/
theorem coprime_six_transitive {M' : ℕ} (h2 : M' % 2 = 1) (h3 : M' % 3 ≠ 0)
    (x y : ZMod M') :
    ∃ w : List Bool, applyModWord M' w x = y := by
  have hM'_pos : 0 < M' := by omega
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  -- Step 1: `f₀ = modStep M' false` is bijective, so `f₀⁻¹ = (2 * ·)` is realized by a word.
  have hf0_bij : Function.Bijective (modStep M' false) := by
    rw [Finite.injective_iff_bijective.symm]
    intro a b hab
    simp only [modStep, Bool.false_eq_true, ↓reduceIte] at hab
    have hmul := congrArg (fun t => (2 : ZMod M') * t) hab
    simpa only [← mul_assoc, two_mul_inv2Mod h2, one_mul] using hmul
  obtain ⟨m0, hm0, hm0_id⟩ := exists_iter_eq_id_of_bijective hf0_bij
  let w_dbl : List Bool := List.replicate (m0 - 1) false
  have hw_dbl : ∀ z : ZMod M', applyModWord M' w_dbl z = 2 * z := by
    intro z
    rw [applyModWord_replicate]
    have h1 : (modStep M' false)^[m0] (2 * z) = 2 * z := hm0_id (2 * z)
    have hstep : modStep M' false (2 * z) = z := by
      simp only [modStep, Bool.false_eq_true, ↓reduceIte]
      rw [← mul_assoc, inv2Mod_mul_two h2, one_mul]
    have hm0' : m0 = (m0 - 1) + 1 := by omega
    rw [hm0', Function.iterate_succ_apply, hstep] at h1
    exact h1
  -- Step 2: `g₁(z) = 3z + 1` is realized by `[true] ++ w_dbl`.
  let w_g1 : List Bool := [true] ++ w_dbl
  have hw_g1 : ∀ z : ZMod M', applyModWord M' w_g1 z = 3 * z + 1 := by
    intro z
    rw [applyModWord_append, applyModWord, applyModWord, hw_dbl]
    simp only [modStep, ↓reduceIte]
    rw [← mul_assoc, two_mul_inv2Mod h2, one_mul]
  -- Step 3: `g₂(z) = 3z + 2` is realized by `[false] ++ w_g1 ++ w_dbl`.
  let w_g2 : List Bool := [false] ++ w_g1 ++ w_dbl
  have hw_g2 : ∀ z : ZMod M', applyModWord M' w_g2 z = 3 * z + 2 := by
    intro z
    rw [applyModWord_append, applyModWord_append, applyModWord, applyModWord, hw_g1, hw_dbl]
    simp only [modStep, Bool.false_eq_true, ↓reduceIte]
    calc (2 : ZMod M') * (3 * (inv2Mod M' * z) + 1)
        = 3 * ((2 * inv2Mod M') * z) + 2 := by ring
      _ = 3 * z + 2 := by rw [two_mul_inv2Mod h2, one_mul]
  -- Step 4: `g₁` is bijective since `gcd(3, M') = 1`, so `g₁⁻¹` is realized by a word.
  have h3_unit : ∃ inv3 : ZMod M', inv3 * (3 : ZMod M') = 1 := by
    have hcop : Nat.Coprime 3 M' := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    refine ⟨((Nat.gcdA 3 M' : ℤ) : ZMod M'), ?_⟩
    have hbez : (3 : ℤ) * Nat.gcdA 3 M' + (M' : ℤ) * Nat.gcdB 3 M' = 1 := by
      have := Nat.gcd_eq_gcd_ab 3 M'
      rw [hcop.gcd_eq_one] at this
      omega
    have hc : (((3 : ℤ) * Nat.gcdA 3 M' + (M' : ℤ) * Nat.gcdB 3 M' : ℤ) : ZMod M') = 1 :=
      (congrArg Int.cast hbez).trans Int.cast_one
    push_cast at hc
    simp only [ZMod.natCast_self, zero_mul, add_zero] at hc
    rwa [mul_comm] at hc
  obtain ⟨inv3, hinv3⟩ := h3_unit
  have hg1_bij : Function.Bijective (applyModWord M' w_g1) := by
    rw [Finite.injective_iff_bijective.symm]
    intro a b hab
    rw [hw_g1, hw_g1] at hab
    have h3eq : (3 : ZMod M') * a = 3 * b := add_right_cancel hab
    have hmul := congrArg (fun t => inv3 * t) h3eq
    simpa only [← mul_assoc, hinv3, one_mul] using hmul
  obtain ⟨m1, hm1, hm1_id⟩ := exists_iter_eq_id_of_bijective hg1_bij
  let w_g1_inv : List Bool := repeatWord (m1 - 1) w_g1
  have hw_g1_inv : ∀ z : ZMod M', applyModWord M' w_g1 (applyModWord M' w_g1_inv z) = z := by
    intro z
    rw [applyModWord_repeatWord]
    have h1 : (applyModWord M' w_g1)^[m1] z = z := hm1_id z
    have hm1' : m1 = (m1 - 1) + 1 := by omega
    rw [hm1', Function.iterate_succ_apply'] at h1
    exact h1
  -- Step 5: `w_inc = w_g1_inv ++ w_g2` implements `z ↦ z + 1`.
  let w_inc : List Bool := w_g1_inv ++ w_g2
  have hw_inc : ∀ z : ZMod M', applyModWord M' w_inc z = z + 1 := by
    intro z
    rw [applyModWord_append, hw_g2]
    have h := hw_g1_inv z
    rw [hw_g1] at h
    calc 3 * applyModWord M' w_g1_inv z + 2
        = (3 * applyModWord M' w_g1_inv z + 1) + 1 := by ring
      _ = z + 1 := by rw [h]
  -- Step 6: Repeating `w_inc` `(y - x).val` times maps `x` to `y`.
  let k : ℕ := (y - x).val
  refine ⟨repeatWord k w_inc, ?_⟩
  rw [applyModWord_repeatWord]
  have hiter : ∀ (n : ℕ) (z : ZMod M'), (applyModWord M' w_inc)^[n] z = z + (n : ZMod M') := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih, hw_inc]
      push_cast; ring
  rw [hiter, ZMod.natCast_zmod_val]
  ring

theorem pow_three_odd (e : ℕ) : 3 ^ e % 2 = 1 := by
  induction e with
  | zero => rfl
  | succ k ih => rw [pow_succ, Nat.mul_mod, ih]

theorem modStep_true_add_one {e : ℕ} (x : ZMod (3 ^ e)) :
    modStep (3 ^ e) true x + 1 = inv2Mod (3 ^ e) * 3 * (x + 1) := by
  simp only [modStep, ↓reduceIte]
  have h2 := inv2Mod_mul_two (pow_three_odd e)
  calc inv2Mod (3 ^ e) * (3 * x + 1) + 1
      = inv2Mod (3 ^ e) * (3 * x + 1) + inv2Mod (3 ^ e) * 2 := by rw [h2]
    _ = inv2Mod (3 ^ e) * 3 * (x + 1) := by ring

theorem modStep_true_iter_pow_three (e : ℕ) (x : ZMod (3 ^ e)) :
    applyModWord (3 ^ e) (List.replicate e true) x = -1 := by
  rw [applyModWord_replicate]
  have hiter : ∀ (k : ℕ) (z : ZMod (3 ^ e)),
      (modStep (3 ^ e) true)^[k] z + 1 = (inv2Mod (3 ^ e) * 3) ^ k * (z + 1) := by
    intro k
    induction k with
    | zero => intro z; simp
    | succ k ih =>
      intro z
      rw [Function.iterate_succ_apply', modStep_true_add_one, ih]
      ring
  have h := hiter e x
  have h3e : ((3 : ZMod (3 ^ e)) ^ e) = 0 := by
    calc ((3 : ZMod (3 ^ e)) ^ e)
        = ((3 ^ e : ℕ) : ZMod (3 ^ e)) := by push_cast; rfl
      _ = 0 := ZMod.natCast_self (3 ^ e)
  rw [mul_pow, h3e, mul_zero, zero_mul] at h
  exact eq_neg_of_add_eq_zero_left h

/-- Elementary lifting-the-exponent identity: `4^(3^(k-1)) = 1 + 3^k * c` with `3 ∤ c`. -/
theorem four_pow_three_pow : ∀ (k : ℕ), 1 ≤ k →
    ∃ c : ℕ, ¬ (3 ∣ c) ∧ 4 ^ (3 ^ (k - 1)) = 1 + 3 ^ k * c
  | 0, h => by omega
  | 1, _ => ⟨1, by omega, by norm_num⟩
  | k + 2, _ => by
    obtain ⟨c, hc, heq⟩ := four_pow_three_pow (k + 1) (by omega)
    have hpow : 4 ^ (3 ^ (k + 1)) = (4 ^ (3 ^ k)) ^ 3 := by
      rw [pow_succ, pow_mul]
    simp only [Nat.add_sub_cancel] at heq
    rw [show k + 2 - 1 = k + 1 by omega, hpow, heq]
    let c' := c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3
    refine ⟨c', ?_, ?_⟩
    · intro hdvd
      have h1 : 3 ∣ 3 ^ (k + 1) * c ^ 2 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h2 : 3 ∣ 3 ^ (2 * k + 1) * c ^ 3 := dvd_mul_of_dvd_left (dvd_pow_self 3 (by omega)) _
      have h3 : 3 ∣ 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3 := dvd_add h1 h2
      have h4 : c = c' - (3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3) := by
        dsimp [c']; omega
      rw [h4] at hc
      exact hc (Nat.dvd_sub hdvd h3)
    · dsimp [c']
      have h31 : 3 ^ (k + 2) * 3 ^ (k + 1) = 3 * (3 ^ (k + 1)) ^ 2 := by
        rw [pow_succ, pow_succ]; ring
      have h32 : 3 ^ (k + 2) * 3 ^ (2 * k + 1) = (3 ^ (k + 1)) ^ 3 := by
        calc 3 ^ (k + 2) * 3 ^ (2 * k + 1)
            = 3 ^ ((k + 2) + (2 * k + 1)) := (pow_add 3 _ _).symm
          _ = 3 ^ ((k + 1) * 3) := by congr 1; omega
          _ = (3 ^ (k + 1)) ^ 3 := pow_mul 3 (k + 1) 3
      calc (1 + 3 ^ (k + 1) * c) ^ 3
          = 1 + 3 * 3 ^ (k + 1) * c + 3 * (3 ^ (k + 1)) ^ 2 * c ^ 2 +
              (3 ^ (k + 1)) ^ 3 * c ^ 3 := by ring
        _ = 1 + 3 ^ (k + 2) * c + (3 ^ (k + 2) * 3 ^ (k + 1)) * c ^ 2 +
              (3 ^ (k + 2) * 3 ^ (2 * k + 1)) * c ^ 3 := by
            rw [← h31, ← h32, pow_succ]; ring
        _ = 1 + 3 ^ (k + 2) * (c + 3 ^ (k + 1) * c ^ 2 + 3 ^ (2 * k + 1) * c ^ 3) := by ring

theorem one_add_mul_pow_mod (e c q : ℕ) (he : 1 ≤ e) :
    (1 + 3 ^ e * c) ^ q % 3 ^ (e + 1) = (1 + 3 ^ e * c * q) % 3 ^ (e + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [pow_succ, Nat.mul_mod, ih, ← Nat.mul_mod]
    have hmul : (1 + 3 ^ e * c * q) * (1 + 3 ^ e * c) =
        (1 + 3 ^ e * c * (q + 1)) + 3 ^ (e + 1) * (3 ^ (e - 1) * c ^ 2 * q) := by
      have h3 : 3 ^ (e + 1) * 3 ^ (e - 1) = 3 ^ e * 3 ^ e := by
        rw [← pow_add, ← pow_add]
        congr 1; omega
      calc (1 + 3 ^ e * c * q) * (1 + 3 ^ e * c)
          = (1 + 3 ^ e * c * (q + 1)) + (3 ^ e * 3 ^ e) * c ^ 2 * q := by ring
        _ = (1 + 3 ^ e * c * (q + 1)) + 3 ^ (e + 1) * (3 ^ (e - 1) * c ^ 2 * q) := by
            rw [← h3]; ring
    rw [hmul, Nat.add_mul_mod_self_left]

/-- Exact multiplicative order of `2` modulo `3^e`: `2^d ≡ 1 (mod 3^e)` implies `2 * 3^(e-1) ∣ d`. -/
theorem order_two_mod_three_pow : ∀ (e : ℕ), 1 ≤ e → ∀ (d : ℕ),
    2 ^ d % 3 ^ e = 1 → 2 * 3 ^ (e - 1) ∣ d
  | 0, h, _, _ => by omega
  | 1, _, d, hd => by
    simp only [Nat.sub_self, pow_zero, mul_one, pow_one] at hd ⊢
    by_contra hodd
    have h2 : d = 2 * (d / 2) + 1 := by omega
    rw [h2, pow_add, pow_mul, pow_one] at hd
    have h4 : (2 ^ 2) ^ (d / 2) % 3 = 1 := by
      induction (d / 2) with
      | zero => rfl
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih]; norm_num
    rw [Nat.mul_mod, h4] at hd
    omega
  | e + 2, _, d, hd => by
    have hd_prev : 2 ^ d % 3 ^ (e + 1) = 1 := by
      have hdiv : 3 ^ (e + 1) ∣ 3 ^ (e + 2) := ⟨3, (pow_succ 3 (e + 1)).symm⟩
      have := Nat.mod_mod_of_dvd (2 ^ d) hdiv
      rw [hd] at this
      have h1 : 1 < 3 ^ (e + 1) := by
        calc 1 < 3 ^ 1 := by norm_num
          _ ≤ 3 ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
      rw [Nat.mod_eq_of_lt h1] at this
      exact this.symm
    have hprev := order_two_mod_three_pow (e + 1) (by omega) d hd_prev
    simp only [Nat.add_sub_cancel] at hprev ⊢
    obtain ⟨q, hq⟩ := hprev
    obtain ⟨c, hc, hlift⟩ := four_pow_three_pow (e + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hlift
    have hpow : 2 ^ d = (1 + 3 ^ (e + 1) * c) ^ q := by
      calc 2 ^ d = 2 ^ (2 * (3 ^ e * q)) := by rw [hq]; ring_nf
        _ = (2 ^ 2) ^ (3 ^ e * q) := by rw [pow_mul]
        _ = (4 ^ (3 ^ e)) ^ q := by norm_num [pow_mul]
        _ = (1 + 3 ^ (e + 1) * c) ^ q := by rw [hlift]
    rw [hpow, one_add_mul_pow_mod (e + 1) c q (by omega)] at hd
    have h1lt : 1 < 3 ^ (e + 2) := by
      calc 1 < 3 ^ 1 := by norm_num
        _ ≤ 3 ^ (e + 2) := Nat.pow_le_pow_right (by omega) (by omega)
    have hmod0 : (3 ^ (e + 1) * c * q) % 3 ^ (e + 2) = 0 := by
      have : (1 + 3 ^ (e + 1) * c * q) % 3 ^ (e + 2) = 1 % 3 ^ (e + 2) := by
        rw [hd, Nat.mod_eq_of_lt h1lt]
      have hdvd_sub := (Nat.modEq_iff_dvd' (by omega : 1 ≤ 1 + 3 ^ (e + 1) * c * q)).mp this.symm
      have hsimp : 1 + 3 ^ (e + 1) * c * q - 1 = 3 ^ (e + 1) * c * q := by omega
      rw [hsimp] at hdvd_sub
      exact Nat.mod_eq_zero_of_dvd hdvd_sub
    have hdvd_cq : 3 ^ (e + 2) ∣ 3 ^ (e + 1) * (c * q) := by
      rw [← mul_assoc]
      exact Nat.dvd_of_mod_eq_zero hmod0
    have h3_dvd : 3 ∣ c * q := by
      rw [pow_succ] at hdvd_cq
      exact (Nat.mul_dvd_mul_iff_left (Nat.pow_pos (by omega : 0 < 3))).mp hdvd_cq
    have h3_q : 3 ∣ q := (Nat.prime_three.dvd_mul.mp h3_dvd).resolve_left hc
    obtain ⟨r, rfl⟩ := h3_q
    refine ⟨r, ?_⟩
    rw [show e + 2 - 1 = e + 1 by omega, hq, pow_succ]
    ring

/-- `2` generates the units of `ZMod (3^e)`: every residue prime to `3` is `-(inv2)^b`. -/
theorem exists_even_steps_three_pow (e : ℕ) (y : ZMod (3 ^ e))
    (hy : 1 ≤ e → ¬ (3 ∣ y.val)) :
    ∃ b : ℕ, applyModWord (3 ^ e) (List.replicate b false) (-1 : ZMod (3 ^ e)) = y := by
  by_cases he : e = 0
  · subst he
    refine ⟨0, ?_⟩
    have : Subsingleton (ZMod (3 ^ 0)) := by simpa using (inferInstance : Subsingleton (ZMod 1))
    exact Subsingleton.elim _ _
  have he1 : 1 ≤ e := by omega
  have h3e_pos : 0 < 3 ^ e := Nat.pow_pos (by omega)
  have : NeZero (3 ^ e) := ⟨h3e_pos.ne'⟩
  -- Step 1: `2^(2 * 3^(e-1)) = 1` in `ZMod (3^e)`.
  obtain ⟨c, _, hlift⟩ := four_pow_three_pow e he1
  have h2order : (2 : ZMod (3 ^ e)) ^ (2 * 3 ^ (e - 1)) = 1 := by
    have h4 : (2 : ℕ) ^ (2 * 3 ^ (e - 1)) = 4 ^ (3 ^ (e - 1)) := by
      rw [pow_mul]; norm_num
    have hcast : ((2 ^ (2 * 3 ^ (e - 1)) : ℕ) : ZMod (3 ^ e)) =
        ((1 + 3 ^ e * c : ℕ) : ZMod (3 ^ e)) := by rw [h4, hlift]
    have h3e : ((3 ^ e : ℕ) : ZMod (3 ^ e)) = 0 := ZMod.natCast_self (3 ^ e)
    rw [Nat.cast_pow, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one, Nat.cast_mul, h3e,
      zero_mul, add_zero] at hcast
    exact hcast
  -- Step 2: Cardinality of `{z : ZMod (3^e) // ¬ (3 ∣ z.val)}` equals `2 * 3^(e-1)`.
  let U := {z : ZMod (3 ^ e) // ¬ (3 ∣ z.val)}
  have hcardU : Fintype.card U = 2 * 3 ^ (e - 1) := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ.filter (fun z : ZMod (3 ^ e) => ¬ (3 ∣ z.val))).card +
        (Finset.univ.filter (fun z : ZMod (3 ^ e) => 3 ∣ z.val)).card = 3 ^ e := by
      have := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (ZMod (3 ^ e)))) (p := fun z => 3 ∣ z.val)
      rw [Finset.card_univ, ZMod.card] at this
      omega
    have hdiv3 : (Finset.univ.filter (fun z : ZMod (3 ^ e) => 3 ∣ z.val)).card = 3 ^ (e - 1) := by
      have hbij : (Finset.univ.filter (fun z : ZMod (3 ^ e) => 3 ∣ z.val)).card =
          (Finset.range (3 ^ (e - 1))).card := by
        apply Finset.card_bij (fun z _ => z.val / 3)
        · intro z hz
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
          simp only [Finset.mem_range]
          have hlt := z.val_lt
          have h3pow : 3 ^ e = 3 * 3 ^ (e - 1) := by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
          omega
        · intro z₁ hz₁ z₂ hz₂ heq
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
          have h1 : 3 * (z₁.val / 3) = z₁.val := Nat.mul_div_cancel' hz₁
          have h2 : 3 * (z₂.val / 3) = z₂.val := Nat.mul_div_cancel' hz₂
          exact (ZMod.val_injective (3 ^ e)) (by omega)
        · intro k hk
          simp only [Finset.mem_range] at hk
          have h3pow : 3 ^ e = 3 * 3 ^ (e - 1) := by
            conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
          refine ⟨((3 * k : ℕ) : ZMod (3 ^ e)), ?_, ?_⟩
          · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            exact dvd_mul_right 3 k
          · rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
            omega
      rw [hbij, Finset.card_range]
    have h3pow : 3 ^ e = 3 * 3 ^ (e - 1) := by
      conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ']
    omega
  -- Step 3: `k ↦ 2^k` is injective from `Fin (2 * 3^(e-1))` into `U`, hence surjective.
  have h2ndvd : ∀ k : ℕ, ¬ (3 ∣ ((2 : ZMod (3 ^ e)) ^ k).val) := by
    intro k hdvd
    have hval : ((2 : ZMod (3 ^ e)) ^ k).val = 2 ^ k % 3 ^ e := by
      have : ((2 : ZMod (3 ^ e)) ^ k) = ((2 ^ k : ℕ) : ZMod (3 ^ e)) := by push_cast; rfl
      rw [this, ZMod.val_natCast]
    rw [hval] at hdvd
    have h3_dvd_3e : 3 ∣ 3 ^ e := dvd_pow_self 3 he
    have h3_dvd_2k : 3 ∣ 2 ^ k := (Nat.dvd_mod_iff h3_dvd_3e).mp hdvd
    have hcop : Nat.Coprime 3 (2 ^ k) :=
      (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_right k
    have : 3 ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using h3_dvd_2k)
    omega
  let φ : Fin (2 * 3 ^ (e - 1)) → U := fun k => ⟨(2 : ZMod (3 ^ e)) ^ k.val, h2ndvd k.val⟩
  have hφ_inj : Function.Injective φ := by
    intro i j hij
    have heq : (2 : ZMod (3 ^ e)) ^ i.val = (2 : ZMod (3 ^ e)) ^ j.val :=
      congrArg Subtype.val hij
    by_contra hne
    wlog hlt : i.val < j.val generalizing i j
    · have hgt : j.val < i.val := by
        have : i.val ≠ j.val := fun h => hne (Fin.ext h)
        omega
      exact this hij.symm heq.symm (Ne.symm hne) hgt
    have hd_pos : 0 < j.val - i.val := by omega
    have hd_lt : j.val - i.val < 2 * 3 ^ (e - 1) := by have := j.isLt; omega
    have hpow1 : (2 : ZMod (3 ^ e)) ^ (j.val - i.val) = 1 := by
      have hmul : (inv2Mod (3 ^ e)) ^ i.val * (2 : ZMod (3 ^ e)) ^ j.val =
          (inv2Mod (3 ^ e)) ^ i.val * (2 : ZMod (3 ^ e)) ^ i.val := by rw [heq]
      rw [show j.val = i.val + (j.val - i.val) by omega, pow_add, ← mul_assoc, ← mul_pow,
        inv2Mod_mul_two (pow_three_odd e), one_pow, one_mul] at hmul
      exact hmul
    have hmod1 : 2 ^ (j.val - i.val) % 3 ^ e = 1 := by
      have h1 : (((2 ^ (j.val - i.val) : ℕ) : ZMod (3 ^ e))).val = (1 : ZMod (3 ^ e)).val := by
        have : ((2 ^ (j.val - i.val) : ℕ) : ZMod (3 ^ e)) = 1 := by simpa using hpow1
        rw [this]
      have h1val : (1 : ZMod (3 ^ e)).val = 1 := by
        rw [← Nat.cast_one, ZMod.val_natCast, Nat.mod_eq_of_lt (by
          calc 1 < 3 ^ 1 := by norm_num
            _ ≤ 3 ^ e := Nat.pow_le_pow_right (by omega) he1)]
      rw [ZMod.val_natCast, h1val] at h1
      exact h1
    have hdvd := order_two_mod_three_pow e he1 (j.val - i.val) hmod1
    have hle := Nat.le_of_dvd hd_pos hdvd
    omega
  have hφ_surj : Function.Surjective φ :=
    (Fintype.bijective_iff_injective_and_card φ).mpr
      ⟨hφ_inj, by rw [Fintype.card_fin, hcardU]⟩ |>.2
  -- Step 4: `-y` is in `U`, so `-y = 2^k` for some `k < 2 * 3^(e-1)`.
  have hnegy : ¬ (3 ∣ (-y).val) := by
    intro hdvd
    have hy0 : y.val ≠ 0 := by intro h0; exact hy he1 (by rw [h0]; exact dvd_zero 3)
    have hy_ne : y ≠ 0 := fun h => hy0 (by rw [h, ZMod.val_zero])
    have hneg_val : (-y).val = 3 ^ e - y.val := by
      rw [ZMod.neg_val, ite_eq_right hy_ne]
    rw [hneg_val] at hdvd
    have h3_dvd_3e : 3 ∣ 3 ^ e := dvd_pow_self 3 he
    have hy_le : y.val ≤ 3 ^ e := y.val_lt.le
    have : 3 ∣ y.val := by
      have : y.val = 3 ^ e - (3 ^ e - y.val) := by omega
      rw [this]
      exact Nat.dvd_sub h3_dvd_3e hdvd
    exact hy he1 this
  obtain ⟨k, hk⟩ := hφ_surj ⟨-y, hnegy⟩
  have hk_eq : (2 : ZMod (3 ^ e)) ^ k.val = -y := congrArg Subtype.val hk
  let b : ℕ := 2 * 3 ^ (e - 1) - k.val
  refine ⟨b, ?_⟩
  rw [applyModWord_replicate]
  have hf0_iter : ∀ (n : ℕ) (z : ZMod (3 ^ e)),
      (modStep (3 ^ e) false)^[n] z = (inv2Mod (3 ^ e)) ^ n * z := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih =>
      intro z
      rw [Function.iterate_succ_apply', ih]
      simp only [modStep, Bool.false_eq_true, ↓reduceIte]
      ring
  rw [hf0_iter]
  have hinv_b : (inv2Mod (3 ^ e)) ^ b = (2 : ZMod (3 ^ e)) ^ k.val := by
    calc (inv2Mod (3 ^ e)) ^ b
        = (inv2Mod (3 ^ e)) ^ b * (2 : ZMod (3 ^ e)) ^ (2 * 3 ^ (e - 1)) := by
            rw [h2order, mul_one]
      _ = (inv2Mod (3 ^ e)) ^ b * ((2 : ZMod (3 ^ e)) ^ b * (2 : ZMod (3 ^ e)) ^ k.val) := by
            rw [← pow_add, show b + k.val = 2 * 3 ^ (e - 1) by have := k.isLt; omega]
      _ = (inv2Mod (3 ^ e) * 2) ^ b * (2 : ZMod (3 ^ e)) ^ k.val := by rw [mul_pow]; ring
      _ = (2 : ZMod (3 ^ e)) ^ k.val := by
            rw [inv2Mod_mul_two (pow_three_odd e), one_pow, one_mul]
  rw [hinv_b, hk_eq]
  ring

theorem zmod_eq_of_castHom_coprime {a b : ℕ} (hcop : Nat.Coprime a b) {x y : ZMod (a * b)}
    (ha : ZMod.castHom (dvd_mul_right a b) (ZMod a) x = ZMod.castHom (dvd_mul_right a b) (ZMod a) y)
    (hb : ZMod.castHom (dvd_mul_left b a) (ZMod b) x = ZMod.castHom (dvd_mul_left b a) (ZMod b) y) :
    x = y := by
  have hsub_a : ZMod.castHom (dvd_mul_right a b) (ZMod a) (x - y) = 0 := by
    rw [map_sub, ha, sub_self]
  have hsub_b : ZMod.castHom (dvd_mul_left b a) (ZMod b) (x - y) = 0 := by
    rw [map_sub, hb, sub_self]
  suffices h0 : x - y = 0 from sub_eq_zero.mp h0
  by_cases hab : a * b = 0
  · rcases mul_eq_zero.mp hab with rfl | rfl
    · have : b = 1 := by simpa using hcop
      subst this; exact sub_eq_zero.mpr (by simpa using ha)
    · have : a = 1 := by simpa using hcop
      subst this; exact sub_eq_zero.mpr (by simpa using hb)
  have : NeZero (a * b) := ⟨hab⟩
  have hda : a ∣ (x - y).val := by
    have : (((x - y).val : ℕ) : ZMod a) = 0 := by
      have h1 := hsub_a
      rw [← ZMod.natCast_zmod_val (x - y)] at h1
      simpa using h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  have hdb : b ∣ (x - y).val := by
    have : (((x - y).val : ℕ) : ZMod b) = 0 := by
      have h1 := hsub_b
      rw [← ZMod.natCast_zmod_val (x - y)] at h1
      simpa using h1
    exact (ZMod.natCast_eq_zero_iff _ _).mp this
  have hdab : a * b ∣ (x - y).val := hcop.mul_dvd_of_dvd_of_dvd hda hdb
  have hlt : (x - y).val < a * b := (x - y).val_lt
  have hval0 : (x - y).val = 0 := Nat.eq_zero_of_dvd_of_lt hdab hlt
  exact (ZMod.val_injective (a * b)) (by simp [hval0])

/-- **Reaching the Class (§2)**: For any odd positive `M` and `r₀ : ℤ` with `3 ∤ r₀`,
there is a common length `L₀ ≥ 1` such that every residue `x : ZMod M` can reach
`(r₀ : ZMod M)` in `L₀` formal steps. -/
theorem reach_class_common_len {M : ℕ} (hM_pos : 0 < M) (hM_odd : M % 2 = 1)
    (r₀ : ℤ) (hr₀ : ¬ ((3 : ℤ) ∣ r₀)) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ x : ZMod M,
      ∃ w : List Bool, w.length = L₀ ∧ applyModWord M w x = (r₀ : ZMod M) := by
  obtain ⟨e, M', hM_eq, hM'2, hM'3⟩ := factor_three_part M hM_pos hM_odd
  subst hM_eq
  have hd3 : 3 ^ e ∣ 3 ^ e * M' := dvd_mul_right _ _
  have hdM' : M' ∣ 3 ^ e * M' := dvd_mul_left _ _
  have hcop : Nat.Coprime (3 ^ e) M' :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).pow_left e
  let π₃ : ZMod (3 ^ e * M') →+* ZMod (3 ^ e) := ZMod.castHom hd3 (ZMod (3 ^ e))
  let π' : ZMod (3 ^ e * M') →+* ZMod M' := ZMod.castHom hdM' (ZMod M')
  -- Step 1: On `ZMod (3^e)`, find `b` such that `e` odd steps then `b` even steps hit `π₃ r₀`.
  have hr₀_3 : 1 ≤ e → ¬ (3 ∣ (π₃ (r₀ : ZMod (3 ^ e * M'))).val) := by
    intro he1 hdvd
    have hπ : π₃ (r₀ : ZMod (3 ^ e * M')) = (r₀ : ZMod (3 ^ e)) := by simp [π₃]
    rw [hπ] at hdvd
    have : NeZero (3 ^ e) := ⟨(Nat.pow_pos (by omega : 0 < 3)).ne'⟩
    have hmod : (((r₀ : ZMod (3 ^ e)).val : ℕ) : ZMod (3 ^ e)) = (r₀ : ZMod (3 ^ e)) :=
      ZMod.natCast_zmod_val _
    have hsub : (((((r₀ : ZMod (3 ^ e)).val : ℤ) - r₀) : ℤ) : ZMod (3 ^ e)) = 0 := by
      rw [Int.cast_sub, Int.cast_natCast, hmod, sub_self]
    have hdvd3e : ((3 ^ e : ℕ) : ℤ) ∣ ((r₀ : ZMod (3 ^ e)).val : ℤ) - r₀ :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hsub
    have h3_dvd_3e : (3 : ℤ) ∣ ((3 ^ e : ℕ) : ℤ) := by
      exact_mod_cast dvd_pow_self 3 (by omega : e ≠ 0)
    have h3_diff : (3 : ℤ) ∣ ((r₀ : ZMod (3 ^ e)).val : ℤ) - r₀ := dvd_trans h3_dvd_3e hdvd3e
    have h3_val : (3 : ℤ) ∣ ((r₀ : ZMod (3 ^ e)).val : ℤ) := by exact_mod_cast hdvd
    have : (3 : ℤ) ∣ r₀ := by
      have : r₀ = ((r₀ : ZMod (3 ^ e)).val : ℤ) - (((r₀ : ZMod (3 ^ e)).val : ℤ) - r₀) := by ring
      rw [this]; exact dvd_sub h3_val h3_diff
    exact hr₀ this
  obtain ⟨b, hb⟩ := exists_even_steps_three_pow e (π₃ (r₀ : ZMod (3 ^ e * M'))) hr₀_3
  let w_tail : List Bool := List.replicate e true ++ List.replicate b false
  have hw_tail_3 : ∀ z : ZMod (3 ^ e),
      applyModWord (3 ^ e) w_tail z = π₃ (r₀ : ZMod (3 ^ e * M')) := by
    intro z
    rw [applyModWord_append, modStep_true_iter_pow_three, hb]
  -- Step 2: On `ZMod M'`, `applyModWord M' w_tail` is bijective, so there is `y_pre` hitting `π' r₀`.
  have hM'_pos : 0 < M' := by omega
  have : NeZero M' := ⟨hM'_pos.ne'⟩
  have hstep_bij : ∀ bit : Bool, Function.Bijective (modStep M' bit) := by
    intro bit
    rw [Finite.injective_iff_bijective.symm]
    intro x₁ x₂ hx
    cases bit
    · simp only [modStep, Bool.false_eq_true, ↓reduceIte] at hx
      have hmul := congrArg (fun t => (2 : ZMod M') * t) hx
      simpa only [← mul_assoc, two_mul_inv2Mod hM'2, one_mul] using hmul
    · simp only [modStep, ↓reduceIte] at hx
      have hmul := congrArg (fun t => (2 : ZMod M') * t) hx
      simp only [← mul_assoc, two_mul_inv2Mod hM'2, one_mul] at hmul
      have h3eq : (3 : ZMod M') * x₁ = 3 * x₂ := add_right_cancel hmul
      have hcop3 : Nat.Coprime 3 M' := Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
      have hbez : (3 : ℤ) * Nat.gcdA 3 M' + (M' : ℤ) * Nat.gcdB 3 M' = 1 := by
        have := Nat.gcd_eq_gcd_ab 3 M'; rw [hcop3.gcd_eq_one] at this; omega
      have hinv3 : ((Nat.gcdA 3 M' : ℤ) : ZMod M') * 3 = 1 := by
        have hc : (((3 : ℤ) * Nat.gcdA 3 M' + (M' : ℤ) * Nat.gcdB 3 M' : ℤ) : ZMod M') = 1 :=
          (congrArg Int.cast hbez).trans Int.cast_one
        push_cast at hc
        simp only [ZMod.natCast_self, zero_mul, add_zero] at hc
        rwa [mul_comm] at hc
      have hmul3 := congrArg (fun t => ((Nat.gcdA 3 M' : ℤ) : ZMod M') * t) h3eq
      simpa only [← mul_assoc, hinv3, one_mul] using hmul3
  have hword_bij : ∀ w : List Bool, Function.Bijective (applyModWord M' w) := by
    intro w
    induction w with
    | nil => exact Function.bijective_id
    | cons bit bs ih =>
      change Function.Bijective (applyModWord M' bs ∘ modStep M' bit)
      exact ih.comp (hstep_bij bit)
  obtain ⟨y_pre, hy_pre⟩ := (hword_bij w_tail).2 (π' (r₀ : ZMod (3 ^ e * M')))
  -- Step 3: On `ZMod M'`, pick a word from `-1` to `y_pre` and from each `z` to `-1`.
  obtain ⟨w_mid, hw_mid⟩ := coprime_six_transitive hM'2 hM'3 (-1) y_pre
  have hto_neg1 : ∀ z : ZMod M', ∃ w : List Bool, applyModWord M' w z = -1 :=
    fun z => coprime_six_transitive hM'2 hM'3 z (-1)
  choose w_to hw_to using hto_neg1
  let L_pre : ℕ := (Finset.univ : Finset (ZMod M')).sup (fun z => (w_to z).length)
  let L₀ : ℕ := (L_pre + 1) + w_mid.length + w_tail.length
  refine ⟨L₀, by omega, fun x => ?_⟩
  let z := π' x
  have hlen_le : (w_to z).length ≤ L_pre := Finset.le_sup (f := fun t => (w_to t).length) (Finset.mem_univ z)
  let w_pad : List Bool := List.replicate (L_pre + 1 - (w_to z).length) true
  let w : List Bool := w_to z ++ w_pad ++ w_mid ++ w_tail
  refine ⟨w, ?_, ?_⟩
  · simp only [w, w_pad, List.length_append, List.length_replicate, L₀]
    omega
  · apply zmod_eq_of_castHom_coprime hcop
    · change π₃ (applyModWord (3 ^ e * M') w x) = π₃ (r₀ : ZMod (3 ^ e * M'))
      rw [castHom_applyModWord hd3 hM_odd]
      simp only [w, applyModWord_append]
      exact hw_tail_3 _
    · change π' (applyModWord (3 ^ e * M') w x) = π' (r₀ : ZMod (3 ^ e * M'))
      rw [castHom_applyModWord hdM' hM_odd]
      simp only [w, w_pad, applyModWord_append]
      change applyModWord M' w_tail
        (applyModWord M' w_mid
          (applyModWord M' (List.replicate (L_pre + 1 - (w_to z).length) true)
            (applyModWord M' (w_to z) z))) = π' (r₀ : ZMod (3 ^ e * M'))
      rw [hw_to z, modStep_true_iter_neg_one hM'2, hw_mid, hy_pre]

end CollatzConjecture.AffineCriterion
