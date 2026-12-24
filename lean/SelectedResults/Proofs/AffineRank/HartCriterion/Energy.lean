import Mathlib.Analysis.Real.Sqrt
import SelectedResults.Proofs.AffineRank.HartCriterion.Base

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionEnergy`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

theorem gapPrefix_ge {n : ℕ} (w : Fin n → ℕ) {i : ℕ} (hi : n ≤ i) :
    gapPrefix w i = gapSum w := by
  unfold gapPrefix gapSum
  congr 1
  ext h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
  exact lt_of_lt_of_le h.isLt hi

theorem gapPrefix_self {n : ℕ} (w : Fin n → ℕ) : gapPrefix w n = gapSum w :=
  gapPrefix_ge w le_rfl

theorem gapPrefix_le_gapSum {n : ℕ} (w : Fin n → ℕ) (i : ℕ) :
    gapPrefix w i ≤ gapSum w := by
  unfold gapPrefix gapSum
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem gapPrefix_succ {n : ℕ} (w : Fin n → ℕ) (i : Fin n) :
    gapPrefix w (i.val + 1) = gapPrefix w i.val + w i := by
  unfold gapPrefix
  have hdisj :
      Disjoint ((Finset.univ : Finset (Fin n)).filter (fun h => h.val < i.val)) {i} := by
    rw [Finset.disjoint_singleton_right]
    simp
  have hunion :
      (Finset.univ : Finset (Fin n)).filter (fun h => h.val < i.val + 1) =
        (Finset.univ : Finset (Fin n)).filter (fun h => h.val < i.val) ∪ {i} := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    constructor
    · intro hlt
      by_cases heq : h.val = i.val
      · right; exact Fin.ext heq
      · left; omega
    · rintro (hlt | rfl) <;> omega
  rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton]

theorem gapSum_succ {k : ℕ} (w : Fin (k + 1) → ℕ) :
    gapSum w = gapSum (Fin.init w) + w (Fin.last k) := by
  unfold gapSum
  rw [Fin.sum_univ_castSucc]
  rfl

theorem gapPrefix_succ_init {k : ℕ} (w : Fin (k + 1) → ℕ) {i : ℕ} (hi : i ≤ k) :
    gapPrefix w i = gapPrefix (Fin.init w) i := by
  unfold gapPrefix
  refine Finset.sum_bij (fun (h : Fin (k + 1)) hh =>
      (⟨h.val, lt_of_lt_of_le (Finset.mem_filter.mp hh).2 hi⟩ : Fin k)) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    exact hh
  · intro h₁ _ h₂ _ heq
    exact Fin.ext (Fin.mk.inj heq)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    exact ⟨j.castSucc, by simp [hj], rfl⟩
  · intro h _
    rfl

theorem wordNum_one (w : Fin 1 → ℕ) : wordNum w = 1 := by
  unfold wordNum
  rw [Fin.sum_univ_one]
  have h1 : gapPrefix w 1 = gapSum w := gapPrefix_self w
  simp [h1]

theorem wordNum_succ {k : ℕ} (w : Fin (k + 1) → ℕ) :
    wordNum w = 2 ^ w (Fin.last k) * wordNum (Fin.init w) + 3 ^ k := by
  unfold wordNum
  rw [Fin.sum_univ_castSucc]
  have hlast : gapPrefix w (k + 1) = gapSum w := gapPrefix_self w
  rw [Fin.val_last, hlast, Nat.sub_self, pow_zero, mul_one]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hpref : gapPrefix w (i.val + 1) = gapPrefix (Fin.init w) (i.val + 1) :=
    gapPrefix_succ_init w (by omega)
  have hle : gapPrefix (Fin.init w) (i.val + 1) ≤ gapSum (Fin.init w) :=
    gapPrefix_le_gapSum (Fin.init w) (i.val + 1)
  rw [Fin.val_castSucc, hpref, gapSum_succ w]
  have hsub : gapSum (Fin.init w) + w (Fin.last k) - gapPrefix (Fin.init w) (i.val + 1) =
      (gapSum (Fin.init w) - gapPrefix (Fin.init w) (i.val + 1)) + w (Fin.last k) := by
    omega
  rw [hsub, pow_add]
  ring

theorem three_pow_odd (u : ℕ) : 3 ^ u % 2 = 1 := by
  induction u with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ, Nat.mul_mod, ih]

theorem wordNum_odd {n : ℕ} (hn : 1 ≤ n) (w : Fin n → ℕ) (hpos : ∀ i, 1 ≤ w i) :
    wordNum w % 2 = 1 := by
  cases n with
  | zero => omega
  | succ k =>
    cases k with
    | zero => rw [wordNum_one]
    | succ m =>
      rw [wordNum_succ]
      have hlast : 1 ≤ w (Fin.last (m + 1)) := hpos (Fin.last (m + 1))
      have heven : 2 ∣ 2 ^ w (Fin.last (m + 1)) := dvd_pow_self 2 (by omega)
      obtain ⟨t, ht⟩ := heven
      rw [ht, mul_assoc, Nat.add_mod, Nat.mul_mod_right, zero_add, Nat.mod_mod,
        three_pow_odd (m + 1)]

private theorem pow_two_mul_odd_inj {a b u v : ℕ}
    (hu : u % 2 = 1) (hv : v % 2 = 1) (heq : 2 ^ a * u = 2 ^ b * v) :
    a = b ∧ u = v := by
  have hle : ∀ {x y p q : ℕ}, p % 2 = 1 → q % 2 = 1 → x ≤ y →
      2 ^ x * p = 2 ^ y * q → x = y ∧ p = q := by
    intro x y p q hp hq hxy h
    have hpow : 2 ^ y = 2 ^ x * 2 ^ (y - x) := by
      rw [← pow_add, Nat.add_sub_cancel' hxy]
    rw [hpow, mul_assoc] at h
    have hpq : p = 2 ^ (y - x) * q := Nat.eq_of_mul_eq_mul_left (by positivity) h
    by_cases hdiff : y - x = 0
    · have hxy' : x = y := by omega
      rw [hdiff, pow_zero, one_mul] at hpq
      exact ⟨hxy', hpq⟩
    · have hdvd : 2 ∣ 2 ^ (y - x) := dvd_pow_self 2 hdiff
      obtain ⟨t, ht⟩ := hdvd
      rw [ht, mul_assoc] at hpq
      have hmod0 : p % 2 = 0 := by rw [hpq, Nat.mul_mod_right]
      omega
  rcases le_total a b with hab | hba
  · exact hle hu hv hab heq
  · obtain ⟨h1, h2⟩ := hle hv hu hba heq.symm
    exact ⟨h1.symm, h2.symm⟩

/-- Numerator decoding injectivity: on positive gap words of fixed length `n` and fixed sum,
`wordNum` uniquely determines the word. -/
theorem wordNum_pos_inj {n : ℕ} {w₁ w₂ : Fin n → ℕ}
    (h1 : ∀ i, 1 ≤ w₁ i) (h2 : ∀ i, 1 ≤ w₂ i)
    (hsum : gapSum w₁ = gapSum w₂) (hnum : wordNum w₁ = wordNum w₂) :
    w₁ = w₂ := by
  induction n with
  | zero =>
    funext i
    exact Fin.elim0 i
  | succ k ih =>
    cases k with
    | zero =>
      funext i
      fin_cases i
      simpa [gapSum] using hsum
    | succ m =>
      rw [wordNum_succ w₁, wordNum_succ w₂] at hnum
      have hmul :
          2 ^ w₁ (Fin.last (m + 1)) * wordNum (Fin.init w₁) =
            2 ^ w₂ (Fin.last (m + 1)) * wordNum (Fin.init w₂) :=
        Nat.add_right_cancel hnum
      have hodd1 : wordNum (Fin.init w₁) % 2 = 1 :=
        wordNum_odd (by omega) (Fin.init w₁) (fun j => h1 j.castSucc)
      have hodd2 : wordNum (Fin.init w₂) % 2 = 1 :=
        wordNum_odd (by omega) (Fin.init w₂) (fun j => h2 j.castSucc)
      obtain ⟨hlast, hinitNum⟩ := pow_two_mul_odd_inj hodd1 hodd2 hmul
      have hinitSum : gapSum (Fin.init w₁) = gapSum (Fin.init w₂) := by
        rw [gapSum_succ w₁, gapSum_succ w₂, hlast] at hsum
        exact Nat.add_right_cancel hsum
      have hinit : Fin.init w₁ = Fin.init w₂ :=
        ih (fun j => h1 j.castSucc) (fun j => h2 j.castSucc) hinitSum hinitNum
      funext i
      refine Fin.lastCases hlast (fun j => ?_) i
      exact congrFun hinit j

/-- Explicit modular inverse of `2` in `ZMod M` when `M` is odd. -/
def twoInvMod (M : ℕ) : ZMod M :=
  (((M + 1) / 2 : ℕ) : ZMod M)

theorem two_mul_twoInvMod {M : ℕ} (hM : M % 2 = 1) :
    (2 : ZMod M) * twoInvMod M = 1 := by
  unfold twoInvMod
  have h2 : 2 * ((M + 1) / 2) = M + 1 := by omega
  calc (2 : ZMod M) * (((M + 1) / 2 : ℕ) : ZMod M)
      = ((2 * ((M + 1) / 2) : ℕ) : ZMod M) := by push_cast; rfl
    _ = ((M + 1 : ℕ) : ZMod M) := by rw [h2]
    _ = (M : ZMod M) + 1 := by push_cast; rfl
    _ = 1 := by simp

theorem twoInvMod_mul_two {M : ℕ} (hM : M % 2 = 1) :
    twoInvMod M * (2 : ZMod M) = 1 := by
  rw [mul_comm]
  exact two_mul_twoInvMod hM

theorem two_pow_mul_twoInvMod_pow {M : ℕ} (hM : M % 2 = 1) (k : ℕ) :
    (2 : ZMod M) ^ k * (twoInvMod M) ^ k = 1 := by
  rw [← mul_pow, two_mul_twoInvMod hM, one_pow]

theorem twoInvMod_pow_mul_two_pow {M : ℕ} (hM : M % 2 = 1) (k : ℕ) :
    (twoInvMod M) ^ k * (2 : ZMod M) ^ k = 1 := by
  rw [mul_comm]
  exact two_pow_mul_twoInvMod_pow hM k

theorem isUnit_twoInvMod {M : ℕ} (hM : M % 2 = 1) : IsUnit (twoInvMod M) :=
  isUnit_iff_exists_inv.mpr ⟨(2 : ZMod M), twoInvMod_mul_two hM⟩

theorem zmod_castHom_twoInvMod {M₁ M₂ : ℕ} (hdvd : M₁ ∣ M₂) (hM₂ : M₂ % 2 = 1) :
    ZMod.castHom hdvd (ZMod M₁) (twoInvMod M₂) = twoInvMod M₁ := by
  have hM₁ : M₁ % 2 = 1 := by
    obtain ⟨c, rfl⟩ := hdvd
    by_contra h
    have h0 : M₁ % 2 = 0 := by omega
    have : (M₁ * c) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
    omega
  calc ZMod.castHom hdvd (ZMod M₁) (twoInvMod M₂)
      = ZMod.castHom hdvd (ZMod M₁) (twoInvMod M₂) * ((2 : ZMod M₁) * twoInvMod M₁) := by
          rw [two_mul_twoInvMod hM₁, mul_one]
    _ = (ZMod.castHom hdvd (ZMod M₁) (twoInvMod M₂) * ZMod.castHom hdvd (ZMod M₁) (2 : ZMod M₂)) *
          twoInvMod M₁ := by
          rw [map_ofNat, mul_assoc]
    _ = ZMod.castHom hdvd (ZMod M₁) (twoInvMod M₂ * (2 : ZMod M₂)) * twoInvMod M₁ := by
          rw [← map_mul]
    _ = twoInvMod M₁ := by
          rw [twoInvMod_mul_two hM₂, map_one, one_mul]

/-- The residue `B_w mod M = N(w) * 2^{-S_n(w)} ∈ ZMod M` for odd `M`. -/
def wordBMod (M : ℕ) {n : ℕ} (w : Fin n → ℕ) : ZMod M :=
  (wordNum w : ZMod M) * (twoInvMod M) ^ (gapSum w)

theorem wordBMod_mul_two_pow {M : ℕ} (hM : M % 2 = 1) {n : ℕ} (w : Fin n → ℕ) :
    wordBMod M w * (2 : ZMod M) ^ (gapSum w) = (wordNum w : ZMod M) := by
  unfold wordBMod
  rw [mul_assoc, twoInvMod_pow_mul_two_pow hM, mul_one]

theorem wordBMod_eq_sum {M : ℕ} (hM : M % 2 = 1) {n : ℕ} (w : Fin n → ℕ) :
    wordBMod M w =
      ∑ i : Fin n, (3 : ZMod M) ^ i.val * (twoInvMod M) ^ (gapPrefix w (i.val + 1)) := by
  unfold wordBMod wordNum
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  have hle : gapPrefix w (i.val + 1) ≤ gapSum w := gapPrefix_le_gapSum w (i.val + 1)
  have hpow : (twoInvMod M) ^ gapSum w =
      (twoInvMod M) ^ (gapSum w - gapPrefix w (i.val + 1)) *
        (twoInvMod M) ^ gapPrefix w (i.val + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  calc (3 : ZMod M) ^ i.val * (2 : ZMod M) ^ (gapSum w - gapPrefix w (i.val + 1)) *
        ((twoInvMod M) ^ (gapSum w - gapPrefix w (i.val + 1)) *
          (twoInvMod M) ^ gapPrefix w (i.val + 1))
      = (3 : ZMod M) ^ i.val *
          ((2 : ZMod M) ^ (gapSum w - gapPrefix w (i.val + 1)) *
            (twoInvMod M) ^ (gapSum w - gapPrefix w (i.val + 1))) *
          (twoInvMod M) ^ gapPrefix w (i.val + 1) := by ring
    _ = (3 : ZMod M) ^ i.val * (twoInvMod M) ^ gapPrefix w (i.val + 1) := by
          rw [two_pow_mul_twoInvMod_pow hM, mul_one]

theorem wordBMod_castHom {M₁ M₂ : ℕ} (hdvd : M₁ ∣ M₂) (hM₂ : M₂ % 2 = 1)
    {n : ℕ} (w : Fin n → ℕ) :
    ZMod.castHom hdvd (ZMod M₁) (wordBMod M₂ w) = wordBMod M₁ w := by
  unfold wordBMod
  rw [map_mul, map_natCast, map_pow, zmod_castHom_twoInvMod hdvd hM₂]

/-- Real value `B_w = N(w) / 2^{S_n(w)}`. -/
noncomputable def wordBReal {n : ℕ} (w : Fin n → ℕ) : ℝ :=
  (wordNum w : ℝ) / ((2 : ℝ) ^ (gapSum w))

theorem wordBReal_eq_sum {n : ℕ} (w : Fin n → ℕ) :
    wordBReal w =
      ∑ i : Fin n, (3 : ℝ) ^ i.val / (2 : ℝ) ^ (gapPrefix w (i.val + 1)) := by
  unfold wordBReal wordNum
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hle : gapPrefix w (i.val + 1) ≤ gapSum w := gapPrefix_le_gapSum w (i.val + 1)
  have hpow : (2 : ℝ) ^ gapSum w =
      (2 : ℝ) ^ (gapSum w - gapPrefix w (i.val + 1)) * (2 : ℝ) ^ gapPrefix w (i.val + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hle]
  rw [hpow]
  have h2ne : (2 : ℝ) ^ (gapSum w - gapPrefix w (i.val + 1)) ≠ 0 := by positivity
  field_simp [h2ne]

/-- Interpret a capped letter `x : Fin G` as a positive gap `g = x.val + 1 ∈ {1, ..., G}`. -/
def toWord {G l : ℕ} (w : Fin l → Fin G) : Fin l → ℕ :=
  fun i => (w i).val + 1

theorem toWord_pos {G l : ℕ} (w : Fin l → Fin G) (i : Fin l) : 1 ≤ toWord w i := by
  unfold toWord; omega

theorem toWord_inj {G l : ℕ} {w₁ w₂ : Fin l → Fin G} (h : toWord w₁ = toWord w₂) : w₁ = w₂ := by
  funext i
  have hi := congrFun h i
  unfold toWord at hi
  exact Fin.ext (by omega)

theorem gapSum_toWord_le {G l : ℕ} (w : Fin l → Fin G) :
    gapSum (toWord w) ≤ l * G := by
  unfold gapSum toWord
  calc ∑ i : Fin l, ((w i).val + 1)
      ≤ ∑ _i : Fin l, G := Finset.sum_le_sum (fun i _ => (w i).isLt)
    _ = l * G := by simp

/-- Probability mass of a single capped gap `x : Fin G` (`2^{-(x+1)}` for `x+1 < G`,
and tail mass `2^{-(G-1)}` on the last value `x+1 = G`). -/
noncomputable def capProb (G : ℕ) (x : Fin G) : ℝ :=
  if x.val + 1 < G then ((2 : ℝ)⁻¹) ^ (x.val + 1) else ((2 : ℝ)⁻¹) ^ (G - 1)

theorem capProb_nonneg (G : ℕ) (x : Fin G) : 0 ≤ capProb G x := by
  unfold capProb
  split_ifs <;> positivity

theorem capProb_eq_of_lt {G : ℕ} {x : Fin G} (h : x.val + 1 < G) :
    capProb G x = ((2 : ℝ)⁻¹) ^ (x.val + 1) := by
  unfold capProb
  rw [ite_eq_left h]

theorem capProb_last {G : ℕ} :
    capProb (G + 1) (Fin.last G) = ((2 : ℝ)⁻¹) ^ G := by
  unfold capProb
  simp

theorem sum_capProb_step (G : ℕ) (hG : 1 ≤ G) (f : ℕ → ℝ) :
    ∑ x : Fin (G + 1), capProb (G + 1) x * f (x.val + 1) =
      (∑ x : Fin G, capProb G x * f (x.val + 1)) +
        ((2 : ℝ)⁻¹) ^ G * (f (G + 1) - f G) := by
  cases G with
  | zero => omega
  | succ m =>
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    rw [Fin.sum_univ_castSucc]
    have hinit :
        ∑ i : Fin m, capProb (m + 2) i.castSucc.castSucc * f (i.castSucc.castSucc.val + 1) =
          ∑ i : Fin m, capProb (m + 1) i.castSucc * f (i.castSucc.val + 1) := by
      apply Finset.sum_congr rfl
      intro i _
      have h1 : i.val + 1 < m + 2 := by omega
      have h2 : i.val + 1 < m + 1 := by omega
      simp [capProb, h1, h2]
    rw [hinit]
    have hc1 : capProb (m + 2) (Fin.last m).castSucc = ((2 : ℝ)⁻¹) ^ (m + 1) := by
      unfold capProb
      have : (Fin.last m).castSucc.val + 1 < m + 2 := by simp
      rw [ite_eq_left this]; simp
    have hc2 : capProb (m + 2) (Fin.last (m + 1)) = ((2 : ℝ)⁻¹) ^ (m + 1) := capProb_last
    have hc3 : capProb (m + 1) (Fin.last m) = ((2 : ℝ)⁻¹) ^ m := capProb_last
    rw [hc1, hc2, hc3]
    simp only [Fin.val_castSucc, Fin.val_last, pow_succ]
    ring

theorem sum_capProb_eq_one {G : ℕ} (hG : 1 ≤ G) :
    ∑ x : Fin G, capProb G x = 1 := by
  have h : ∀ G, 1 ≤ G → ∑ x : Fin G, capProb G x * (1 : ℝ) = 1 := by
    intro G hG
    induction G with
    | zero => omega
    | succ m ih =>
      cases m with
      | zero =>
        rw [Fin.sum_univ_one]
        simp [capProb]
      | succ k =>
        rw [sum_capProb_step (k + 1) (by omega) (fun _ => 1), ih (by omega)]
        ring
  simpa using h G hG

/-- Product probability on capped words `Fin l → Fin G`. -/
noncomputable def capWordProb (G l : ℕ) (w : Fin l → Fin G) : ℝ :=
  ∏ i : Fin l, capProb G (w i)

theorem capWordProb_nonneg (G l : ℕ) (w : Fin l → Fin G) : 0 ≤ capWordProb G l w :=
  Finset.prod_nonneg (fun i _ => capProb_nonneg G (w i))

theorem sum_capWordProb_eq_one {G : ℕ} (hG : 1 ≤ G) (l : ℕ) :
    ∑ w : Fin l → Fin G, capWordProb G l w = 1 := by
  unfold capWordProb
  rw [← Fintype.prod_sum (fun (_ : Fin l) (x : Fin G) => capProb G x)]
  simp [sum_capProb_eq_one hG]

theorem capWordProb_eq_inv_two_pow {G l : ℕ} (w : Fin l → Fin G)
    (hs : gapSum (toWord w) < G) :
    capWordProb G l w = ((2 : ℝ)⁻¹) ^ (gapSum (toWord w)) := by
  unfold capWordProb gapSum
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_congr rfl
  intro i _
  have hle : toWord w i ≤ gapSum (toWord w) := by
    unfold gapSum
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  have hlt : (w i).val + 1 < G := lt_of_le_of_lt hle hs
  exact capProb_eq_of_lt hlt

/-- Expectation of a product of coordinate functions under the product measure `capWordProb`. -/
theorem sum_capWordProb_prod {G l : ℕ} (f : Fin l → Fin G → ℝ) :
    ∑ w : Fin l → Fin G, capWordProb G l w * (∏ i : Fin l, f i (w i)) =
      ∏ i : Fin l, ∑ x : Fin G, capProb G x * f i x := by
  unfold capWordProb
  have hmul : ∀ w : Fin l → Fin G,
      (∏ i : Fin l, capProb G (w i)) * (∏ i : Fin l, f i (w i)) =
        ∏ i : Fin l, (capProb G (w i) * f i (w i)) := by
    intro w
    rw [← Finset.prod_mul_distrib]
  simp_rw [hmul]
  exact (Fintype.prod_sum (fun i x => capProb G x * f i x)).symm

/-- Expectation of a single coordinate function under `capWordProb`. -/
theorem sum_capWordProb_coord {G l : ℕ} (hG : 1 ≤ G) (i₀ : Fin l) (g : Fin G → ℝ) :
    ∑ w : Fin l → Fin G, capWordProb G l w * g (w i₀) =
      ∑ x : Fin G, capProb G x * g x := by
  let f : Fin l → Fin G → ℝ := fun i x => if i = i₀ then g x else 1
  have hprod : ∀ w : Fin l → Fin G, g (w i₀) = ∏ i : Fin l, f i (w i) := by
    intro w
    rw [Finset.prod_eq_single i₀]
    · simp [f]
    · intro i _ hne; exact ite_eq_right hne
    · intro h; exact absurd (Finset.mem_univ i₀) h
  simp_rw [hprod]
  rw [sum_capWordProb_prod f, Finset.prod_eq_single i₀]
  · simp [f]
  · intro i _ hne
    simp [f, hne, sum_capProb_eq_one hG]
  · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Expectation of a product of two distinct coordinate functions under `capWordProb`. -/
theorem sum_capWordProb_coord_mul {G l : ℕ} (hG : 1 ≤ G) {i₁ i₂ : Fin l} (hne : i₁ ≠ i₂)
    (g₁ g₂ : Fin G → ℝ) :
    ∑ w : Fin l → Fin G, capWordProb G l w * (g₁ (w i₁) * g₂ (w i₂)) =
      (∑ x : Fin G, capProb G x * g₁ x) * (∑ x : Fin G, capProb G x * g₂ x) := by
  let f : Fin l → Fin G → ℝ := fun i x => if i = i₁ then g₁ x else if i = i₂ then g₂ x else 1
  have hprod : ∀ w : Fin l → Fin G, g₁ (w i₁) * g₂ (w i₂) = ∏ i : Fin l, f i (w i) := by
    intro w
    rw [← Finset.mul_prod_erase Finset.univ (fun i => f i (w i)) (Finset.mem_univ i₁)]
    have h1 : f i₁ (w i₁) = g₁ (w i₁) := by simp [f]
    rw [h1]
    congr 1
    rw [Finset.prod_eq_single i₂]
    · simp [f, hne.symm]
    · intro i hi hne2
      have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
      simp [f, hne1, hne2]
    · intro h
      exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩) h
  simp_rw [hprod]
  rw [sum_capWordProb_prod f, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₁)]
  have h1 : (∑ x : Fin G, capProb G x * f i₁ x) = ∑ x : Fin G, capProb G x * g₁ x := by
    simp [f]
  rw [h1]
  congr 1
  rw [Finset.prod_eq_single i₂]
  · simp [f, hne.symm]
  · intro i hi hne2
    have hne1 : i ≠ i₁ := (Finset.mem_erase.mp hi).1
    simp [f, hne1, hne2, sum_capProb_eq_one hG]
  · intro h
    exact absurd (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ i₂⟩) h

theorem exp_capProb_gap {G : ℕ} (hG : 1 ≤ G) :
    ∑ x : Fin G, capProb G x * ((x.val + 1 : ℕ) : ℝ) = 2 - ((2 : ℝ)⁻¹) ^ (G - 1) := by
  induction G with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Fin.sum_univ_one]
      simp [capProb]
      norm_num
    | succ k =>
      have hstep := sum_capProb_step (k + 1) (by omega) (fun n => (n : ℝ))
      rw [hstep, ih (by omega)]
      simp only [Nat.add_sub_cancel, pow_succ]
      push_cast
      ring

theorem exp_capProb_sq_sub_two {G : ℕ} (hG : 1 ≤ G) :
    ∑ x : Fin G, capProb G x * (((x.val + 1 : ℕ) : ℝ) - 2) ^ 2 =
      2 - (2 * (G : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ (G - 1) := by
  induction G with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      rw [Fin.sum_univ_one]
      simp [capProb]
      norm_num
    | succ k =>
      have hstep := sum_capProb_step (k + 1) (by omega) (fun n => ((n : ℝ) - 2) ^ 2)
      have hih := ih (by omega)
      simp only [Nat.add_sub_cancel] at hih ⊢
      rw [hstep, hih]
      push_cast
      rw [pow_succ]
      ring

theorem exp_capWordProb_sq_sub_two_l {G l : ℕ} (hG : 1 ≤ G) (hl : l ≤ 2 ^ (G - 1)) :
    ∑ w : Fin l → Fin G, capWordProb G l w * ((gapSum (toWord w) : ℝ) - 2 * (l : ℝ)) ^ 2 ≤
      2 * (l : ℝ) := by
  let X : Fin G → ℝ := fun x => ((x.val + 1 : ℕ) : ℝ) - 2
  have hdiff : ∀ w : Fin l → Fin G,
      (gapSum (toWord w) : ℝ) - 2 * (l : ℝ) = ∑ i : Fin l, X (w i) := by
    intro w
    unfold gapSum toWord X
    push_cast
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  simp_rw [hdiff]
  have hsq : ∀ w : Fin l → Fin G,
      (∑ i : Fin l, X (w i)) ^ 2 =
        (∑ i : Fin l, (X (w i)) ^ 2) +
          ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, X (w i) * X (w j) := by
    intro w
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit : ∀ i : Fin l,
        ∑ j : Fin l, X (w i) * X (w j) =
          (X (w i)) ^ 2 + ∑ j ∈ Finset.univ.erase i, X (w i) * X (w j) := by
      intro i
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), sq]
    simp_rw [hsplit, Finset.sum_add_distrib]
  simp_rw [hsq, mul_add, Finset.sum_add_distrib]
  have hdiag :
      ∑ w : Fin l → Fin G, capWordProb G l w * ∑ i : Fin l, (X (w i)) ^ 2 =
        (l : ℝ) * (2 - (2 * (G : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ (G - 1)) := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have h1 : ∀ i : Fin l,
        ∑ w : Fin l → Fin G, capWordProb G l w * (X (w i)) ^ 2 =
          2 - (2 * (G : ℝ) - 1) * ((2 : ℝ)⁻¹) ^ (G - 1) := by
      intro i
      rw [sum_capWordProb_coord hG i (fun x => (X x) ^ 2)]
      exact exp_capProb_sq_sub_two hG
    simp_rw [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hoff :
      ∑ w : Fin l → Fin G, capWordProb G l w *
          ∑ i : Fin l, ∑ j ∈ Finset.univ.erase i, X (w i) * X (w j) =
        (l : ℝ) * ((l - 1 : ℕ) : ℝ) * (((2 : ℝ)⁻¹) ^ (G - 1)) ^ 2 := by
    have hEX : ∑ x : Fin G, capProb G x * X x = -(((2 : ℝ)⁻¹) ^ (G - 1)) := by
      simp_rw [X, mul_sub, Finset.sum_sub_distrib, exp_capProb_gap hG]
      rw [← Finset.sum_mul, sum_capProb_eq_one hG]
      ring
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hinner : ∀ i : Fin l,
        ∑ w : Fin l → Fin G, ∑ j ∈ Finset.univ.erase i, capWordProb G l w * (X (w i) * X (w j)) =
          ((l - 1 : ℕ) : ℝ) * (((2 : ℝ)⁻¹) ^ (G - 1)) ^ 2 := by
      intro i
      rw [Finset.sum_comm]
      have hterm : ∀ j ∈ Finset.univ.erase i,
          ∑ w : Fin l → Fin G, capWordProb G l w * (X (w i) * X (w j)) =
            (((2 : ℝ)⁻¹) ^ (G - 1)) ^ 2 := by
        intro j hj
        have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
        rw [sum_capWordProb_coord_mul hG hne X X, hEX]
        ring
      rw [Finset.sum_congr rfl hterm, Finset.sum_const,
        Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hdiag, hoff]
  have hpow_pos : (0 : ℝ) < ((2 : ℝ)⁻¹) ^ (G - 1) := by positivity
  have hl_bound : ((l - 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (G - 1) ≤ 1 := by
    have h1 : ((l - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ (G - 1) := by
      have : l - 1 ≤ 2 ^ (G - 1) := le_trans (Nat.sub_le l 1) hl
      exact_mod_cast this
    calc ((l - 1 : ℕ) : ℝ) * ((2 : ℝ)⁻¹) ^ (G - 1)
        ≤ (2 : ℝ) ^ (G - 1) * ((2 : ℝ)⁻¹) ^ (G - 1) :=
          mul_le_mul_of_nonneg_right h1 hpow_pos.le
      _ = 1 := by rw [← mul_pow]; norm_num
  have hG1 : (1 : ℝ) ≤ 2 * (G : ℝ) - 1 := by
    have : (1 : ℝ) ≤ (G : ℝ) := by exact_mod_cast hG
    linarith
  nlinarith [mul_le_mul_of_nonneg_right hl_bound hpow_pos.le,
    mul_nonneg (Nat.cast_nonneg l) hpow_pos.le]

private theorem sqrt_pow_of_nonneg {x : ℝ} (hx : 0 ≤ x) (n : ℕ) :
    Real.sqrt (x ^ n) = (Real.sqrt x) ^ n := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_succ, Real.sqrt_mul (pow_nonneg hx k), ih]

private theorem sqrt_add_le_add_sqrt {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  have h1 : 0 ≤ Real.sqrt a + Real.sqrt b := by positivity
  rw [← Real.sqrt_sq h1]
  apply Real.sqrt_le_sqrt
  have hsq : (Real.sqrt a + Real.sqrt b) ^ 2 = a + b + 2 * (Real.sqrt a * Real.sqrt b) := by
    ring_nf
    rw [Real.sq_sqrt ha, Real.sq_sqrt hb]
  rw [hsq]
  have : 0 ≤ Real.sqrt a * Real.sqrt b := by positivity
  linarith

private theorem sqrt_sum_le_sum_sqrt {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) :
    Real.sqrt (∑ i ∈ s, f i) ≤ ∑ i ∈ s, Real.sqrt (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have hfa : 0 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    have hsum : 0 ≤ ∑ i ∈ s, f i := Finset.sum_nonneg hfs
    exact (sqrt_add_le_add_sqrt hfa hsum).trans (add_le_add (le_refl _) (ih hfs))

theorem exp_capProb_inv_sqrt_two_anti {G : ℕ} (hG : 1 ≤ G) :
    ∑ x : Fin (G + 1), capProb (G + 1) x * ((Real.sqrt 2)⁻¹) ^ (x.val + 1) ≤
      ∑ x : Fin G, capProb G x * ((Real.sqrt 2)⁻¹) ^ (x.val + 1) := by
  rw [sum_capProb_step G hG (fun n => ((Real.sqrt 2)⁻¹) ^ n)]
  have hlt : (Real.sqrt 2)⁻¹ ≤ 1 := by
    rw [inv_le_one_iff₀]
    right
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hpow : ((Real.sqrt 2)⁻¹) ^ (G + 1) ≤ ((Real.sqrt 2)⁻¹) ^ G := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (by positivity) hlt
  have hterm : ((2 : ℝ)⁻¹) ^ G * (((Real.sqrt 2)⁻¹) ^ (G + 1) - ((Real.sqrt 2)⁻¹) ^ G) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hpow)
  linarith

theorem exp_capProb_inv_sqrt_two_four :
    ∑ x : Fin 4, capProb 4 x * ((Real.sqrt 2)⁻¹) ^ (x.val + 1) =
      5 / 32 + 9 / 16 * (Real.sqrt 2)⁻¹ := by
  rw [Fin.sum_univ_four]
  simp only [capProb, Fin.val_zero, Fin.val_one, Fin.val_two]
  have h3 : (3 : Fin 4).val = 3 := rfl
  rw [h3]
  norm_num only
  simp only [ite_true, ite_false]
  have hsq : ((Real.sqrt 2)⁻¹) ^ 2 = (2 : ℝ)⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hcube : ((Real.sqrt 2)⁻¹) ^ 3 = (2 : ℝ)⁻¹ * (Real.sqrt 2)⁻¹ := by
    rw [pow_succ, hsq]
  have hfour : ((Real.sqrt 2)⁻¹) ^ 4 = (4 : ℝ)⁻¹ := by
    have : ((Real.sqrt 2)⁻¹) ^ 4 = (((Real.sqrt 2)⁻¹) ^ 2) ^ 2 := by ring
    rw [this, hsq]
    norm_num
  rw [hsq, hcube, hfour]
  ring

theorem exp_capProb_inv_sqrt_two_le {G : ℕ} (hG : 4 ≤ G) :
    ∑ x : Fin G, capProb G x * ((Real.sqrt 2)⁻¹) ^ (x.val + 1) ≤
      5 / 32 + 9 / 16 * (Real.sqrt 2)⁻¹ := by
  induction G with
  | zero => omega
  | succ m ih =>
    by_cases hm : m + 1 = 4
    · have hm3 : m = 3 := by omega
      subst hm3
      exact le_of_eq exp_capProb_inv_sqrt_two_four
    · exact (exp_capProb_inv_sqrt_two_anti (by omega)).trans (ih (by omega))

theorem sqrt_three_mul_ratio_le :
    Real.sqrt 3 * (5 / 32 + 9 / 16 * (Real.sqrt 2)⁻¹) ≤ 97 / 100 := by
  have hsqrt3 : Real.sqrt 3 ≤ 174 / 100 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 174 / 100)]
    exact Real.sqrt_le_sqrt (by norm_num)
  have hinvsqrt2 : (Real.sqrt 2)⁻¹ ≤ 71 / 100 := by
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    rw [inv_le_iff_one_le_mul₀' hsqrt2_pos]
    have hlow : (100 / 71 : ℝ) ≤ Real.sqrt 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 100 / 71)]
      exact Real.sqrt_le_sqrt (by norm_num)
    nlinarith
  have hpos1 : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  have hpos2 : 0 ≤ 5 / 32 + 9 / 16 * (Real.sqrt 2)⁻¹ := by positivity
  nlinarith

theorem exp_capWordProb_sqrt_B {G l : ℕ} (hG : 4 ≤ G) :
    ∑ w : Fin l → Fin G, capWordProb G l w * Real.sqrt (wordBReal (toWord w)) ≤ 34 := by
  have hG1 : 1 ≤ G := by omega
  let ρ : ℝ := ∑ x : Fin G, capProb G x * ((Real.sqrt 2)⁻¹) ^ (x.val + 1)
  have hρ_nonneg : 0 ≤ ρ := Finset.sum_nonneg (fun x _ => mul_nonneg (capProb_nonneg G x) (by positivity))
  have hρ_le : ρ ≤ 5 / 32 + 9 / 16 * (Real.sqrt 2)⁻¹ := exp_capProb_inv_sqrt_two_le hG
  have hρ_le_one : ρ ≤ 1 := by
    have hinvsqrt2 : (Real.sqrt 2)⁻¹ ≤ 1 := by
      rw [inv_le_one_iff₀]; right
      rw [← Real.sqrt_one]
      exact Real.sqrt_le_sqrt (by norm_num)
    linarith
  have hq_le : Real.sqrt 3 * ρ ≤ 97 / 100 :=
    (mul_le_mul_of_nonneg_left hρ_le (Real.sqrt_nonneg 3)).trans sqrt_three_mul_ratio_le
  have hstep1 :
      ∑ w : Fin l → Fin G, capWordProb G l w * Real.sqrt (wordBReal (toWord w)) ≤
        ∑ w : Fin l → Fin G, capWordProb G l w *
          ∑ i : Fin l, Real.sqrt ((3 : ℝ) ^ i.val / (2 : ℝ) ^ (gapPrefix (toWord w) (i.val + 1))) := by
    apply Finset.sum_le_sum
    intro w _
    apply mul_le_mul_of_nonneg_left _ (capWordProb_nonneg G l w)
    rw [wordBReal_eq_sum]
    exact sqrt_sum_le_sum_sqrt Finset.univ _ (fun i _ => by positivity)
  have hterm_eq : ∀ (w : Fin l → Fin G) (i : Fin l),
      Real.sqrt ((3 : ℝ) ^ i.val / (2 : ℝ) ^ (gapPrefix (toWord w) (i.val + 1))) =
        (Real.sqrt 3) ^ i.val *
          ∏ j : Fin l, (if j.val < i.val + 1 then ((Real.sqrt 2)⁻¹) ^ ((w j).val + 1) else 1) := by
    intro w i
    rw [Real.sqrt_div (by positivity), sqrt_pow_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      sqrt_pow_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv, ← inv_pow]
    congr 1
    unfold gapPrefix toWord
    rw [← Finset.prod_pow_eq_pow_sum, Finset.prod_filter]
  calc ∑ w : Fin l → Fin G, capWordProb G l w * Real.sqrt (wordBReal (toWord w))
      ≤ ∑ w : Fin l → Fin G, capWordProb G l w *
          ∑ i : Fin l, (Real.sqrt 3) ^ i.val *
            ∏ j : Fin l, (if j.val < i.val + 1 then ((Real.sqrt 2)⁻¹) ^ ((w j).val + 1) else 1) := by
          simpa only [hterm_eq] using hstep1
    _ = ∑ i : Fin l, (Real.sqrt 3) ^ i.val *
          (∑ w : Fin l → Fin G, capWordProb G l w *
            ∏ j : Fin l, (if j.val < i.val + 1 then ((Real.sqrt 2)⁻¹) ^ ((w j).val + 1) else 1)) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro i _
          apply Finset.sum_congr rfl
          intro w _
          ring
    _ = ∑ i : Fin l, (Real.sqrt 3) ^ i.val * ρ ^ (i.val + 1) := by
          apply Finset.sum_congr rfl
          intro i _
          congr 1
          let fi : Fin l → Fin G → ℝ := fun j x =>
            if j.val < i.val + 1 then ((Real.sqrt 2)⁻¹) ^ (x.val + 1) else 1
          change ∑ w : Fin l → Fin G, capWordProb G l w * ∏ j : Fin l, fi j (w j) = ρ ^ (i.val + 1)
          rw [sum_capWordProb_prod fi]
          have hprod :
              ∏ j : Fin l, ∑ x : Fin G, capProb G x * fi j x =
                ∏ j : Fin l, (if j.val < i.val + 1 then ρ else 1) := by
            apply Finset.prod_congr rfl
            intro j _
            dsimp only [fi]
            by_cases hj : j.val < i.val + 1
            · simp [hj, ρ]
            · simp [hj, sum_capProb_eq_one hG1]
          rw [hprod, ← Finset.prod_filter, Finset.prod_const]
          congr 1
          have hbij : ((Finset.univ : Finset (Fin l)).filter (fun j => j.val < i.val + 1)).card =
              (Finset.range (i.val + 1)).card := by
            refine Finset.card_bij (fun j _ => j.val) ?_ ?_ ?_
            · intro j hj; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
              exact Finset.mem_range.mpr hj
            · intro j₁ _ j₂ _ h; exact Fin.ext h
            · intro m hm
              rw [Finset.mem_range] at hm
              exact ⟨⟨m, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, rfl⟩
          rw [hbij, Finset.card_range]
    _ ≤ ∑ i : Fin l, (97 / 100 : ℝ) ^ i.val := by
          apply Finset.sum_le_sum
          intro i _
          rw [pow_succ, ← mul_assoc, ← mul_pow]
          calc (Real.sqrt 3 * ρ) ^ i.val * ρ
              ≤ (Real.sqrt 3 * ρ) ^ i.val * 1 :=
                mul_le_mul_of_nonneg_left hρ_le_one (by positivity)
            _ = (Real.sqrt 3 * ρ) ^ i.val := mul_one _
            _ ≤ (97 / 100 : ℝ) ^ i.val :=
                pow_le_pow_left₀ (by positivity) hq_le i.val
    _ = ∑ i ∈ Finset.range l, (97 / 100 : ℝ) ^ i := by
          rw [Fin.sum_univ_eq_sum_range (fun i => (97 / 100 : ℝ) ^ i) l]
    _ ≤ 34 := by
          have hgeom := geom_sum_eq (show (97 / 100 : ℝ) ≠ 1 by norm_num) l
          rw [hgeom]
          have hpow : (0 : ℝ) ≤ (97 / 100 : ℝ) ^ l := by positivity
          have hrew : ((97 / 100 : ℝ) ^ l - 1) / (97 / 100 - 1) =
              (100 / 3 : ℝ) * (1 - (97 / 100 : ℝ) ^ l) := by ring
          rw [hrew]
          linarith

/-- Projection `ZMod (3 ^ b) →+* ZMod (3 ^ a)` for `a ≤ b`. -/
def zmodThreeProjLe {a b : ℕ} (h : a ≤ b) : ZMod (3 ^ b) →+* ZMod (3 ^ a) :=
  ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ a))

/-- Single-trit projection `ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k)`. -/
def zmodThreeProj (k : ℕ) : ZMod (3 ^ (k + 1)) →+* ZMod (3 ^ k) :=
  zmodThreeProjLe (Nat.le_succ k)

theorem zmodThreeProjLe_comp {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (z : ZMod (3 ^ c)) :
    zmodThreeProjLe hab (zmodThreeProjLe hbc z) = zmodThreeProjLe (hab.trans hbc) z := by
  unfold zmodThreeProjLe
  rw [← RingHom.comp_apply, ZMod.castHom_comp]

theorem zmodThreeProjLe_refl (a : ℕ) (z : ZMod (3 ^ a)) :
    zmodThreeProjLe le_rfl z = z := by
  unfold zmodThreeProjLe
  simp

theorem zmodThreeProjLe_wordBMod {a b : ℕ} (h : a ≤ b) {n : ℕ} (w : Fin n → ℕ) :
    zmodThreeProjLe h (wordBMod (3 ^ b) w) = wordBMod (3 ^ a) w :=
  wordBMod_castHom (Nat.pow_dvd_pow 3 h) (three_pow_odd b) w

/-- Fiber cardinality of `zmodThreeProjLe : ZMod (3 ^ b) → ZMod (3 ^ a)` is `3 ^ (b - a)`. -/
theorem card_fiber_zmodThreeProjLe {a b : ℕ} (h : a ≤ b) (z₀ : ZMod (3 ^ a)) :
    ((Finset.univ : Finset (ZMod (3 ^ b))).filter (fun z => zmodThreeProjLe h z = z₀)).card =
      3 ^ (b - a) := by
  have : NeZero (3 ^ a) := ⟨by positivity⟩
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  have : NeZero (3 ^ (b - a)) := ⟨by positivity⟩
  have hsplit : 3 ^ b = 3 ^ a * 3 ^ (b - a) := by
    rw [← pow_add, Nat.add_sub_cancel' h]
  rw [← ZMod.card (3 ^ (b - a))]
  refine Finset.card_bij (fun (z : ZMod (3 ^ b)) _ => ((z.val / 3 ^ a : ℕ) : ZMod (3 ^ (b - a))))
    ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro z₁ hz₁ z₂ hz₂ heq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz₁ hz₂
    have hmod1 : z₁.val % 3 ^ a = z₀.val := by
      have hcast : ((z₁.val : ℕ) : ZMod (3 ^ a)) = z₀ := by
        have h1 : zmodThreeProjLe h z₁ = ((z₁.val : ℕ) : ZMod (3 ^ a)) := by
          unfold zmodThreeProjLe
          rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ a))),
            ZMod.natCast_zmod_val]
        exact h1.symm.trans hz₁
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast] at hv
      exact hv
    have hmod2 : z₂.val % 3 ^ a = z₀.val := by
      have hcast : ((z₂.val : ℕ) : ZMod (3 ^ a)) = z₀ := by
        have h2 : zmodThreeProjLe h z₂ = ((z₂.val : ℕ) : ZMod (3 ^ a)) := by
          unfold zmodThreeProjLe
          rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 3 h) (ZMod (3 ^ a))),
            ZMod.natCast_zmod_val]
        exact h2.symm.trans hz₂
      have hv := congrArg ZMod.val hcast
      rw [ZMod.val_natCast] at hv
      exact hv
    have hlt1 : z₁.val / 3 ^ a < 3 ^ (b - a) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z₁.val_lt hsplit)
    have hlt2 : z₂.val / 3 ^ a < 3 ^ (b - a) :=
      Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z₂.val_lt hsplit)
    have hdiv : z₁.val / 3 ^ a = z₂.val / 3 ^ a := by
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv
      exact hv
    have hval : z₁.val = z₂.val := by
      rw [← Nat.div_add_mod z₁.val (3 ^ a), ← Nat.div_add_mod z₂.val (3 ^ a), hdiv, hmod1, hmod2]
    exact ZMod.val_injective (3 ^ b) hval
  · intro t _
    let n : ℕ := z₀.val + 3 ^ a * t.val
    have hn_lt : n < 3 ^ b := by
      have hz₀ := z₀.val_lt
      have ht := t.val_lt
      rw [hsplit]
      calc z₀.val + 3 ^ a * t.val
          < 3 ^ a + 3 ^ a * t.val := by omega
        _ = 3 ^ a * (t.val + 1) := by ring
        _ ≤ 3 ^ a * 3 ^ (b - a) := Nat.mul_le_mul_left _ (by omega)
    refine ⟨(n : ZMod (3 ^ b)), ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      unfold zmodThreeProjLe
      rw [map_natCast]
      change ((z₀.val + 3 ^ a * t.val : ℕ) : ZMod (3 ^ a)) = z₀
      rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · have hvaln : ((n : ZMod (3 ^ b))).val = n := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn_lt]
      rw [hvaln]
      have hdivn : n / 3 ^ a = t.val := by
        have hpos : 0 < 3 ^ a := by positivity
        have h1 : (z₀.val + 3 ^ a * t.val) / 3 ^ a = z₀.val / 3 ^ a + t.val :=
          Nat.add_mul_div_left z₀.val t.val hpos
        rw [show n = z₀.val + 3 ^ a * t.val from rfl, h1, Nat.div_eq_of_lt z₀.val_lt, zero_add]
      rw [hdivn, ZMod.natCast_zmod_val]

theorem card_fiber_zmodThreeProj (k : ℕ) (z₀ : ZMod (3 ^ k)) :
    ((Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun z => zmodThreeProj k z = z₀)).card =
      3 := by
  unfold zmodThreeProj
  simpa using card_fiber_zmodThreeProjLe (Nat.le_succ k) z₀

/-- Joint capped histogram restricted to a predicate `P` on capped words. -/
noncomputable def capHistOn (G l D u : ℕ) (P : (Fin l → Fin G) → Prop) [DecidablePred P]
    (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ u)) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G =>
      P w ∧ gapSum (toWord w) = s ∧ wordBMod D (toWord w) = d ∧ wordBMod (3 ^ u) (toWord w) = z),
    capWordProb G l w

/-- Full capped histogram `P_u(s, d, z)` of `(S_l, B_w mod D, B_w mod 3^u)`. -/
noncomputable def capHist (G l D u : ℕ) (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ u)) : ℝ :=
  capHistOn G l D u (fun _ => True) s d z

theorem capHistOn_nonneg (G l D u : ℕ) (P : (Fin l → Fin G) → Prop) [DecidablePred P]
    (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ u)) :
    0 ≤ capHistOn G l D u P s d z :=
  Finset.sum_nonneg (fun w _ => capWordProb_nonneg G l w)

/-- Summing `capHistOn` at level `b` over fibers of `zmodThreeProjLe` yields level `a`. -/
theorem sum_fiber_capHistOn {G l D a b : ℕ} (h : a ≤ b)
    (P : (Fin l → Fin G) → Prop) [DecidablePred P]
    (s : ℕ) (d : ZMod D) (z₀ : ZMod (3 ^ a)) :
    ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ b))).filter (fun z => zmodThreeProjLe h z = z₀),
        capHistOn G l D b P s d z =
      capHistOn G l D a P s d z₀ := by
  unfold capHistOn
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨z, hz, hP, hs, hd, hzb⟩
      refine ⟨hP, hs, hd, ?_⟩
      rw [← zmodThreeProjLe_wordBMod h (toWord w), hzb, hz]
    · rintro ⟨hP, hs, hd, hza⟩
      refine ⟨wordBMod (3 ^ b) (toWord w), ?_, hP, hs, hd, rfl⟩
      rw [zmodThreeProjLe_wordBMod h (toWord w), hza]
  · intro z₁ _ z₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact hne (hw₁.2.2.2.symm.trans hw₂.2.2.2)

theorem sum_fiber_capHistOn_succ {G l D k : ℕ}
    (P : (Fin l → Fin G) → Prop) [DecidablePred P]
    (s : ℕ) (d : ZMod D) (z₀ : ZMod (3 ^ k)) :
    ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))).filter (fun z => zmodThreeProj k z = z₀),
        capHistOn G l D (k + 1) P s d z =
      capHistOn G l D k P s d z₀ :=
  sum_fiber_capHistOn (Nat.le_succ k) P s d z₀

theorem sum_capHistOn_all {G l D u : ℕ} [NeZero D]
    (P : (Fin l → Fin G) → Prop) [DecidablePred P] :
    ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ u),
        capHistOn G l D u P s d z =
      ∑ w ∈ Finset.univ.filter P, capWordProb G l w := by
  have : NeZero (3 ^ u) := ⟨by positivity⟩
  unfold capHistOn
  have h1 : ∀ (s : ℕ) (d : ZMod D),
      ∑ z : ZMod (3 ^ u),
        ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G =>
          P w ∧ gapSum (toWord w) = s ∧ wordBMod D (toWord w) = d ∧
            wordBMod (3 ^ u) (toWord w) = z), capWordProb G l w =
      ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G =>
        P w ∧ gapSum (toWord w) = s ∧ wordBMod D (toWord w) = d), capWordProb G l w := by
    intro s d
    rw [← Finset.sum_biUnion]
    · congr 1; ext w; simp
    · intro z₁ _ z₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hne (hw₁.2.2.2.symm.trans hw₂.2.2.2)
  simp_rw [h1]
  have h2 : ∀ s : ℕ,
      ∑ d : ZMod D,
        ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G =>
          P w ∧ gapSum (toWord w) = s ∧ wordBMod D (toWord w) = d), capWordProb G l w =
      ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G =>
        P w ∧ gapSum (toWord w) = s), capWordProb G l w := by
    intro s
    rw [← Finset.sum_biUnion]
    · congr 1; ext w; simp
    · intro d₁ _ d₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hne (hw₁.2.2.symm.trans hw₂.2.2)
  simp_rw [h2]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext w
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨_, _, hP, _⟩; exact hP
    · intro hP
      exact ⟨gapSum (toWord w), Nat.lt_succ_of_le (gapSum_toWord_le w), hP, rfl⟩
  · intro s₁ _ s₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact hne (hw₁.2.symm.trans hw₂.2)

theorem capHist_eq_add_compl {G l D u : ℕ}
    (P : (Fin l → Fin G) → Prop) [DecidablePred P]
    (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ u)) :
    capHist G l D u s d z =
      capHistOn G l D u P s d z + capHistOn G l D u (fun w => ¬ P w) s d z := by
  unfold capHist capHistOn
  rw [← Finset.sum_union]
  · congr 1
    ext w
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    tauto
  · rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact hw₂.1 hw₁.1

/-- The `L1` total variation `b_cap(G, l, D, k + 1)` at 0-indexed trit `k` (comparing
`B_w mod 3^{k+1}` to replacing trit `k` by an independent uniform trit in `ZMod 3`). -/
noncomputable def tritTVOn (G l D k : ℕ) [NeZero D]
    (P : (Fin l → Fin G) → Prop) [DecidablePred P] : ℝ :=
  ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
    |capHistOn G l D (k + 1) P s d z -
      capHistOn G l D k P s d (zmodThreeProj k z) / 3|

noncomputable def tritTV (G l D k : ℕ) [NeZero D] : ℝ :=
  tritTVOn G l D k (fun _ => True)

theorem tritTVOn_nonneg (G l D k : ℕ) [NeZero D]
    (P : (Fin l → Fin G) → Prop) [DecidablePred P] :
    0 ≤ tritTVOn G l D k P :=
  Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
    Finset.sum_nonneg (fun _ _ => abs_nonneg _)))

theorem tritTV_nonneg (G l D k : ℕ) [NeZero D] : 0 ≤ tritTV G l D k :=
  tritTVOn_nonneg G l D k (fun _ => True)

/-- Restoring discarded words increases `tritTV` by at most twice the discarded mass. -/
theorem tritTV_le_tritTVOn_add_two_discard {G l D k : ℕ} [NeZero D]
    (P : (Fin l → Fin G) → Prop) [DecidablePred P] :
    tritTV G l D k ≤
      tritTVOn G l D k P + 2 * (∑ w ∈ Finset.univ.filter (fun w => ¬ P w), capWordProb G l w) := by
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  unfold tritTV tritTVOn
  have hpt : ∀ (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ (k + 1))),
      |capHist G l D (k + 1) s d z - capHist G l D k s d (zmodThreeProj k z) / 3| ≤
        |capHistOn G l D (k + 1) P s d z - capHistOn G l D k P s d (zmodThreeProj k z) / 3| +
        (capHistOn G l D (k + 1) (fun w => ¬ P w) s d z +
          capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3) := by
    intro s d z
    rw [capHist_eq_add_compl P s d z, capHist_eq_add_compl P s d (zmodThreeProj k z)]
    have hnn1 := capHistOn_nonneg G l D (k + 1) (fun w => ¬ P w) s d z
    have hnn2 := capHistOn_nonneg G l D k (fun w => ¬ P w) s d (zmodThreeProj k z)
    have hrew :
        (capHistOn G l D (k + 1) P s d z + capHistOn G l D (k + 1) (fun w => ¬ P w) s d z) -
          (capHistOn G l D k P s d (zmodThreeProj k z) +
            capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z)) / 3 =
        (capHistOn G l D (k + 1) P s d z - capHistOn G l D k P s d (zmodThreeProj k z) / 3) +
        (capHistOn G l D (k + 1) (fun w => ¬ P w) s d z -
          capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3) := by ring
    rw [hrew]
    have h1 := abs_add_le
      (capHistOn G l D (k + 1) P s d z - capHistOn G l D k P s d (zmodThreeProj k z) / 3)
      (capHistOn G l D (k + 1) (fun w => ¬ P w) s d z -
        capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3)
    have h2 : |capHistOn G l D (k + 1) (fun w => ¬ P w) s d z -
        capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3| ≤
        capHistOn G l D (k + 1) (fun w => ¬ P w) s d z +
        capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  have hsum1 :
      ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        |capHist G l D (k + 1) s d z - capHist G l D k s d (zmodThreeProj k z) / 3| ≤
      (∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        |capHistOn G l D (k + 1) P s d z - capHistOn G l D k P s d (zmodThreeProj k z) / 3|) +
      ((∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        capHistOn G l D (k + 1) (fun w => ¬ P w) s d z) +
      (∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3)) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun s _ => Finset.sum_le_sum (fun d _ =>
      Finset.sum_le_sum (fun z _ => hpt s d z)))
  have hsum_proj :
      ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3 =
      ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ k),
        capHistOn G l D k (fun w => ¬ P w) s d z₀ := by
    apply Finset.sum_congr rfl; intro s _
    apply Finset.sum_congr rfl; intro d _
    rw [← Finset.sum_fiberwise_of_maps_to (g := zmodThreeProj k)
      (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl; intro z₀ _
    have hconst :
        ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProj k z = z₀),
          capHistOn G l D k (fun w => ¬ P w) s d (zmodThreeProj k z) / 3 =
        ∑ _z ∈ Finset.univ.filter (fun z => zmodThreeProj k z = z₀),
          capHistOn G l D k (fun w => ¬ P w) s d z₀ / 3 := by
      apply Finset.sum_congr rfl
      intro z hz
      rw [(Finset.mem_filter.mp hz).2]
    rw [hconst, Finset.sum_const, card_fiber_zmodThreeProj k z₀, nsmul_eq_mul]
    ring
  rw [hsum_proj, sum_capHistOn_all, sum_capHistOn_all] at hsum1
  unfold capHist at hsum1
  linarith

/-- Quadratic energy `E_u = 3^u * ∑_{s, d, z} P_u(s, d, z)^2`. -/
noncomputable def histEnergy (G l D u : ℕ) [NeZero D]
    (P : (Fin l → Fin G) → Prop) [DecidablePred P] : ℝ :=
  (3 : ℝ) ^ u *
    ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ u),
      (capHistOn G l D u P s d z) ^ 2

theorem histEnergy_nonneg (G l D u : ℕ) [NeZero D]
    (P : (Fin l → Fin G) → Prop) [DecidablePred P] :
    0 ≤ histEnergy G l D u P := by
  unfold histEnergy
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _))))

/-- Energy telescoping identity:
`E_{k+1} - E_k = 3^{k+1} * ∑_{s, d, z} (P_{k+1}(s, d, z) - P_k(s, d, proj z) / 3)^2`. -/
theorem histEnergy_succ_sub (G l D k : ℕ) [NeZero D]
    (P : (Fin l → Fin G) → Prop) [DecidablePred P] :
    histEnergy G l D (k + 1) P - histEnergy G l D k P =
      (3 : ℝ) ^ (k + 1) *
        ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
          (capHistOn G l D (k + 1) P s d z -
            capHistOn G l D k P s d (zmodThreeProj k z) / 3) ^ 2 := by
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  unfold histEnergy
  have hinner : ∀ (s : ℕ) (d : ZMod D),
      (3 : ℝ) ^ (k + 1) *
        (∑ z : ZMod (3 ^ (k + 1)),
          (capHistOn G l D (k + 1) P s d z -
            capHistOn G l D k P s d (zmodThreeProj k z) / 3) ^ 2) =
      (3 : ℝ) ^ (k + 1) * (∑ z : ZMod (3 ^ (k + 1)), (capHistOn G l D (k + 1) P s d z) ^ 2) -
        (3 : ℝ) ^ k * (∑ z₀ : ZMod (3 ^ k), (capHistOn G l D k P s d z₀) ^ 2) := by
    intro s d
    rw [← Finset.sum_fiberwise_of_maps_to (g := zmodThreeProj k)
      (fun _ _ => Finset.mem_univ _)]
    have hfib : ∀ z₀ : ZMod (3 ^ k),
        ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProj k z = z₀),
          (capHistOn G l D (k + 1) P s d z -
            capHistOn G l D k P s d (zmodThreeProj k z) / 3) ^ 2 =
        (∑ z ∈ Finset.univ.filter (fun z => zmodThreeProj k z = z₀),
          (capHistOn G l D (k + 1) P s d z) ^ 2) -
          (capHistOn G l D k P s d z₀) ^ 2 / 3 := by
      intro z₀
      have hrew :
          ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProj k z = z₀),
            (capHistOn G l D (k + 1) P s d z -
              capHistOn G l D k P s d (zmodThreeProj k z) / 3) ^ 2 =
          ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProj k z = z₀),
            ((capHistOn G l D (k + 1) P s d z) ^ 2 -
              2 / 3 * capHistOn G l D k P s d z₀ * capHistOn G l D (k + 1) P s d z +
              (capHistOn G l D k P s d z₀) ^ 2 / 9) := by
        apply Finset.sum_congr rfl
        intro z hz
        rw [(Finset.mem_filter.mp hz).2]
        ring
      rw [hrew, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        sum_fiber_capHistOn_succ P s d z₀, Finset.sum_const,
        card_fiber_zmodThreeProj k z₀, nsmul_eq_mul]
      ring
    simp_rw [hfib, Finset.sum_sub_distrib]
    rw [Finset.sum_fiberwise_of_maps_to (g := zmodThreeProj k) (fun _ _ => Finset.mem_univ _),
      mul_sub, ← Finset.sum_div, pow_succ]
    ring
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro d _
  exact (hinner s d).symm

/-- Elementary Cauchy–Schwarz inequality on a finite set. -/
theorem sq_sum_le_card_mul_sum_sq {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    (∑ i ∈ s, f i) ^ 2 ≤ (s.card : ℝ) * ∑ i ∈ s, (f i) ^ 2 := by
  have hnonneg : 0 ≤ ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => sq_nonneg _))
  have hexp :
      ∑ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        2 * (s.card : ℝ) * (∑ i ∈ s, (f i) ^ 2) - 2 * (∑ i ∈ s, f i) ^ 2 := by
    have h1 : ∀ i ∈ s, ∑ j ∈ s, (f i - f j) ^ 2 =
        (s.card : ℝ) * (f i) ^ 2 - 2 * f i * (∑ j ∈ s, f j) + ∑ j ∈ s, (f j) ^ 2 := by
      intro i _
      have : ∀ j, (f i - f j) ^ 2 = (f i) ^ 2 - 2 * f i * f j + (f j) ^ 2 := fun j => by ring
      simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
        nsmul_eq_mul, ← Finset.mul_sum]
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, Finset.sum_const, nsmul_eq_mul]
    ring
  linarith

/-- Largest natural number `M` with `M ^ 5 ≤ l`. -/
def fifthRoot (l : ℕ) : ℕ :=
  ((Finset.range (l + 1)).filter (fun m => m ^ 5 ≤ l)).max'
    ⟨0, by simp⟩

theorem fifthRoot_pow_le (l : ℕ) : (fifthRoot l) ^ 5 ≤ l := by
  have hmem := Finset.max'_mem ((Finset.range (l + 1)).filter (fun m => m ^ 5 ≤ l)) ⟨0, by simp⟩
  exact (Finset.mem_filter.mp hmem).2

theorem lt_succ_fifthRoot_pow (l : ℕ) : l < (fifthRoot l + 1) ^ 5 := by
  by_contra h
  push Not at h
  have hle_l : fifthRoot l + 1 ≤ l := by
    have h1 : fifthRoot l + 1 ≤ (fifthRoot l + 1) ^ 5 :=
      Nat.le_self_pow (by norm_num) (fifthRoot l + 1)
    exact le_trans h1 h
  have hmem : fifthRoot l + 1 ∈ (Finset.range (l + 1)).filter (fun m => m ^ 5 ≤ l) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h⟩
  have hmax := Finset.le_max' _ _ hmem
  change fifthRoot l + 1 ≤ fifthRoot l at hmax
  omega

theorem le_fifthRoot_of_pow_le {l m : ℕ} (h : m ^ 5 ≤ l) : m ≤ fifthRoot l := by
  have hml : m ≤ l := le_trans (Nat.le_self_pow (by norm_num) m) h
  have hmem : m ∈ (Finset.range (l + 1)).filter (fun x => x ^ 5 ≤ l) := by
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨by omega, h⟩
  exact Finset.le_max' _ _ hmem

theorem fifthRoot_mono {l₁ l₂ : ℕ} (h : l₁ ≤ l₂) : fifthRoot l₁ ≤ fifthRoot l₂ :=
  le_fifthRoot_of_pow_le ((fifthRoot_pow_le l₁).trans h)

theorem l_le_32_mul_fifthRoot_pow {l : ℕ} (hl : 1 ≤ l) :
    l ≤ 32 * (fifthRoot l) ^ 5 := by
  have hM1 : 1 ≤ fifthRoot l := le_fifthRoot_of_pow_le (by simpa using hl)
  have hlt := lt_succ_fifthRoot_pow l
  have h2 : fifthRoot l + 1 ≤ 2 * fifthRoot l := by omega
  have hpow : (fifthRoot l + 1) ^ 5 ≤ (2 * fifthRoot l) ^ 5 := Nat.pow_le_pow_left h2 5
  have h32 : (2 * fifthRoot l) ^ 5 = 32 * (fifthRoot l) ^ 5 := by ring
  omega

/-- Retained-word predicate in equation `(8)`. -/
def isRetained (G l : ℕ) (w : Fin l → Fin G) : Prop :=
  let M := fifthRoot l
  let s := gapSum (toWord w)
  2 * l ≤ s + M ^ 3 ∧ s ≤ 2 * l + M ^ 3 ∧ wordNum (toWord w) ≤ M * 2 ^ s

instance (G l : ℕ) : DecidablePred (isRetained G l) := by
  intro w; unfold isRetained; infer_instance

/-- Key arithmetic inequality `3^v ≤ 2^s` for `v = 6l/5` and retained `s` when `l ≥ 3125`. -/
theorem three_pow_v_le_two_pow_s {l s : ℕ} (hl : 3125 ≤ l)
    (hs : 2 * l ≤ s + (fifthRoot l) ^ 3) :
    3 ^ (6 * l / 5) ≤ 2 ^ s := by
  set M := fifthRoot l
  have hM5 : 5 ≤ M := le_fifthRoot_of_pow_le (by norm_num; exact hl)
  have hMpow : M ^ 5 ≤ l := fifthRoot_pow_le l
  have h15 : 15 * (M ^ 3 + 29) ≤ l := by
    have hM2 : 25 ≤ M ^ 2 := by nlinarith
    have hM3 : 125 ≤ M ^ 3 := by nlinarith
    have : 25 * M ^ 3 ≤ M ^ 5 := by
      calc 25 * M ^ 3 ≤ M ^ 2 * M ^ 3 := Nat.mul_le_mul_right _ hM2
        _ = M ^ 5 := by ring
    omega
  set v := 6 * l / 5
  set q := v / 18
  have h15q : 15 * q ≤ l := by omega
  have hv_lt : v ≤ 18 * (q + 1) := by omega
  have h3_18 : 3 ^ 18 ≤ 2 ^ 29 := by norm_num
  have h29 : 29 * (q + 1) ≤ s := by omega
  calc 3 ^ v
      ≤ 3 ^ (18 * (q + 1)) := Nat.pow_le_pow_right (by norm_num) hv_lt
    _ = (3 ^ 18) ^ (q + 1) := by rw [pow_mul]
    _ ≤ (2 ^ 29) ^ (q + 1) := Nat.pow_le_pow_left h3_18 (q + 1)
    _ = 2 ^ (29 * (q + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ s := Nat.pow_le_pow_right (by norm_num) h29

/-- Level-`v` point bound on the retained histogram using numerator decoding. -/
theorem retHist_level_v_le {G l D : ℕ} (hGl : 3 * l < G) (hl : 3125 ≤ l)
    (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ (6 * l / 5))) :
    capHistOn G l D (6 * l / 5) (isRetained G l) s d z ≤
      2 * (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5) := by
  have hM5 : 5 ≤ fifthRoot l := le_fifthRoot_of_pow_le (by norm_num; exact hl)
  have hMpow : (fifthRoot l) ^ 5 ≤ l := fifthRoot_pow_le l
  have hM3_le_l : (fifthRoot l) ^ 3 ≤ l := by
    calc (fifthRoot l) ^ 3 ≤ (fifthRoot l) ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      _ ≤ l := hMpow
  unfold capHistOn
  set S := Finset.univ.filter (fun w : Fin l → Fin G =>
    isRetained G l w ∧ gapSum (toWord w) = s ∧ wordBMod D (toWord w) = d ∧
      wordBMod (3 ^ (6 * l / 5)) (toWord w) = z)
  by_cases hS : S.Nonempty
  · obtain ⟨w₀, hw₀⟩ := hS
    have hw₀' := (Finset.mem_filter.mp hw₀).2
    have hret₀ : isRetained G l w₀ := hw₀'.1
    have hs₀ : gapSum (toWord w₀) = s := hw₀'.2.1
    unfold isRetained at hret₀
    rw [hs₀] at hret₀
    have hs_low : 2 * l ≤ s + (fifthRoot l) ^ 3 := hret₀.1
    have hs_hi : s ≤ 2 * l + (fifthRoot l) ^ 3 := hret₀.2.1
    have hs_lt_G : s < G := by omega
    have hprob : ∀ w ∈ S, capWordProb G l w = ((2 : ℝ)⁻¹) ^ s := by
      intro w hw
      have hsw : gapSum (toWord w) = s := (Finset.mem_filter.mp hw).2.2.1
      rw [capWordProb_eq_inv_two_pow w (by omega), hsw]
    rw [Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul]
    have hcard_le : S.card ≤ fifthRoot l * 2 ^ s / 3 ^ (6 * l / 5) + 1 := by
      have hcard_range : (Finset.range (fifthRoot l * 2 ^ s / 3 ^ (6 * l / 5) + 1)).card =
          fifthRoot l * 2 ^ s / 3 ^ (6 * l / 5) + 1 := Finset.card_range _
      rw [← hcard_range]
      refine Finset.card_le_card_of_injOn (fun w => wordNum (toWord w) / 3 ^ (6 * l / 5)) ?_ ?_
      · intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        have hret : isRetained G l w := hw'.1
        have hsw : gapSum (toWord w) = s := hw'.2.1
        unfold isRetained at hret
        rw [hsw] at hret
        rw [Finset.mem_coe, Finset.mem_range]
        exact Nat.lt_succ_of_le (Nat.div_le_div_right hret.2.2)
      · intro w₁ hw₁ w₂ hw₂ hdiv
        have h1 := (Finset.mem_filter.mp hw₁).2
        have h2 := (Finset.mem_filter.mp hw₂).2
        have hs1 : gapSum (toWord w₁) = s := h1.2.1
        have hs2 : gapSum (toWord w₂) = s := h2.2.1
        have hz1 : wordBMod (3 ^ (6 * l / 5)) (toWord w₁) = z := h1.2.2.2
        have hz2 : wordBMod (3 ^ (6 * l / 5)) (toWord w₂) = z := h2.2.2.2
        have hnum_zmod : (wordNum (toWord w₁) : ZMod (3 ^ (6 * l / 5))) =
            (wordNum (toWord w₂) : ZMod (3 ^ (6 * l / 5))) := by
          rw [← wordBMod_mul_two_pow (three_pow_odd (6 * l / 5)) (toWord w₁),
            ← wordBMod_mul_two_pow (three_pow_odd (6 * l / 5)) (toWord w₂), hs1, hs2, hz1, hz2]
        have : NeZero (3 ^ (6 * l / 5)) := ⟨by positivity⟩
        have hmod : wordNum (toWord w₁) % 3 ^ (6 * l / 5) = wordNum (toWord w₂) % 3 ^ (6 * l / 5) := by
          have hv := congrArg ZMod.val hnum_zmod
          rw [ZMod.val_natCast, ZMod.val_natCast] at hv
          exact hv
        have hnum_eq : wordNum (toWord w₁) = wordNum (toWord w₂) := by
          dsimp only at hdiv
          rw [← Nat.div_add_mod (wordNum (toWord w₁)) (3 ^ (6 * l / 5)),
            ← Nat.div_add_mod (wordNum (toWord w₂)) (3 ^ (6 * l / 5)), hdiv, hmod]
        exact toWord_inj (wordNum_pos_inj (toWord_pos w₁) (toWord_pos w₂)
          (hs1.trans hs2.symm) hnum_eq)
    have hcardR : (S.card : ℝ) ≤ (fifthRoot l : ℝ) * (2 : ℝ) ^ s / (3 : ℝ) ^ (6 * l / 5) + 1 := by
      have h1 : (S.card : ℝ) ≤ ((fifthRoot l * 2 ^ s / 3 ^ (6 * l / 5) : ℕ) : ℝ) + 1 := by
        exact_mod_cast hcard_le
      have h2 : ((fifthRoot l * 2 ^ s / 3 ^ (6 * l / 5) : ℕ) : ℝ) ≤
          ((fifthRoot l * 2 ^ s : ℕ) : ℝ) / ((3 ^ (6 * l / 5) : ℕ) : ℝ) :=
        Nat.cast_div_le
      push_cast at h2
      linarith
    have h32 : ((3 : ℝ) ^ (6 * l / 5)) ≤ (2 : ℝ) ^ s := by
      exact_mod_cast three_pow_v_le_two_pow_s hl hs_low
    have hinv_le : ((2 : ℝ)⁻¹) ^ s ≤ 1 / (3 : ℝ) ^ (6 * l / 5) := by
      rw [inv_pow, one_div]
      exact inv_anti₀ (by positivity) h32
    have hM1 : (1 : ℝ) ≤ (fifthRoot l : ℝ) := by exact_mod_cast (show 1 ≤ fifthRoot l by omega)
    calc (S.card : ℝ) * ((2 : ℝ)⁻¹) ^ s
        ≤ ((fifthRoot l : ℝ) * (2 : ℝ) ^ s / (3 : ℝ) ^ (6 * l / 5) + 1) * ((2 : ℝ)⁻¹) ^ s :=
          mul_le_mul_of_nonneg_right hcardR (by positivity)
      _ = (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5) + ((2 : ℝ)⁻¹) ^ s := by
          rw [add_mul, one_mul, div_mul_eq_mul_div, mul_assoc, ← mul_pow]
          norm_num
      _ ≤ (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5) + 1 / (3 : ℝ) ^ (6 * l / 5) := by linarith
      _ ≤ (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5) + (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5) := by
          gcongr
      _ = 2 * (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5) := by ring
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    rw [hS, Finset.sum_empty]
    positivity

theorem retEnergy_level_v_le {G l D : ℕ} [NeZero D] (hG : 1 ≤ G) (hGl : 3 * l < G)
    (hl : 3125 ≤ l) :
    histEnergy G l D (6 * l / 5) (isRetained G l) ≤ 2 * (fifthRoot l : ℝ) := by
  unfold histEnergy
  have hsq : ∀ (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ (6 * l / 5))),
      (capHistOn G l D (6 * l / 5) (isRetained G l) s d z) ^ 2 ≤
        (2 * (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5)) *
          capHistOn G l D (6 * l / 5) (isRetained G l) s d z := by
    intro s d z
    rw [sq]
    exact mul_le_mul_of_nonneg_right (retHist_level_v_le hGl hl s d z)
      (capHistOn_nonneg G l D (6 * l / 5) (isRetained G l) s d z)
  have hsum :
      ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (6 * l / 5)),
        (capHistOn G l D (6 * l / 5) (isRetained G l) s d z) ^ 2 ≤
      (2 * (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5)) *
        ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (6 * l / 5)),
          capHistOn G l D (6 * l / 5) (isRetained G l) s d z := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro s _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro d _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro z _
    exact hsq s d z
  have hmass :
      ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (6 * l / 5)),
        capHistOn G l D (6 * l / 5) (isRetained G l) s d z ≤ 1 := by
    rw [sum_capHistOn_all]
    calc ∑ w ∈ Finset.univ.filter (isRetained G l), capWordProb G l w
        ≤ ∑ w : Fin l → Fin G, capWordProb G l w :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun w _ _ => capWordProb_nonneg G l w)
      _ = 1 := sum_capWordProb_eq_one hG l
  have h3pos : (0 : ℝ) < (3 : ℝ) ^ (6 * l / 5) := by positivity
  calc (3 : ℝ) ^ (6 * l / 5) *
        ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (6 * l / 5)),
          (capHistOn G l D (6 * l / 5) (isRetained G l) s d z) ^ 2
      ≤ (3 : ℝ) ^ (6 * l / 5) * ((2 * (fifthRoot l : ℝ) / (3 : ℝ) ^ (6 * l / 5)) *
          ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (6 * l / 5)),
            capHistOn G l D (6 * l / 5) (isRetained G l) s d z) :=
        mul_le_mul_of_nonneg_left hsum h3pos.le
    _ = 2 * (fifthRoot l : ℝ) *
          ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (6 * l / 5)),
            capHistOn G l D (6 * l / 5) (isRetained G l) s d z := by
        field_simp [h3pos.ne']
    _ ≤ 2 * (fifthRoot l : ℝ) * 1 := mul_le_mul_of_nonneg_left hmass (by positivity)
    _ = 2 * (fifthRoot l : ℝ) := mul_one _

/-- Discarded mass tail bound: `P(¬ isRetained) ≤ 98 / √M`. -/
theorem discard_mass_le {G l : ℕ} (hG4 : 4 ≤ G) (hGl : 3 * l < G) (hl : 3125 ≤ l) :
    ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G => ¬ isRetained G l w), capWordProb G l w ≤
      98 / Real.sqrt (fifthRoot l : ℝ) := by
  have hG1 : 1 ≤ G := by omega
  have hM5 : 5 ≤ fifthRoot l := le_fifthRoot_of_pow_le (by norm_num; exact hl)
  have hMpos : (0 : ℝ) < (fifthRoot l : ℝ) := by exact_mod_cast (show 0 < fifthRoot l by omega)
  have hsqrt_pos : 0 < Real.sqrt (fifthRoot l : ℝ) := Real.sqrt_pos.mpr hMpos
  have hl_le_pow : l ≤ 2 ^ (G - 1) := by
    have hlt : G - 1 < 2 ^ (G - 1) := Nat.lt_two_pow_self
    omega
  set A := Finset.univ.filter (fun w : Fin l → Fin G =>
    ¬ (2 * l ≤ gapSum (toWord w) + (fifthRoot l) ^ 3 ∧ gapSum (toWord w) ≤ 2 * l + (fifthRoot l) ^ 3))
  set B := Finset.univ.filter (fun w : Fin l → Fin G =>
    ¬ (wordNum (toWord w) ≤ fifthRoot l * 2 ^ gapSum (toWord w)))
  have hsub : Finset.univ.filter (fun w : Fin l → Fin G => ¬ isRetained G l w) ⊆ A ∪ B := by
    intro w hw
    have hnot : ¬ isRetained G l w := (Finset.mem_filter.mp hw).2
    unfold isRetained at hnot
    simp only [Finset.mem_union, A, B, Finset.mem_filter, Finset.mem_univ, true_and]
    tauto
  have hunion :
      ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G => ¬ isRetained G l w), capWordProb G l w ≤
        (∑ w ∈ A, capWordProb G l w) + (∑ w ∈ B, capWordProb G l w) := by
    have h1 : ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G => ¬ isRetained G l w),
          capWordProb G l w ≤ ∑ w ∈ A ∪ B, capWordProb G l w :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub (fun w _ _ => capWordProb_nonneg G l w)
    have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := capWordProb G l)
    have hnn : 0 ≤ ∑ w ∈ A ∩ B, capWordProb G l w :=
      Finset.sum_nonneg (fun w _ => capWordProb_nonneg G l w)
    linarith
  have hA : ∑ w ∈ A, capWordProb G l w ≤ 64 / Real.sqrt (fifthRoot l : ℝ) := by
    have hcheb :
        ((fifthRoot l : ℝ) ^ 6) * ∑ w ∈ A, capWordProb G l w ≤ 2 * (l : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ w ∈ A, (fifthRoot l : ℝ) ^ 6 * capWordProb G l w
          ≤ ∑ w ∈ A, capWordProb G l w * ((gapSum (toWord w) : ℝ) - 2 * (l : ℝ)) ^ 2 := by
            apply Finset.sum_le_sum
            intro w hw
            have hAw := (Finset.mem_filter.mp hw).2
            rw [mul_comm ((fifthRoot l : ℝ) ^ 6)]
            apply mul_le_mul_of_nonneg_left _ (capWordProb_nonneg G l w)
            have h6 : (fifthRoot l : ℝ) ^ 6 = ((fifthRoot l : ℝ) ^ 3) ^ 2 := by ring
            rw [h6]
            have hcase : (gapSum (toWord w) : ℝ) + (fifthRoot l : ℝ) ^ 3 < 2 * (l : ℝ) ∨
                2 * (l : ℝ) + (fifthRoot l : ℝ) ^ 3 < (gapSum (toWord w) : ℝ) := by
              by_cases h1 : 2 * l ≤ gapSum (toWord w) + (fifthRoot l) ^ 3
              · right
                have h2 : 2 * l + (fifthRoot l) ^ 3 < gapSum (toWord w) := by omega
                exact_mod_cast h2
              · left
                have h2 : gapSum (toWord w) + (fifthRoot l) ^ 3 < 2 * l := by omega
                exact_mod_cast h2
            have hM3_nn : 0 ≤ (fifthRoot l : ℝ) ^ 3 := by positivity
            rcases hcase with hlt | hgt <;> nlinarith
        _ ≤ ∑ w : Fin l → Fin G, capWordProb G l w * ((gapSum (toWord w) : ℝ) - 2 * (l : ℝ)) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun w _ _ => mul_nonneg (capWordProb_nonneg G l w) (sq_nonneg _))
        _ ≤ 2 * (l : ℝ) := exp_capWordProb_sq_sub_two_l hG1 hl_le_pow
    have hl32 : (l : ℝ) ≤ 32 * (fifthRoot l : ℝ) ^ 5 := by
      exact_mod_cast l_le_32_mul_fifthRoot_pow (by omega)
    have hA_M : ∑ w ∈ A, capWordProb G l w ≤ 64 / (fifthRoot l : ℝ) := by
      rw [le_div_iff₀ hMpos]
      have hM5_pos : (0 : ℝ) < (fifthRoot l : ℝ) ^ 5 := by positivity
      have h6 : (fifthRoot l : ℝ) ^ 6 = (fifthRoot l : ℝ) ^ 5 * (fifthRoot l : ℝ) := by ring
      nlinarith
    have hsqrt_le_M : Real.sqrt (fifthRoot l : ℝ) ≤ (fifthRoot l : ℝ) := by
      have hM1 : (1 : ℝ) ≤ (fifthRoot l : ℝ) := by exact_mod_cast (show 1 ≤ fifthRoot l by omega)
      have : Real.sqrt (fifthRoot l : ℝ) ≤ Real.sqrt ((fifthRoot l : ℝ) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith)
      rwa [Real.sqrt_sq hMpos.le] at this
    exact hA_M.trans (div_le_div_of_nonneg_left (by norm_num) hsqrt_pos hsqrt_le_M)
  have hB : ∑ w ∈ B, capWordProb G l w ≤ 34 / Real.sqrt (fifthRoot l : ℝ) := by
    have hmarkov :
        Real.sqrt (fifthRoot l : ℝ) * ∑ w ∈ B, capWordProb G l w ≤ 34 := by
      rw [Finset.mul_sum]
      calc ∑ w ∈ B, Real.sqrt (fifthRoot l : ℝ) * capWordProb G l w
          ≤ ∑ w ∈ B, capWordProb G l w * Real.sqrt (wordBReal (toWord w)) := by
            apply Finset.sum_le_sum
            intro w hw
            have hBw := (Finset.mem_filter.mp hw).2
            rw [mul_comm (Real.sqrt (fifthRoot l : ℝ))]
            apply mul_le_mul_of_nonneg_left _ (capWordProb_nonneg G l w)
            apply Real.sqrt_le_sqrt
            have hgt : fifthRoot l * 2 ^ gapSum (toWord w) < wordNum (toWord w) := by omega
            have hle : (fifthRoot l : ℝ) ≤ wordBReal (toWord w) := by
              unfold wordBReal
              rw [le_div_iff₀ (by positivity)]
              exact_mod_cast hgt.le
            exact hle
        _ ≤ ∑ w : Fin l → Fin G, capWordProb G l w * Real.sqrt (wordBReal (toWord w)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun w _ _ => mul_nonneg (capWordProb_nonneg G l w) (Real.sqrt_nonneg _))
        _ ≤ 34 := exp_capWordProb_sqrt_B hG4
    rw [le_div_iff₀ hsqrt_pos]
    linarith
  calc ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G => ¬ isRetained G l w), capWordProb G l w
      ≤ (∑ w ∈ A, capWordProb G l w) + (∑ w ∈ B, capWordProb G l w) := hunion
    _ ≤ 64 / Real.sqrt (fifthRoot l : ℝ) + 34 / Real.sqrt (fifthRoot l : ℝ) := add_le_add hA hB
    _ = 98 / Real.sqrt (fifthRoot l : ℝ) := by ring

/-- Cauchy–Schwarz bound on retained trit variation in terms of energy jump. -/
theorem tritTVOn_retained_sq_le {G l D k : ℕ} [NeZero D] (hGl : 3 * l < G) (hl : 3125 ≤ l) :
    (tritTVOn G l D k (isRetained G l)) ^ 2 ≤
      3 * (D : ℝ) * ((fifthRoot l : ℝ) ^ 3) *
        (histEnergy G l D (k + 1) (isRetained G l) - histEnergy G l D k (isRetained G l)) := by
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have hM5 : 5 ≤ fifthRoot l := le_fifthRoot_of_pow_le (by norm_num; exact hl)
  have hMpow : (fifthRoot l) ^ 5 ≤ l := fifthRoot_pow_le l
  have hM3_le_l : (fifthRoot l) ^ 3 ≤ l :=
    (Nat.pow_le_pow_right (by omega) (by norm_num : 3 ≤ 5)).trans hMpow
  set S_ret := Finset.Icc (2 * l - (fifthRoot l) ^ 3) (2 * l + (fifthRoot l) ^ 3)
  have hS_sub : S_ret ⊆ Finset.range (l * G + 1) := by
    intro s hs
    rw [Finset.mem_Icc] at hs
    rw [Finset.mem_range]
    have : 3 * l < l * G := by nlinarith
    omega
  have hzero_out : ∀ (u : ℕ) (s : ℕ) (d : ZMod D) (z : ZMod (3 ^ u)),
      s ∉ S_ret → capHistOn G l D u (isRetained G l) s d z = 0 := by
    intro u s d z hs
    unfold capHistOn
    apply Finset.sum_eq_zero
    intro w hw
    exfalso
    have h' := (Finset.mem_filter.mp hw).2
    have hret := h'.1
    have hsw := h'.2.1
    unfold isRetained at hret
    rw [hsw] at hret
    apply hs
    rw [Finset.mem_Icc]
    omega
  have hrestrict_tv :
      tritTVOn G l D k (isRetained G l) =
        ∑ s ∈ S_ret, ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
          |capHistOn G l D (k + 1) (isRetained G l) s d z -
            capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3| := by
    unfold tritTVOn
    symm
    apply Finset.sum_subset hS_sub
    intro s _ hs
    apply Finset.sum_eq_zero; intro d _
    apply Finset.sum_eq_zero; intro z _
    rw [hzero_out (k + 1) s d z hs, hzero_out k s d (zmodThreeProj k z) hs]
    simp
  have hrestrict_sq :
      ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        (capHistOn G l D (k + 1) (isRetained G l) s d z -
          capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3) ^ 2 =
      ∑ s ∈ S_ret, ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        (capHistOn G l D (k + 1) (isRetained G l) s d z -
          capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3) ^ 2 := by
    symm
    apply Finset.sum_subset hS_sub
    intro s _ hs
    apply Finset.sum_eq_zero; intro d _
    apply Finset.sum_eq_zero; intro z _
    rw [hzero_out (k + 1) s d z hs, hzero_out k s d (zmodThreeProj k z) hs]
    simp
  set T := S_ret ×ˢ ((Finset.univ : Finset (ZMod D)) ×ˢ (Finset.univ : Finset (ZMod (3 ^ (k + 1)))))
  let f : ℕ × ZMod D × ZMod (3 ^ (k + 1)) → ℝ := fun x =>
    |capHistOn G l D (k + 1) (isRetained G l) x.1 x.2.1 x.2.2 -
      capHistOn G l D k (isRetained G l) x.1 x.2.1 (zmodThreeProj k x.2.2) / 3|
  have htv_eq : tritTVOn G l D k (isRetained G l) = ∑ x ∈ T, f x := by
    rw [hrestrict_tv]
    simp only [T, Finset.sum_product, f]
  have hsq_eq :
      ∑ x ∈ T, (f x) ^ 2 =
        ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
          (capHistOn G l D (k + 1) (isRetained G l) s d z -
            capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3) ^ 2 := by
    rw [hrestrict_sq]
    simp only [T, Finset.sum_product, f, sq_abs]
  have hcs := sq_sum_le_card_mul_sum_sq T f
  rw [← htv_eq, hsq_eq] at hcs
  have hcard : (T.card : ℝ) ≤ 3 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 * (3 : ℝ) ^ (k + 1) := by
    have hS_card : S_ret.card ≤ 3 * (fifthRoot l) ^ 3 := by
      rw [Nat.card_Icc]
      have : 1 ≤ (fifthRoot l) ^ 3 := Nat.one_le_pow 3 (fifthRoot l) (by omega)
      omega
    have hT_card : T.card = S_ret.card * (D * 3 ^ (k + 1)) := by
      simp [T, Finset.card_product, ZMod.card]
    have hle : T.card ≤ 3 * (fifthRoot l) ^ 3 * (D * 3 ^ (k + 1)) := by
      rw [hT_card]
      exact Nat.mul_le_mul_right _ hS_card
    have hR : (T.card : ℝ) ≤ (3 * (fifthRoot l) ^ 3 * (D * 3 ^ (k + 1)) : ℕ) := by
      exact_mod_cast hle
    push_cast at hR
    linarith
  have hsum_nonneg :
      0 ≤ ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
        (capHistOn G l D (k + 1) (isRetained G l) s d z -
          capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3) ^ 2 :=
    Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ =>
      Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
  calc (tritTVOn G l D k (isRetained G l)) ^ 2
      ≤ (T.card : ℝ) *
          ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
            (capHistOn G l D (k + 1) (isRetained G l) s d z -
              capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3) ^ 2 := hcs
    _ ≤ (3 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 * (3 : ℝ) ^ (k + 1)) *
          ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
            (capHistOn G l D (k + 1) (isRetained G l) s d z -
              capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3) ^ 2 :=
        mul_le_mul_of_nonneg_right hcard hsum_nonneg
    _ = 3 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 *
          ((3 : ℝ) ^ (k + 1) *
            ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (k + 1)),
              (capHistOn G l D (k + 1) (isRetained G l) s d z -
                capHistOn G l D k (isRetained G l) s d (zmodThreeProj k z) / 3) ^ 2) := by
        ring
    _ = 3 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 *
          (histEnergy G l D (k + 1) (isRetained G l) - histEnergy G l D k (isRetained G l)) := by
        rw [histEnergy_succ_sub]

/-- **Equation `(8)`**: Quadratic energy bound for the capped trit total variation:
`∑_{k < ⌊6l/5⌋} b_cap(G, l, D, k+1)^2 ≤ (12 D + 5000000) * (fifthRoot l)^4`. -/
theorem tritTV_sq_sum_bound {G l D : ℕ} [NeZero D]
    (hG4 : 4 ≤ G) (hGl : 3 * l < G) (hl : 3125 ≤ l) :
    ∑ k ∈ Finset.range (6 * l / 5), (tritTV G l D k) ^ 2 ≤
      (12 * (D : ℝ) + 5000000) * ((fifthRoot l : ℝ) ^ 4) := by
  set v := 6 * l / 5
  set δ := ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G => ¬ isRetained G l w), capWordProb G l w
  have hG1 : 1 ≤ G := by omega
  have hM5 : 5 ≤ fifthRoot l := le_fifthRoot_of_pow_le (by norm_num; exact hl)
  have hMpos : (0 : ℝ) < (fifthRoot l : ℝ) := by exact_mod_cast (show 0 < fifthRoot l by omega)
  have hδ_nonneg : 0 ≤ δ := Finset.sum_nonneg (fun w _ => capWordProb_nonneg G l w)
  have hδ_le : δ ≤ 98 / Real.sqrt (fifthRoot l : ℝ) := discard_mass_le hG4 hGl hl
  have hδ_sq : δ ^ 2 ≤ 9604 / (fifthRoot l : ℝ) := by
    have h1 : δ ^ 2 ≤ (98 / Real.sqrt (fifthRoot l : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hδ_nonneg hδ_le 2
    rw [div_pow, Real.sq_sqrt hMpos.le] at h1
    linarith
  have hterm : ∀ k ∈ Finset.range v,
      (tritTV G l D k) ^ 2 ≤
        6 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 *
          (histEnergy G l D (k + 1) (isRetained G l) - histEnergy G l D k (isRetained G l)) +
        8 * (9604 / (fifthRoot l : ℝ)) := by
    intro k _
    have htri := tritTV_le_tritTVOn_add_two_discard (G := G) (l := l) (D := D) (k := k)
      (isRetained G l)
    have hsq1 : (tritTV G l D k) ^ 2 ≤
        (tritTVOn G l D k (isRetained G l) + 2 * δ) ^ 2 :=
      pow_le_pow_left₀ (tritTV_nonneg G l D k) htri 2
    have hsq2 : (tritTVOn G l D k (isRetained G l) + 2 * δ) ^ 2 ≤
        2 * (tritTVOn G l D k (isRetained G l)) ^ 2 + 8 * δ ^ 2 := by
      have : 0 ≤ (tritTVOn G l D k (isRetained G l) - 2 * δ) ^ 2 := sq_nonneg _
      linarith
    have hcs := tritTVOn_retained_sq_le (G := G) (l := l) (D := D) (k := k) hGl hl
    linarith
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_range_sub (fun u => histEnergy G l D u (isRetained G l)) v,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hEv : histEnergy G l D v (isRetained G l) ≤ 2 * (fifthRoot l : ℝ) :=
    retEnergy_level_v_le hG1 hGl hl
  have hE0 : 0 ≤ histEnergy G l D 0 (isRetained G l) := histEnergy_nonneg G l D 0 (isRetained G l)
  have hv_le : (v : ℝ) ≤ 64 * (fifthRoot l : ℝ) ^ 5 := by
    have hv1 : v ≤ 2 * l := by omega
    have hl32 := l_le_32_mul_fifthRoot_pow (show 1 ≤ l by omega)
    have : v ≤ 64 * (fifthRoot l) ^ 5 := by omega
    exact_mod_cast this
  have htail : (v : ℝ) * (8 * (9604 / (fifthRoot l : ℝ))) ≤ 5000000 * (fifthRoot l : ℝ) ^ 4 := by
    calc (v : ℝ) * (8 * (9604 / (fifthRoot l : ℝ)))
        ≤ (64 * (fifthRoot l : ℝ) ^ 5) * (8 * (9604 / (fifthRoot l : ℝ))) :=
          mul_le_mul_of_nonneg_right hv_le (by positivity)
      _ = 4917248 * (fifthRoot l : ℝ) ^ 4 := by
          field_simp [hMpos.ne']
          ring
      _ ≤ 5000000 * (fifthRoot l : ℝ) ^ 4 := by nlinarith [pow_nonneg hMpos.le 4]
  have hmain :
      6 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 *
        (histEnergy G l D v (isRetained G l) - histEnergy G l D 0 (isRetained G l)) ≤
      12 * (D : ℝ) * (fifthRoot l : ℝ) ^ 4 := by
    have hdiff : histEnergy G l D v (isRetained G l) - histEnergy G l D 0 (isRetained G l) ≤
        2 * (fifthRoot l : ℝ) := by linarith
    calc 6 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 *
          (histEnergy G l D v (isRetained G l) - histEnergy G l D 0 (isRetained G l))
        ≤ 6 * (D : ℝ) * (fifthRoot l : ℝ) ^ 3 * (2 * (fifthRoot l : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiff (by positivity)
      _ = 12 * (D : ℝ) * (fifthRoot l : ℝ) ^ 4 := by ring
  linarith

end CollatzConjecture.AffineCriterion
