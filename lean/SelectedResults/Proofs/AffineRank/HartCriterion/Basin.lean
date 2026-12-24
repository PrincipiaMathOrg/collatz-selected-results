import Mathlib
import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.Shared.Collatz
import SelectedResults.Proofs.Shared.Shortcut

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionBasin`
-/

namespace CollatzConjecture.AffineCriterion

open Filter Finset Function Real
open scoped Topology

private lemma sq_le_two_pow : ∀ m : ℕ, 4 ≤ m → m ^ 2 ≤ 2 ^ m
  | 0, h => by omega
  | 1, h => by omega
  | 2, h => by omega
  | 3, h => by omega
  | 4, _ => by norm_num
  | m + 1, h => by
    have hm : 4 ≤ m ∨ m = 3 := by omega
    rcases hm with hm | rfl
    · have ih := sq_le_two_pow m hm
      have h2m : 2 * m + 1 ≤ m ^ 2 := by
        have : 4 * m ≤ m * m := Nat.mul_le_mul_right m hm
        nlinarith
      calc (m + 1) ^ 2 = m ^ 2 + (2 * m + 1) := by ring
        _ ≤ m ^ 2 + m ^ 2 := Nat.add_le_add_left h2m _
        _ = 2 * m ^ 2 := by ring
        _ ≤ 2 * 2 ^ m := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (m + 1) := by rw [pow_succ']
    · norm_num

private lemma sum_two_pow_range_le (N : ℕ) :
    ∑ t ∈ Finset.range N, (2 : ℕ) ^ t ≤ 2 ^ N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, pow_succ']
    omega

private lemma sum_inv_sq_succ_le :
    ∀ n : ℕ, 1 ≤ n →
      ∑ k ∈ Finset.range n, (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ^ 2 ≤ 2 - 1 / (n : ℝ)
  | 0, h => by omega
  | 1, _ => by norm_num
  | n + 1, h => by
    by_cases hn0 : n = 0
    · subst hn0; norm_num
    · have hn : 1 ≤ n := by omega
      have ih := sum_inv_sq_succ_le n hn
      rw [Finset.sum_range_succ]
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
      have hn1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
        have hdiff : 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) =
            1 / ((n : ℝ) * ((n + 1 : ℕ) : ℝ)) := by
          field_simp
          push_cast
          ring
        rw [hdiff]
        apply one_div_le_one_div_of_le (by positivity)
        rw [sq]
        have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
        exact mul_le_mul_of_nonneg_right hle hn1_pos.le
      linarith

private lemma summable_one_div_sq : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := by
  rw [← summable_nat_add_iff 1]
  refine summable_of_sum_range_le (c := 2) (fun n => by positivity) (fun n => ?_)
  rcases n with _ | n
  · simp
  · have h := sum_inv_sq_succ_le (n + 1) (by omega)
    have hnonneg : (0 : ℝ) ≤ 1 / ((n + 1 : ℕ) : ℝ) := by positivity
    simpa [Nat.cast_add, Nat.cast_one] using h.trans (by linarith)

private lemma sum_half_pow_gt_eq (k : ℕ) :
    ∀ N : ℕ,
      ∑ i ∈ Finset.range N, (if k < i then (1 / 2 : ℝ) ^ (i - k) else 0) =
        1 - (1 / 2 : ℝ) ^ (N - 1 - k)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, sum_half_pow_gt_eq k N]
    by_cases hlt : k < N
    · rw [ite_eq_left hlt]
      have hsub : N - k = (N - 1 - k) + 1 := by omega
      have hsub2 : N + 1 - 1 - k = (N - 1 - k) + 1 := by omega
      rw [hsub, hsub2, pow_succ]
      ring
    · rw [ite_eq_right hlt]
      have h1 : N - 1 - k = 0 := by omega
      have h2 : N + 1 - 1 - k = 0 := by omega
      rw [h1, h2]
      ring

private lemma summableAdjChanges_of_dyadic_octaves {g : ℕ → Bool}
    (h : Summable (fun k : ℕ =>
      (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) /
        ((2 ^ k : ℕ) : ℝ))) :
    SummableAdjChanges g := by
  let a : ℕ → ℝ := fun k =>
    (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) /
      ((2 ^ k : ℕ) : ℝ)
  have ha_nonneg : ∀ k, 0 ≤ a k := fun k => by positivity
  let b : ℕ → ℝ := fun i => ∑ k ∈ Finset.range i, (1 / 2 : ℝ) ^ (i - k) * a k
  have hb_summable : Summable b := by
    refine summable_of_sum_range_le (c := ∑' k, a k) (fun i => ?_) (fun N => ?_)
    · exact Finset.sum_nonneg (fun k _ => mul_nonneg (by positivity) (ha_nonneg k))
    · have hrewrite :
          ∑ i ∈ Finset.range N, b i =
            ∑ i ∈ Finset.range N, ∑ k ∈ Finset.range N,
              if k < i then (1 / 2 : ℝ) ^ (i - k) * a k else 0 := by
        apply Finset.sum_congr rfl
        intro i hi
        have hiN : i ≤ N := le_of_lt (Finset.mem_range.mp hi)
        dsimp only [b]
        rw [← Finset.sum_filter]
        congr 1
        ext k
        simp only [Finset.mem_range, Finset.mem_filter]
        omega
      rw [hrewrite, Finset.sum_comm]
      calc ∑ k ∈ Finset.range N, ∑ i ∈ Finset.range N,
            (if k < i then (1 / 2 : ℝ) ^ (i - k) * a k else 0)
          = ∑ k ∈ Finset.range N,
              (∑ i ∈ Finset.range N, if k < i then (1 / 2 : ℝ) ^ (i - k) else 0) * a k := by
            apply Finset.sum_congr rfl
            intro k _
            rw [Finset.sum_mul]
            apply Finset.sum_congr rfl
            intro i _
            split_ifs <;> ring
        _ ≤ ∑ k ∈ Finset.range N, a k := by
            apply Finset.sum_le_sum
            intro k _
            rw [sum_half_pow_gt_eq]
            have hle1 : 1 - (1 / 2 : ℝ) ^ (N - 1 - k) ≤ 1 := by
              have : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (N - 1 - k) := by positivity
              linarith
            calc (1 - (1 / 2 : ℝ) ^ (N - 1 - k)) * a k
                ≤ 1 * a k := mul_le_mul_of_nonneg_right hle1 (ha_nonneg k)
              _ = a k := one_mul _
        _ ≤ ∑' k, a k := h.sum_le_tsum (Finset.range N) (fun k _ => ha_nonneg k)
  have hgeom : Summable (fun i : ℕ => (1 / 2 : ℝ) ^ i) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) (hgeom.add hb_summable)
  have hsub :
      (Finset.Icc 1 (2 ^ i)).filter (fun n => g n ≠ g (n + 1)) ⊆
        {2 ^ i} ∪ (Finset.range i).biUnion
          (fun k => (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton,
      Finset.mem_biUnion, Finset.mem_range, Finset.mem_Ico] at hn ⊢
    by_cases heq : n = 2 ^ i
    · left; exact heq
    · right
      have hn_lt : n < 2 ^ i := by omega
      have hn_pos : 0 < n := by omega
      let k := Nat.log 2 n
      have hk_le : 2 ^ k ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
      have hn_lt2 : n < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) n
      have hki : k < i := by
        by_contra hge
        have : 2 ^ i ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      refine ⟨k, hki, ⟨hk_le, ?_⟩, hn.2⟩
      rw [pow_succ'] at hn_lt2
      exact hn_lt2
  have hcard :
      adjChanges g (2 ^ i) ≤
        1 + ∑ k ∈ Finset.range i,
          ((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card := by
    unfold adjChanges
    calc ((Finset.Icc 1 (2 ^ i)).filter (fun n => g n ≠ g (n + 1))).card
        ≤ ({2 ^ i} ∪ (Finset.range i).biUnion
            (fun k => (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter
              (fun x => g x ≠ g (x + 1)))).card := Finset.card_le_card hsub
      _ ≤ ({2 ^ i} : Finset ℕ).card +
            ((Finset.range i).biUnion
              (fun k => (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter
                (fun x => g x ≠ g (x + 1)))).card := Finset.card_union_le _ _
      _ ≤ 1 + ∑ k ∈ Finset.range i,
            ((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card := by
          simp only [Finset.card_singleton]
          exact Nat.add_le_add_left Finset.card_biUnion_le 1
  have h2i_pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  have hcardR :
      (adjChanges g (2 ^ i) : ℝ) ≤
        1 + ∑ k ∈ Finset.range i,
          (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) := by
    exact_mod_cast hcard
  calc (adjChanges g (2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)
      ≤ (1 + ∑ k ∈ Finset.range i,
          (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card : ℝ)) /
          ((2 ^ i : ℕ) : ℝ) := div_le_div_of_nonneg_right hcardR h2i_pos.le
    _ = 1 / ((2 ^ i : ℕ) : ℝ) +
          ∑ k ∈ Finset.range i,
            (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) /
              ((2 ^ i : ℕ) : ℝ) := by
          rw [add_div, Finset.sum_div]
    _ = (1 / 2 : ℝ) ^ i + b i := by
          congr 1
          · rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
          · dsimp only [b, a]
            apply Finset.sum_congr rfl
            intro k hk
            have hki : k ≤ i := le_of_lt (Finset.mem_range.mp hk)
            have hpow : ((2 ^ i : ℕ) : ℝ) = ((2 ^ k : ℕ) : ℝ) * ((2 ^ (i - k) : ℕ) : ℝ) := by
              rw [← Nat.cast_mul, ← pow_add, Nat.add_sub_of_le hki]
            rw [hpow, one_div_pow]
            simp only [Nat.cast_pow, Nat.cast_ofNat]
            field_simp

private lemma discrep_Icc_dyadic_bound {g : ℕ → Bool} {P Q : AffineForm}
    {B X₀ k rJ lo hi : ℕ} {C_D : ℝ} (hCD_nonneg : 0 ≤ C_D)
    (hdiscrep : ∀ Y ≥ X₀, (discrepCount g P Q Y : ℝ) ≤ C_D * (Y : ℝ) / (Real.log (Y : ℝ)) ^ B)
    (hk_pos : 0 < k) (hrJ_le : 2 * rJ ≤ k) (hX0_le : X₀ ≤ k - rJ)
    (hlo_ge : 2 ^ (k - rJ) ≤ lo) (hhi_le : hi ≤ 2 ^ (k + rJ)) :
    (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ) ≤
      2 * C_D / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B) *
        ((2 ^ rJ : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcover :
      (Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n)) ⊆
        (Finset.Icc (k - rJ) (k + rJ)).biUnion
          (fun t => (Finset.Ico (2 ^ t) (2 * 2 ^ t)).filter
            (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_Ico] at hn ⊢
    have hn_ge : 2 ^ (k - rJ) ≤ n := hlo_ge.trans hn.1.1
    have hn_le : n ≤ 2 ^ (k + rJ) := hn.1.2.trans hhi_le
    have hn_pos : 0 < n := lt_of_lt_of_le (by positivity) hn_ge
    let t := Nat.log 2 n
    have ht_ge : k - rJ ≤ t := Nat.le_log_of_pow_le (by decide) hn_ge
    have ht_pow : 2 ^ t ≤ n := Nat.pow_log_le_self 2 hn_pos.ne'
    have ht_lt : n < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by decide) n
    have ht_le : t ≤ k + rJ := by
      have : 2 ^ t ≤ 2 ^ (k + rJ) := ht_pow.trans hn_le
      exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp this
    refine ⟨t, ⟨ht_ge, ht_le⟩, ⟨ht_pow, ?_⟩, hn.2⟩
    rw [pow_succ'] at ht_lt
    exact ht_lt
  have hdiscrep_sum :
      (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ) ≤
        ∑ t ∈ Finset.Icc (k - rJ) (k + rJ), (discrepCount g P Q (2 ^ t) : ℝ) := by
    have hnat :
        ((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card ≤
          ∑ t ∈ Finset.Icc (k - rJ) (k + rJ), discrepCount g P Q (2 ^ t) :=
      (Finset.card_le_card hcover).trans Finset.card_biUnion_le
    exact_mod_cast hnat
  have hterm : ∀ t ∈ Finset.Icc (k - rJ) (k + rJ),
      (discrepCount g P Q (2 ^ t) : ℝ) ≤
        (C_D / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B)) * ((2 ^ t : ℕ) : ℝ) := by
    intro t ht
    have ht_ge : k - rJ ≤ t := (Finset.mem_Icc.mp ht).1
    have h2t_ge : X₀ ≤ 2 ^ t :=
      (Nat.lt_two_pow_self (n := X₀)).le.trans
        (Nat.pow_le_pow_right (by norm_num) (hX0_le.trans ht_ge))
    have hdt := hdiscrep (2 ^ t) h2t_ge
    have hlog_ge : (Real.log 2 / 2) * (k : ℝ) ≤ Real.log ((2 ^ t : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have h2t : (k : ℝ) ≤ 2 * (t : ℝ) := by exact_mod_cast (show k ≤ 2 * t by omega)
      nlinarith
    have hlog_pow :
        (Real.log 2 / 2) ^ B * (k : ℝ) ^ B ≤ (Real.log ((2 ^ t : ℕ) : ℝ)) ^ B := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) hlog_ge B
    have hdenom_pos : 0 < (Real.log 2 / 2) ^ B * (k : ℝ) ^ B := by positivity
    calc (discrepCount g P Q (2 ^ t) : ℝ)
        ≤ C_D * ((2 ^ t : ℕ) : ℝ) / (Real.log ((2 ^ t : ℕ) : ℝ)) ^ B := hdt
      _ ≤ C_D * ((2 ^ t : ℕ) : ℝ) / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B) :=
          div_le_div_of_nonneg_left (by positivity) hdenom_pos hlog_pow
      _ = (C_D / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B)) * ((2 ^ t : ℕ) : ℝ) := by ring
  have hpow_sum :
      ∑ t ∈ Finset.Icc (k - rJ) (k + rJ), ((2 ^ t : ℕ) : ℝ) ≤
        2 * ((2 ^ rJ : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by
    have hsub_rng : Finset.Icc (k - rJ) (k + rJ) ⊆ Finset.range (k + rJ + 1) := by
      intro t ht
      simp only [Finset.mem_Icc, Finset.mem_range] at ht ⊢
      omega
    have hnat : ∑ t ∈ Finset.Icc (k - rJ) (k + rJ), 2 ^ t ≤ 2 ^ (k + rJ + 1) :=
      (Finset.sum_le_sum_of_subset hsub_rng).trans (sum_two_pow_range_le _)
    have hnat2 : 2 ^ (k + rJ + 1) = 2 * 2 ^ rJ * 2 ^ k := by
      rw [pow_succ', pow_add]; ring
    rw [hnat2] at hnat
    exact_mod_cast hnat
  calc (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ)
      ≤ ∑ t ∈ Finset.Icc (k - rJ) (k + rJ), (discrepCount g P Q (2 ^ t) : ℝ) := hdiscrep_sum
    _ ≤ ∑ t ∈ Finset.Icc (k - rJ) (k + rJ),
          (C_D / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B)) * ((2 ^ t : ℕ) : ℝ) :=
        Finset.sum_le_sum hterm
    _ = (C_D / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B)) *
          ∑ t ∈ Finset.Icc (k - rJ) (k + rJ), ((2 ^ t : ℕ) : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (C_D / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B)) *
          (2 * ((2 ^ rJ : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hpow_sum (by positivity)
    _ = 2 * C_D / ((Real.log 2 / 2) ^ B * (k : ℝ) ^ B) *
          ((2 ^ rJ : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ) := by ring

private lemma octave_adj_bound_of_steering {P Q : AffineForm} (hs : SteeringGuarantee P Q)
    {g : ℕ → Bool} {D₀ c r K d A m₀ X₀ k : ℕ} {C_D : ℝ}
    (hD₀ : FinDefect g D₀)
    (hc_pos : 1 ≤ c) (hc_lt : hs.η ^ c < 1 / 4)
    (hCmap_le : hs.C_map ≤ (2 : ℝ) ^ r)
    (hK_eq : K = 2 * hs.M₀ * 2 ^ hs.L₁ * 2 ^ r)
    (hK_le_2d : K ≤ 2 ^ d)
    (hCD_nonneg : 0 ≤ C_D)
    (hdiscrep : ∀ Y ≥ X₀, (discrepCount g P Q Y : ℝ) ≤ C_D * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (d * c + 2))
    (h4rc_le_A : 4 * r * c ≤ A) (hdc_le_A : d * c ≤ A)
    (hm₀_4 : 4 ≤ m₀) (hm₀_2A : 2 * A ≤ m₀)
    (hk_ge_pow : 2 ^ m₀ ≤ k) (hk_ge_D0 : 2 * (D₀ + 1) + 4 ≤ k) (hk_ge_X0 : 2 * X₀ + 4 ≤ k) :
    (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) /
      ((2 ^ k : ℕ) : ℝ) ≤
      (2 * hs.C_surv + 4 * C_D * (2 : ℝ) ^ (d * c) / (Real.log 2 / 2) ^ (d * c + 2)) /
        (k : ℝ) ^ 2 := by
  have hk_pos : 0 < k := by omega
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let m : ℕ := Nat.log 2 k
  have hm_ge : m₀ ≤ m := Nat.le_log_of_pow_le (by decide) hk_ge_pow
  have hm_ge4 : 4 ≤ m := hm₀_4.trans hm_ge
  have hm_ge2A : 2 * A ≤ m := hm₀_2A.trans hm_ge
  have hm_pow_le : 2 ^ m ≤ k := Nat.pow_log_le_self 2 hk_pos.ne'
  have hk_lt_pow : k < 2 ^ (m + 1) := Nat.lt_pow_succ_log_self (by decide) k
  have hAm_le_k : A * (m + 1) ≤ k := by
    have h1 : A * (m + 1) ≤ (2 * A) * m := by nlinarith
    have h2 : (2 * A) * m ≤ m ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right m hm_ge2A
    have h3 : m ^ 2 ≤ 2 ^ m := sq_le_two_pow m hm_ge4
    exact h1.trans (h2.trans (h3.trans hm_pow_le))
  let J : ℕ := c * (m + 1)
  have hJ_pos : 1 ≤ J := Nat.mul_pos hc_pos (Nat.succ_pos m)
  have h4rJ_le : 4 * r * J ≤ k := by
    calc 4 * r * J = (4 * r * c) * (m + 1) := by dsimp [J]; ring
      _ ≤ A * (m + 1) := Nat.mul_le_mul_right _ h4rc_le_A
      _ ≤ k := hAm_le_k
  have hdJ_le : d * J ≤ k := by
    calc d * J = (d * c) * (m + 1) := by dsimp [J]; ring
      _ ≤ A * (m + 1) := Nat.mul_le_mul_right _ hdc_le_A
      _ ≤ k := hAm_le_k
  have h2rJ_le : 2 * r * J ≤ k / 2 := by
    have : 2 * (2 * r * J) = 4 * r * J := by ring
    omega
  have hrJ_le : r * J ≤ k / 2 := by
    have : 4 * (r * J) = 4 * r * J := by ring
    omega
  have hD0_le_sub : D₀ + 1 ≤ k - 2 * r * J := by omega
  have hX0_le_sub : X₀ ≤ k - r * J := by omega
  have hXcond : ((D₀ + 1 : ℕ) : ℝ) * hs.C_map ^ (2 * J) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have hC2J : hs.C_map ^ (2 * J) ≤ ((2 ^ (2 * r * J) : ℕ) : ℝ) := by
      calc hs.C_map ^ (2 * J)
          ≤ ((2 : ℝ) ^ r) ^ (2 * J) := pow_le_pow_left₀ (by linarith [hs.hC_map]) hCmap_le _
        _ = (2 : ℝ) ^ (r * (2 * J)) := by rw [← pow_mul]
        _ = ((2 ^ (2 * r * J) : ℕ) : ℝ) := by
            rw [Nat.cast_pow, Nat.cast_ofNat]
            congr 1; ring
    have hDpow : (D₀ + 1) * 2 ^ (2 * r * J) ≤ 2 ^ k := by
      have h1 : D₀ + 1 ≤ 2 ^ (k - 2 * r * J) :=
        (Nat.lt_two_pow_self (n := D₀ + 1)).le.trans
          (Nat.pow_le_pow_right (by norm_num) hD0_le_sub)
      calc (D₀ + 1) * 2 ^ (2 * r * J)
          ≤ 2 ^ (k - 2 * r * J) * 2 ^ (2 * r * J) := Nat.mul_le_mul_right _ h1
        _ = 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
    calc ((D₀ + 1 : ℕ) : ℝ) * hs.C_map ^ (2 * J)
        ≤ ((D₀ + 1 : ℕ) : ℝ) * ((2 ^ (2 * r * J) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hC2J (by positivity)
      _ = (((D₀ + 1) * 2 ^ (2 * r * J) : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast hDpow
  have hadj := hs.adj_bound hD₀ J hJ_pos (2 ^ k) hXcond
  dsimp only at hadj
  let H : ℕ := hs.M₀ ^ J * 2 ^ (hs.L₁ * J)
  let lo : ℕ := Nat.floor (((2 ^ k : ℕ) : ℝ) / hs.C_map ^ J)
  let hi : ℕ := Nat.ceil (((2 ^ k : ℕ) : ℝ) * hs.C_map ^ J)
  have hH_le_2k : (H : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by
    have hM_le_K : hs.M₀ * 2 ^ hs.L₁ ≤ K := by
      rw [hK_eq]
      have h2r : 1 ≤ 2 ^ r := Nat.one_le_pow _ _ (by omega)
      calc hs.M₀ * 2 ^ hs.L₁
          ≤ 2 * hs.M₀ * 2 ^ hs.L₁ := by
            have : hs.M₀ ≤ 2 * hs.M₀ := by omega
            exact Nat.mul_le_mul_right _ this
        _ = 2 * hs.M₀ * 2 ^ hs.L₁ * 1 := (Nat.mul_one _).symm
        _ ≤ 2 * hs.M₀ * 2 ^ hs.L₁ * 2 ^ r := Nat.mul_le_mul_left _ h2r
    have hH_nat : H ≤ 2 ^ k := by
      calc H = (hs.M₀ * 2 ^ hs.L₁) ^ J := by rw [mul_pow, ← pow_mul]
        _ ≤ K ^ J := Nat.pow_le_pow_left hM_le_K J
        _ ≤ (2 ^ d) ^ J := Nat.pow_le_pow_left hK_le_2d J
        _ = 2 ^ (d * J) := by rw [← pow_mul]
        _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hdJ_le
    exact_mod_cast hH_nat
  have hetaJ : hs.η ^ J ≤ 1 / (k : ℝ) ^ 2 := by
    have h1 : hs.η ^ J ≤ (1 / 4 : ℝ) ^ (m + 1) := by
      dsimp [J]
      rw [pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hs.hη_pos.le c) hc_lt.le (m + 1)
    have h2 : (1 / 4 : ℝ) ^ (m + 1) = 1 / ((2 : ℝ) ^ (m + 1)) ^ 2 := by
      rw [one_div_pow, ← pow_mul, mul_comm, pow_mul]
      norm_num
    have h3 : (k : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (m + 1)) ^ 2 := by
      have hk_le : (k : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by exact_mod_cast hk_lt_pow.le
      exact pow_le_pow_left₀ (by positivity) hk_le 2
    rw [h2] at h1
    exact h1.trans (one_div_le_one_div_of_le (by positivity) h3)
  have hterm1 :
      hs.C_surv * hs.η ^ J * (((2 ^ k : ℕ) : ℝ) + (H : ℝ)) ≤
        2 * hs.C_surv / (k : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) := by
    have hsum : ((2 ^ k : ℕ) : ℝ) + (H : ℝ) ≤ 2 * ((2 ^ k : ℕ) : ℝ) := by linarith
    calc hs.C_surv * hs.η ^ J * (((2 ^ k : ℕ) : ℝ) + (H : ℝ))
        ≤ hs.C_surv * (1 / (k : ℝ) ^ 2) * (2 * ((2 ^ k : ℕ) : ℝ)) := by
          apply mul_le_mul
          · exact mul_le_mul_of_nonneg_left hetaJ hs.hC_surv
          · exact hsum
          · positivity
          · exact mul_nonneg hs.hC_surv (by positivity)
      _ = 2 * hs.C_surv / (k : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) := by ring
  have hCmapJ_pos : 0 < hs.C_map ^ J := pow_pos (by linarith [hs.hC_map]) J
  have hCmapJ_le : hs.C_map ^ J ≤ ((2 ^ (r * J) : ℕ) : ℝ) := by
    calc hs.C_map ^ J
        ≤ ((2 : ℝ) ^ r) ^ J := pow_le_pow_left₀ (by linarith [hs.hC_map]) hCmap_le J
      _ = ((2 ^ (r * J) : ℕ) : ℝ) := by rw [← pow_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hlo_ge : 2 ^ (k - r * J) ≤ lo := by
    apply Nat.le_floor
    rw [le_div_iff₀ hCmapJ_pos]
    calc ((2 ^ (k - r * J) : ℕ) : ℝ) * hs.C_map ^ J
        ≤ ((2 ^ (k - r * J) : ℕ) : ℝ) * ((2 ^ (r * J) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hCmapJ_le (by positivity)
      _ = ((2 ^ k : ℕ) : ℝ) := by
          rw [← Nat.cast_mul, ← pow_add, Nat.sub_add_cancel (by omega)]
  have hhi_le : hi ≤ 2 ^ (k + r * J) := by
    rw [Nat.ceil_le]
    calc ((2 ^ k : ℕ) : ℝ) * hs.C_map ^ J
        ≤ ((2 ^ k : ℕ) : ℝ) * ((2 ^ (r * J) : ℕ) : ℝ) :=
          mul_le_mul_of_nonneg_left hCmapJ_le (by positivity)
      _ = ((2 ^ (k + r * J) : ℕ) : ℝ) := by rw [← Nat.cast_mul, ← pow_add]
  have hdiscrep_Icc :=
    discrep_Icc_dyadic_bound hCD_nonneg hdiscrep hk_pos (by omega) hX0_le_sub hlo_ge hhi_le
  have hcoeff_KJ :
      (2 * (J : ℝ) * (H : ℝ)) * ((2 ^ (r * J) : ℕ) : ℝ) ≤
        2 * (2 : ℝ) ^ (d * c) * (k : ℝ) ^ (d * c) := by
    have hJ_le : J ≤ 2 ^ J := (Nat.lt_two_pow_self (n := J)).le
    have hnat1 : 2 * J * H * 2 ^ (r * J) ≤ 2 * K ^ J := by
      have hprod : 2 ^ J * H * 2 ^ (r * J) = K ^ J := by
        rw [hK_eq]
        dsimp [H]
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
        ring
      calc 2 * J * H * 2 ^ (r * J)
          ≤ 2 * 2 ^ J * H * 2 ^ (r * J) := by
            have := Nat.mul_le_mul_left 2 hJ_le
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ this)
        _ = 2 * (2 ^ J * H * 2 ^ (r * J)) := by ring
        _ = 2 * K ^ J := by rw [hprod]
    have hnat2 : K ^ J ≤ 2 ^ (d * c) * k ^ (d * c) := by
      calc K ^ J ≤ (2 ^ d) ^ J := Nat.pow_le_pow_left hK_le_2d J
        _ = 2 ^ (d * (c * (m + 1))) := by dsimp [J]; rw [← pow_mul]
        _ = 2 ^ (d * c) * (2 ^ m) ^ (d * c) := by
            rw [← pow_mul, ← pow_add]
            congr 1; ring
        _ ≤ 2 ^ (d * c) * k ^ (d * c) :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm_pow_le _)
    have hnat : 2 * J * H * 2 ^ (r * J) ≤ 2 * (2 ^ (d * c) * k ^ (d * c)) :=
      hnat1.trans (Nat.mul_le_mul_left 2 hnat2)
    have hcast :
        ((2 * J * H * 2 ^ (r * J) : ℕ) : ℝ) ≤
          ((2 * (2 ^ (d * c) * k ^ (d * c)) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [Nat.cast_pow, Nat.cast_ofNat]
    linarith
  have hterm2 :
      (2 * (J : ℝ) * (H : ℝ)) *
          (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ) ≤
        4 * C_D * (2 : ℝ) ^ (d * c) / (Real.log 2 / 2) ^ (d * c + 2) / (k : ℝ) ^ 2 *
          ((2 ^ k : ℕ) : ℝ) := by
    have hk_ne : (k : ℝ) ≠ 0 := by exact_mod_cast hk_pos.ne'
    calc (2 * (J : ℝ) * (H : ℝ)) *
            (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ)
        ≤ (2 * (J : ℝ) * (H : ℝ)) *
            (2 * C_D / ((Real.log 2 / 2) ^ (d * c + 2) * (k : ℝ) ^ (d * c + 2)) *
              ((2 ^ (r * J) : ℕ) : ℝ) * ((2 ^ k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiscrep_Icc (by positivity)
      _ = ((2 * (J : ℝ) * (H : ℝ)) * ((2 ^ (r * J) : ℕ) : ℝ)) *
            (2 * C_D / ((Real.log 2 / 2) ^ (d * c + 2) * (k : ℝ) ^ (d * c + 2)) *
              ((2 ^ k : ℕ) : ℝ)) := by ring
      _ ≤ (2 * (2 : ℝ) ^ (d * c) * (k : ℝ) ^ (d * c)) *
            (2 * C_D / ((Real.log 2 / 2) ^ (d * c + 2) * (k : ℝ) ^ (d * c + 2)) *
              ((2 ^ k : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right hcoeff_KJ (by positivity)
      _ = 4 * C_D * (2 : ℝ) ^ (d * c) / (Real.log 2 / 2) ^ (d * c + 2) / (k : ℝ) ^ 2 *
            ((2 ^ k : ℕ) : ℝ) := by
          rw [pow_add (k : ℝ) (d * c) 2]
          have hlogB_ne : (Real.log 2 / 2) ^ (d * c + 2) ≠ 0 := by positivity
          have hkdc_ne : (k : ℝ) ^ (d * c) ≠ 0 := pow_ne_zero _ hk_ne
          field_simp
          ring
  have h2k_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
  rw [div_le_iff₀ h2k_pos]
  calc (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun x => g x ≠ g (x + 1))).card : ℝ)
      ≤ 2 * hs.C_surv / (k : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) +
        4 * C_D * (2 : ℝ) ^ (d * c) / (Real.log 2 / 2) ^ (d * c + 2) / (k : ℝ) ^ 2 *
          ((2 ^ k : ℕ) : ℝ) := hadj.trans (add_le_add hterm1 hterm2)
    _ = (2 * hs.C_surv + 4 * C_D * (2 : ℝ) ^ (d * c) / (Real.log 2 / 2) ^ (d * c + 2)) /
          (k : ℝ) ^ 2 * ((2 ^ k : ℕ) : ℝ) := by ring

/-- Part I §4: Given a steering guarantee for `(P, Q)`, there is an exponent `B` depending only
on `hs` such that any finitely-defective binary label `g` for which both orientations of `(P, Q)`
are rare at exponent `B` has summable adjacent-change densities. -/
theorem exists_exponent_summable_adj
    {P Q : AffineForm} (hs : SteeringGuarantee P Q) :
    ∃ B : ℕ, ∀ {g : ℕ → Bool}, HasFinDefects g →
      RareOrient g P Q true false B →
      RareOrient g P Q false true B →
      SummableAdjChanges g := by
  obtain ⟨c, hc_lt⟩ := exists_pow_lt_of_lt_one (by norm_num : (0 : ℝ) < 1 / 4) hs.hη_lt
  have hc_pos : 1 ≤ c := by
    by_contra h0
    have hc0 : c = 0 := by omega
    rw [hc0, pow_zero] at hc_lt
    norm_num at hc_lt
  obtain ⟨r, _hr_pos, hCmap_le⟩ : ∃ r : ℕ, 1 ≤ r ∧ hs.C_map ≤ (2 : ℝ) ^ r := by
    refine ⟨max 1 (Nat.ceil hs.C_map), le_max_left _ _, ?_⟩
    have h1 : hs.C_map ≤ ((max 1 (Nat.ceil hs.C_map) : ℕ) : ℝ) :=
      (Nat.le_ceil hs.C_map).trans (by exact_mod_cast le_max_right 1 (Nat.ceil hs.C_map))
    have h2 : ((max 1 (Nat.ceil hs.C_map) : ℕ) : ℝ) ≤ ((2 ^ max 1 (Nat.ceil hs.C_map) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.lt_two_pow_self (n := max 1 (Nat.ceil hs.C_map))).le
    simpa using h1.trans h2
  obtain ⟨K, hK_eq⟩ : ∃ K : ℕ, K = 2 * hs.M₀ * 2 ^ hs.L₁ * 2 ^ r := ⟨_, rfl⟩
  obtain ⟨d, hK_le_2d⟩ : ∃ d : ℕ, K ≤ 2 ^ d :=
    ⟨Nat.log 2 K + 1, (Nat.lt_pow_succ_log_self (by decide) K).le⟩
  refine ⟨d * c + 2, ?_⟩
  intro g hdef hr1 hr2
  obtain ⟨D₀, hD₀⟩ := hdef
  obtain ⟨C₁, hC₁, X₁, _hX₁, hbound₁⟩ := hr1
  obtain ⟨C₂, hC₂, X₂, _hX₂, hbound₂⟩ := hr2
  let C_D : ℝ := C₁ + C₂
  have hCD_nonneg : 0 ≤ C_D := add_nonneg hC₁ hC₂
  let X₀ : ℕ := max X₁ X₂
  have hdiscrep : ∀ Y ≥ X₀,
      (discrepCount g P Q Y : ℝ) ≤ C_D * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (d * c + 2) := by
    intro Y hY
    rw [discrepCount_eq_add, Nat.cast_add]
    have h1 := hbound₁ Y ((le_max_left X₁ X₂).trans hY)
    have h2 := hbound₂ Y ((le_max_right X₁ X₂).trans hY)
    calc (orientCount g P Q true false Y : ℝ) + (orientCount g P Q false true Y : ℝ)
        ≤ C₁ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (d * c + 2) +
          C₂ * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (d * c + 2) := add_le_add h1 h2
      _ = C_D * (Y : ℝ) / (Real.log (Y : ℝ)) ^ (d * c + 2) := by dsimp [C_D]; ring
  obtain ⟨A, h4rc_le_A, hdc_le_A⟩ : ∃ A : ℕ, 4 * r * c ≤ A ∧ d * c ≤ A :=
    ⟨max (4 * r * c) (d * c) + 1,
      le_trans (le_max_left _ _) (Nat.le_succ _),
      le_trans (le_max_right _ _) (Nat.le_succ _)⟩
  obtain ⟨m₀, hm₀_4, hm₀_2A⟩ : ∃ m₀ : ℕ, 4 ≤ m₀ ∧ 2 * A ≤ m₀ :=
    ⟨max 4 (2 * A), le_max_left _ _, le_max_right _ _⟩
  obtain ⟨k₀, hk₀_pow, hk₀_D0, hk₀_X0⟩ :
      ∃ k₀ : ℕ, 2 ^ m₀ ≤ k₀ ∧ 2 * (D₀ + 1) + 4 ≤ k₀ ∧ 2 * X₀ + 4 ≤ k₀ :=
    ⟨max (2 ^ m₀) (2 * max (D₀ + 1) X₀ + 4), le_max_left _ _,
      by have := le_max_left (D₀ + 1) X₀; have := le_max_right (2 ^ m₀) (2 * max (D₀ + 1) X₀ + 4); omega,
      by have := le_max_right (D₀ + 1) X₀; have := le_max_right (2 ^ m₀) (2 * max (D₀ + 1) X₀ + 4); omega⟩
  let Cstar : ℝ := 2 * hs.C_surv + 4 * C_D * (2 : ℝ) ^ (d * c) / (Real.log 2 / 2) ^ (d * c + 2)
  apply summableAdjChanges_of_dyadic_octaves
  rw [← summable_nat_add_iff k₀]
  have hsum_rhs : Summable (fun n : ℕ => Cstar / ((n + k₀ : ℕ) : ℝ) ^ 2) := by
    have hshift : Summable (fun n : ℕ => (1 : ℝ) / ((n + k₀ : ℕ) : ℝ) ^ 2) :=
      (summable_nat_add_iff (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) k₀).mpr summable_one_div_sq
    have hmul := hshift.mul_left Cstar
    simp_rw [mul_one_div] at hmul
    exact hmul
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hsum_rhs
  exact octave_adj_bound_of_steering hs hD₀ hc_pos hc_lt hCmap_le hK_eq hK_le_2d
    hCD_nonneg hdiscrep h4rc_le_A hdc_le_A hm₀_4 hm₀_2A
    (hk₀_pow.trans (Nat.le_add_left k₀ n))
    (hk₀_D0.trans (Nat.le_add_left k₀ n))
    (hk₀_X0.trans (Nat.le_add_left k₀ n))

private def hVal (g : ℕ → Bool) (n : ℕ) : ℝ :=
  if g n then 1 else 0

private def Hcount (g : ℕ → Bool) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun m => g m = true)).card

private lemma Hcount_cast_eq_sum (g : ℕ → Bool) (N : ℕ) :
    (Hcount g N : ℝ) = ∑ m ∈ Finset.Icc 1 N, hVal g m := by
  unfold Hcount hVal
  rw [Finset.sum_boole]

private lemma Hcount_eq_range_true (g : ℕ → Bool) (N : ℕ) :
    Hcount g N = ((Finset.range N).filter (fun i => g (i + 1) = true)).card := by
  induction N with
  | zero => simp [Hcount]
  | succ N ih =>
    unfold Hcount at ih ⊢
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    rw [Finset.range_add_one, Finset.filter_insert, hIcc, Finset.filter_insert]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Finset.card_insert_of_notMem (by simp), ih]
    · exact ih

private lemma Hcount_zero (g : ℕ → Bool) : Hcount g 0 = 0 := by
  simp [Hcount]

private lemma Hcount_mono (g : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    Hcount g a ≤ Hcount g b := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans hab⟩, hm.2⟩

private lemma Hcount_le_self (g : ℕ → Bool) (N : ℕ) : Hcount g N ≤ N := by
  calc Hcount g N ≤ (Finset.Icc 1 N).card := Finset.card_filter_le _ _
    _ = N := by simp

private lemma sum_Icc_one_eq_range (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 N, f m = ∑ n ∈ Finset.range N, f (n + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc : Finset.Icc 1 (N + 1) = insert (N + 1) (Finset.Icc 1 N) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_range_succ, ih, add_comm]

private lemma sum_Icc_one_two_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (2 * N), f m = ∑ n ∈ Finset.range N, (f (2 * n + 1) + f (2 * n + 2)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc1 : Finset.Icc 1 (2 * (N + 1)) = insert (2 * N + 2) (Finset.Icc 1 (2 * N + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (2 * N + 1) = insert (2 * N + 1) (Finset.Icc 1 (2 * N)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp), hIcc2, Finset.sum_insert (by simp),
      ih, Finset.sum_range_succ]
    ring

private lemma sum_Icc_one_three_mul (f : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.Icc 1 (3 * N), f m =
      ∑ n ∈ Finset.range N, (f (3 * n + 1) + f (3 * n + 2) + f (3 * n + 3)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have hIcc1 : Finset.Icc 1 (3 * (N + 1)) = insert (3 * N + 3) (Finset.Icc 1 (3 * N + 2)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc2 : Finset.Icc 1 (3 * N + 2) = insert (3 * N + 2) (Finset.Icc 1 (3 * N + 1)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hIcc3 : Finset.Icc 1 (3 * N + 1) = insert (3 * N + 1) (Finset.Icc 1 (3 * N)) := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc1, Finset.sum_insert (by simp),
      hIcc2, Finset.sum_insert (by simp),
      hIcc3, Finset.sum_insert (by simp),
      ih, Finset.sum_range_succ]
    ring

private lemma abs_hVal_sub_eq (g : ℕ → Bool) (a b : ℕ) :
    |hVal g a - hVal g b| = if g a ≠ g b then 1 else 0 := by
  unfold hVal
  cases g a <;> cases g b <;> norm_num

private lemma abs_hVal_sub_le_one (g : ℕ → Bool) (a b : ℕ) :
    |hVal g a - hVal g b| ≤ 1 := by
  rw [abs_hVal_sub_eq]
  split_ifs <;> norm_num

private lemma sum_abs_diff_le_adjChanges (g : ℕ → Bool) {N M : ℕ} {f : ℕ → ℕ}
    (hinj : Function.Injective f)
    (hmem : ∀ n ∈ Finset.range N, 1 ≤ f n ∧ f n ≤ M) :
    ∑ n ∈ Finset.range N, |hVal g (f n) - hVal g (f n + 1)| ≤ (adjChanges g M : ℝ) := by
  have hsum :
      ∑ n ∈ Finset.range N, |hVal g (f n) - hVal g (f n + 1)| =
        (((Finset.range N).filter (fun n => g (f n) ≠ g (f n + 1))).card : ℝ) := by
    simp_rw [abs_hVal_sub_eq]
    rw [Finset.sum_boole]
  rw [hsum]
  unfold adjChanges
  have hsub :
      ((Finset.range N).filter (fun n => g (f n) ≠ g (f n + 1))).image f ⊆
        (Finset.Icc 1 M).filter (fun m => g m ≠ g (m + 1)) := by
    intro m hm
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hnr, hne⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hmem n hnr), hne⟩
  have hcard :=
    (Finset.card_image_of_injective _ hinj).symm.trans_le (Finset.card_le_card hsub)
  exact_mod_cast hcard

private lemma adjChanges_mono (g : ℕ → Bool) {M₁ M₂ : ℕ} (h : M₁ ≤ M₂) :
    adjChanges g M₁ ≤ adjChanges g M₂ := by
  apply Finset.card_le_card
  intro m hm
  simp only [Finset.mem_filter, Finset.mem_Icc] at hm ⊢
  exact ⟨⟨hm.1.1, hm.1.2.trans h⟩, hm.2⟩

private lemma FinDefect.eq_two_mul {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) {n : ℕ}
    (hn : D₀ ≤ 2 * n) : g (2 * n) = g n := by
  have hstep : shortcutStep (2 * n) = n := by
    unfold shortcutStep
    rw [ite_eq_left (even_two_mul n)]
    omega
  rw [← h (2 * n) hn, hstep]

private lemma FinDefect.eq_three_mul_add_two {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) {n : ℕ}
    (hn : D₀ ≤ 2 * n + 1) : g (3 * n + 2) = g (2 * n + 1) := by
  have hodd : ¬Even (2 * n + 1) := by rw [Nat.even_iff]; omega
  have hstep : shortcutStep (2 * n + 1) = 3 * n + 2 := by
    unfold shortcutStep
    rw [ite_eq_right hodd]
    omega
  rw [← h (2 * n + 1) hn, hstep]

private lemma sum_abs_tail_zero_le {N D₀ : ℕ} {f : ℕ → ℝ}
    (hbound : ∀ n, |f n| ≤ 1) (hzero : ∀ n ≥ D₀, f n = 0) :
    ∑ n ∈ Finset.range N, |f n| ≤ (D₀ : ℝ) := by
  calc ∑ n ∈ Finset.range N, |f n|
      = ∑ n ∈ (Finset.range N).filter (fun n => n < D₀), |f n| := by
        symm
        apply Finset.sum_subset (Finset.filter_subset _ _)
        intro n hn hnot
        have hge : D₀ ≤ n := by
          simp only [Finset.mem_filter, not_and, not_lt] at hnot
          exact hnot hn
        rw [hzero n hge, abs_zero]
    _ ≤ ∑ _n ∈ (Finset.range N).filter (fun n => n < D₀), (1 : ℝ) :=
        Finset.sum_le_sum (fun n _ => hbound n)
    _ = (((Finset.range N).filter (fun n => n < D₀)).card : ℝ) := by simp
    _ ≤ (D₀ : ℝ) := by
        have hsub : (Finset.range N).filter (fun n => n < D₀) ⊆ Finset.range D₀ := by
          intro n hn
          exact Finset.mem_range.mpr (Finset.mem_filter.mp hn).2
        have hcard : ((Finset.range N).filter (fun n => n < D₀)).card ≤ D₀ :=
          (Finset.card_le_card hsub).trans (by simp)
        exact_mod_cast hcard

private lemma abs_Hcount_two_mul_sub {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) (N : ℕ) :
    |(Hcount g (2 * N) : ℝ) - 2 * (Hcount g N : ℝ)| ≤
      (adjChanges g (2 * N) : ℝ) + 2 * (D₀ : ℝ) := by
  rw [Hcount_cast_eq_sum, Hcount_cast_eq_sum, sum_Icc_one_two_mul, sum_Icc_one_eq_range,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hid : ∀ n : ℕ,
      (hVal g (2 * n + 1) + hVal g (2 * n + 2)) - 2 * hVal g (n + 1) =
        (hVal g (2 * n + 1) - hVal g (2 * n + 2)) + 2 * (hVal g (2 * n + 2) - hVal g (n + 1)) := by
    intro n; ring
  simp_rw [hid]
  calc |∑ n ∈ Finset.range N,
          ((hVal g (2 * n + 1) - hVal g (2 * n + 2)) +
            2 * (hVal g (2 * n + 2) - hVal g (n + 1)))|
      ≤ ∑ n ∈ Finset.range N,
          |(hVal g (2 * n + 1) - hVal g (2 * n + 2)) +
            2 * (hVal g (2 * n + 2) - hVal g (n + 1))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N,
          (|hVal g (2 * n + 1) - hVal g (2 * n + 2)| +
            2 * |hVal g (2 * n + 2) - hVal g (n + 1)|) := by
        apply Finset.sum_le_sum
        intro n _
        calc |(hVal g (2 * n + 1) - hVal g (2 * n + 2)) +
                2 * (hVal g (2 * n + 2) - hVal g (n + 1))|
            ≤ |hVal g (2 * n + 1) - hVal g (2 * n + 2)| +
                |2 * (hVal g (2 * n + 2) - hVal g (n + 1))| := abs_add_le _ _
          _ = |hVal g (2 * n + 1) - hVal g (2 * n + 2)| +
                2 * |hVal g (2 * n + 2) - hVal g (n + 1)| := by
                rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    _ = (∑ n ∈ Finset.range N, |hVal g (2 * n + 1) - hVal g (2 * n + 2)|) +
          2 * ∑ n ∈ Finset.range N, |hVal g (2 * n + 2) - hVal g (n + 1)| := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ (adjChanges g (2 * N) : ℝ) + 2 * (D₀ : ℝ) := by
        apply add_le_add
        · exact sum_abs_diff_le_adjChanges g (f := fun n => 2 * n + 1)
            (fun a b hab => by dsimp only at hab; omega)
            (fun n hn => by rw [Finset.mem_range] at hn; omega)
        · apply mul_le_mul_of_nonneg_left _ (by norm_num)
          refine sum_abs_tail_zero_le (fun n => abs_hVal_sub_le_one g _ _) (fun n hn => ?_)
          have heq : g (2 * (n + 1)) = g (n + 1) := hdef.eq_two_mul (by omega)
          have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
          rw [h2, hVal, hVal, heq, sub_self]

private lemma abs_Hcount_three_mul_sub {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀) (N : ℕ) :
    |(Hcount g (3 * N) : ℝ) - 3 * (Hcount g N : ℝ)| ≤
      2 * (adjChanges g (3 * N) : ℝ) + 3 * (adjChanges g (2 * N) : ℝ) + 6 * (D₀ : ℝ) := by
  rw [Hcount_cast_eq_sum, Hcount_cast_eq_sum, sum_Icc_one_three_mul, sum_Icc_one_eq_range,
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hid : ∀ n : ℕ,
      (hVal g (3 * n + 1) + hVal g (3 * n + 2) + hVal g (3 * n + 3)) - 3 * hVal g (n + 1) =
        (hVal g (3 * n + 1) - hVal g (3 * n + 2)) +
        (hVal g (3 * n + 3) - hVal g (3 * n + 2)) +
        3 * (hVal g (3 * n + 2) - hVal g (2 * n + 1)) +
        3 * (hVal g (2 * n + 1) - hVal g (2 * n + 2)) +
        3 * (hVal g (2 * n + 2) - hVal g (n + 1)) := by
    intro n; ring
  simp_rw [hid]
  have htri : ∀ n : ℕ,
      |(hVal g (3 * n + 1) - hVal g (3 * n + 2)) +
        (hVal g (3 * n + 3) - hVal g (3 * n + 2)) +
        3 * (hVal g (3 * n + 2) - hVal g (2 * n + 1)) +
        3 * (hVal g (2 * n + 1) - hVal g (2 * n + 2)) +
        3 * (hVal g (2 * n + 2) - hVal g (n + 1))| ≤
      |hVal g (3 * n + 1) - hVal g (3 * n + 2)| +
        |hVal g (3 * n + 2) - hVal g (3 * n + 3)| +
        3 * |hVal g (3 * n + 2) - hVal g (2 * n + 1)| +
        3 * |hVal g (2 * n + 1) - hVal g (2 * n + 2)| +
        3 * |hVal g (2 * n + 2) - hVal g (n + 1)| := by
    intro n
    have h1 := abs_add_le
      ((hVal g (3 * n + 1) - hVal g (3 * n + 2)) +
        (hVal g (3 * n + 3) - hVal g (3 * n + 2)) +
        3 * (hVal g (3 * n + 2) - hVal g (2 * n + 1)) +
        3 * (hVal g (2 * n + 1) - hVal g (2 * n + 2)))
      (3 * (hVal g (2 * n + 2) - hVal g (n + 1)))
    have h2 := abs_add_le
      ((hVal g (3 * n + 1) - hVal g (3 * n + 2)) +
        (hVal g (3 * n + 3) - hVal g (3 * n + 2)) +
        3 * (hVal g (3 * n + 2) - hVal g (2 * n + 1)))
      (3 * (hVal g (2 * n + 1) - hVal g (2 * n + 2)))
    have h3 := abs_add_le
      ((hVal g (3 * n + 1) - hVal g (3 * n + 2)) +
        (hVal g (3 * n + 3) - hVal g (3 * n + 2)))
      (3 * (hVal g (3 * n + 2) - hVal g (2 * n + 1)))
    have h4 := abs_add_le
      (hVal g (3 * n + 1) - hVal g (3 * n + 2))
      (hVal g (3 * n + 3) - hVal g (3 * n + 2))
    have hswap : |hVal g (3 * n + 3) - hVal g (3 * n + 2)| =
        |hVal g (3 * n + 2) - hVal g (3 * n + 3)| := abs_sub_comm _ _
    have h3abs : ∀ x : ℝ, |3 * x| = 3 * |x| := fun x => by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3)]
    rw [h3abs] at h1 h2 h3
    rw [hswap] at h4
    linarith
  have hsum1 : ∑ n ∈ Finset.range N, |hVal g (3 * n + 1) - hVal g (3 * n + 2)| ≤
      (adjChanges g (3 * N) : ℝ) :=
    sum_abs_diff_le_adjChanges g (f := fun n => 3 * n + 1)
      (fun a b hab => by dsimp only at hab; omega)
      (fun n hn => by rw [Finset.mem_range] at hn; omega)
  have hsum2 : ∑ n ∈ Finset.range N, |hVal g (3 * n + 2) - hVal g (3 * n + 3)| ≤
      (adjChanges g (3 * N) : ℝ) :=
    sum_abs_diff_le_adjChanges g (f := fun n => 3 * n + 2)
      (fun a b hab => by dsimp only at hab; omega)
      (fun n hn => by rw [Finset.mem_range] at hn; omega)
  have hsum3 : ∑ n ∈ Finset.range N, |hVal g (3 * n + 2) - hVal g (2 * n + 1)| ≤ (D₀ : ℝ) := by
    refine sum_abs_tail_zero_le (fun n => abs_hVal_sub_le_one g _ _) (fun n hn => ?_)
    have heq := hdef.eq_three_mul_add_two (n := n) (by omega)
    rw [hVal, hVal, heq, sub_self]
  have hsum4 : ∑ n ∈ Finset.range N, |hVal g (2 * n + 1) - hVal g (2 * n + 2)| ≤
      (adjChanges g (2 * N) : ℝ) :=
    sum_abs_diff_le_adjChanges g (f := fun n => 2 * n + 1)
      (fun a b hab => by dsimp only at hab; omega)
      (fun n hn => by rw [Finset.mem_range] at hn; omega)
  have hsum5 : ∑ n ∈ Finset.range N, |hVal g (2 * n + 2) - hVal g (n + 1)| ≤ (D₀ : ℝ) := by
    refine sum_abs_tail_zero_le (fun n => abs_hVal_sub_le_one g _ _) (fun n hn => ?_)
    have heq : g (2 * (n + 1)) = g (n + 1) := hdef.eq_two_mul (by omega)
    have h2 : 2 * n + 2 = 2 * (n + 1) := by ring
    rw [h2, hVal, hVal, heq, sub_self]
  calc |∑ n ∈ Finset.range N,
          ((hVal g (3 * n + 1) - hVal g (3 * n + 2)) +
            (hVal g (3 * n + 3) - hVal g (3 * n + 2)) +
            3 * (hVal g (3 * n + 2) - hVal g (2 * n + 1)) +
            3 * (hVal g (2 * n + 1) - hVal g (2 * n + 2)) +
            3 * (hVal g (2 * n + 2) - hVal g (n + 1)))|
      ≤ ∑ n ∈ Finset.range N,
          (|hVal g (3 * n + 1) - hVal g (3 * n + 2)| +
            |hVal g (3 * n + 2) - hVal g (3 * n + 3)| +
            3 * |hVal g (3 * n + 2) - hVal g (2 * n + 1)| +
            3 * |hVal g (2 * n + 1) - hVal g (2 * n + 2)| +
            3 * |hVal g (2 * n + 2) - hVal g (n + 1)|) :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun n _ => htri n))
    _ = (∑ n ∈ Finset.range N, |hVal g (3 * n + 1) - hVal g (3 * n + 2)|) +
        (∑ n ∈ Finset.range N, |hVal g (3 * n + 2) - hVal g (3 * n + 3)|) +
        3 * (∑ n ∈ Finset.range N, |hVal g (3 * n + 2) - hVal g (2 * n + 1)|) +
        3 * (∑ n ∈ Finset.range N, |hVal g (2 * n + 1) - hVal g (2 * n + 2)|) +
        3 * (∑ n ∈ Finset.range N, |hVal g (2 * n + 2) - hVal g (n + 1)|) := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    _ ≤ 2 * (adjChanges g (3 * N) : ℝ) + 3 * (adjChanges g (2 * N) : ℝ) + 6 * (D₀ : ℝ) := by
        linarith

private noncomputable def scaled (g : ℕ → Bool) (m i : ℕ) : ℝ :=
  (Hcount g (m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)

private lemma summable_adj_mul_pow {g : ℕ → Bool} (hs : SummableAdjChanges g) (m : ℕ) :
    Summable (fun i : ℕ => (adjChanges g (m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) := by
  have hm_le : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
  have hshift : Summable (fun i : ℕ => (adjChanges g (2 ^ (i + m)) : ℝ) / ((2 ^ (i + m) : ℕ) : ℝ)) :=
    (summable_nat_add_iff m).mpr hs
  refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_)
    (hshift.mul_left ((2 ^ m : ℕ) : ℝ))
  have hle : m * 2 ^ i ≤ 2 ^ (i + m) := by
    rw [pow_add, mul_comm (2 ^ i)]
    exact Nat.mul_le_mul_right _ hm_le
  have hadj : (adjChanges g (m * 2 ^ i) : ℝ) ≤ (adjChanges g (2 ^ (i + m)) : ℝ) := by
    exact_mod_cast adjChanges_mono g hle
  have hpow : ((2 ^ (i + m) : ℕ) : ℝ) = ((2 ^ i : ℕ) : ℝ) * ((2 ^ m : ℕ) : ℝ) := by
    rw [pow_add, Nat.cast_mul]
  calc (adjChanges g (m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)
      ≤ (adjChanges g (2 ^ (i + m)) : ℝ) / ((2 ^ i : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right hadj (by positivity)
    _ = ((2 ^ m : ℕ) : ℝ) * ((adjChanges g (2 ^ (i + m)) : ℝ) / ((2 ^ (i + m) : ℕ) : ℝ)) := by
        rw [hpow]
        have h2m_ne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
        have h2i_ne : ((2 ^ i : ℕ) : ℝ) ≠ 0 := by positivity
        field_simp

private lemma exists_limit_scaled {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    (hs : SummableAdjChanges g) (m : ℕ) :
    ∃ L : ℝ, Tendsto (fun i => scaled g m i) atTop (𝓝 L) := by
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_summable_dist
  have h1 : Summable (fun i : ℕ => (adjChanges g (m * 2 ^ (i + 1)) : ℝ) / ((2 ^ (i + 1) : ℕ) : ℝ)) :=
    (summable_nat_add_iff 1).mpr (summable_adj_mul_pow hs m)
  have h2 : Summable (fun i : ℕ => (D₀ : ℝ) * (1 / 2 : ℝ) ^ i) :=
    (summable_geometric_of_lt_one (by positivity) (by norm_num)).mul_left (D₀ : ℝ)
  refine Summable.of_nonneg_of_le (fun i => dist_nonneg) (fun i => ?_) (h1.add h2)
  rw [Real.dist_eq, abs_sub_comm]
  dsimp only [scaled]
  have h2i_pos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  have h2i1_pos : (0 : ℝ) < ((2 ^ (i + 1) : ℕ) : ℝ) := by positivity
  have h2i1_eq : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * ((2 ^ i : ℕ) : ℝ) := by
    rw [pow_succ', Nat.cast_mul, Nat.cast_ofNat]
  have hdiff :
      (Hcount g (m * 2 ^ (i + 1)) : ℝ) / ((2 ^ (i + 1) : ℕ) : ℝ) -
        (Hcount g (m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ) =
      ((Hcount g (2 * (m * 2 ^ i)) : ℝ) - 2 * (Hcount g (m * 2 ^ i) : ℝ)) /
        ((2 ^ (i + 1) : ℕ) : ℝ) := by
    have hmul : m * 2 ^ (i + 1) = 2 * (m * 2 ^ i) := by rw [pow_succ']; ring
    rw [hmul, h2i1_eq]
    field_simp
  rw [hdiff, abs_div, abs_of_pos h2i1_pos]
  have hbd := abs_Hcount_two_mul_sub hdef (m * 2 ^ i)
  have hmul : 2 * (m * 2 ^ i) = m * 2 ^ (i + 1) := by rw [pow_succ']; ring
  rw [hmul] at hbd
  calc |(Hcount g (2 * (m * 2 ^ i)) : ℝ) - 2 * (Hcount g (m * 2 ^ i) : ℝ)| /
        ((2 ^ (i + 1) : ℕ) : ℝ)
      ≤ ((adjChanges g (m * 2 ^ (i + 1)) : ℝ) + 2 * (D₀ : ℝ)) / ((2 ^ (i + 1) : ℕ) : ℝ) :=
        div_le_div_of_nonneg_right (by simpa [hmul] using hbd) h2i1_pos.le
    _ = (adjChanges g (m * 2 ^ (i + 1)) : ℝ) / ((2 ^ (i + 1) : ℕ) : ℝ) +
          (D₀ : ℝ) * (1 / 2 : ℝ) ^ i := by
        rw [add_div, h2i1_eq, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
        field_simp

private lemma irrational_log_two_div_log_three : Irrational (Real.log 2 / Real.log 3) := by
  intro ⟨q, hq⟩
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hden_pos : 0 < q.den := q.pos
  have hq_pos : (0 : ℝ) < (q : ℝ) := by rw [hq]; positivity
  have hnum_pos : 0 < q.num := by
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hq_eq] at hq_pos
    have hnumR : (0 : ℝ) < (q.num : ℝ) := (div_pos_iff_of_pos_right (by positivity)).mp hq_pos
    exact_mod_cast hnumR
  have hk_eq : (q.num.toNat : ℤ) = q.num := Int.toNat_of_nonneg hnum_pos.le
  have heq : (q.den : ℝ) * Real.log 2 = (q.num.toNat : ℝ) * Real.log 3 := by
    have hq_eq : (q : ℝ) = (q.num : ℝ) / (q.den : ℝ) := by exact_mod_cast (Rat.num_div_den q).symm
    rw [hq_eq, eq_div_iff hlog3_pos.ne'] at hq
    have hden_ne : (q.den : ℝ) ≠ 0 := by positivity
    have hnum_cast : (q.num : ℝ) = (q.num.toNat : ℝ) := by exact_mod_cast hk_eq.symm
    rw [hnum_cast] at hq
    have := congrArg (fun x => x * (q.den : ℝ)) hq
    field_simp at this
    linarith
  have hexp : ((2 ^ q.den : ℕ) : ℝ) = ((3 ^ q.num.toNat : ℕ) : ℝ) := by
    have h1 := congrArg Real.exp heq
    rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log (by norm_num),
      Real.exp_log (by norm_num)] at h1
    simpa using h1
  have hnat : 2 ^ q.den = 3 ^ q.num.toNat := by exact_mod_cast hexp
  have hmod2 : 2 ^ q.den % 2 = 0 := by
    cases h : q.den with
    | zero => omega
    | succ d => rw [pow_succ']; omega
  have hmod3 : ∀ k : ℕ, 3 ^ k % 2 = 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ]; omega
  have := congrArg (· % 2) hnat
  rw [hmod2, hmod3] at this
  omega

private lemma mem_closure_pair_exists_int {a b z : ℝ}
    (hz : z ∈ AddSubgroup.closure ({a, b} : Set ℝ)) :
    ∃ p q : ℤ, z = (p : ℝ) * a + (q : ℝ) * b := by
  induction hz using AddSubgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · exact ⟨1, 0, by simp⟩
    · exact ⟨0, 1, by simp⟩
  | zero => exact ⟨0, 0, by simp⟩
  | add x y _ _ ihx ihy =>
    obtain ⟨p₁, q₁, rfl⟩ := ihx
    obtain ⟨p₂, q₂, rfl⟩ := ihy
    exact ⟨p₁ + p₂, q₁ + q₂, by push_cast; ring⟩
  | neg x _ ihx =>
    obtain ⟨p, q, rfl⟩ := ihx
    exact ⟨-p, -q, by push_cast; ring⟩

private lemma exp_int_mul_log {c : ℝ} (hc : 0 < c) (p : ℤ) :
    Real.exp ((p : ℝ) * Real.log c) = c ^ p := by
  cases p with
  | ofNat n =>
    simp [Real.exp_nat_mul, Real.exp_log hc]
  | negSucc n =>
    have hcast : ((Int.negSucc n : ℤ) : ℝ) = -(((n + 1 : ℕ) : ℝ)) := by
      rw [Int.cast_negSucc]
    rw [hcast, neg_mul, Real.exp_neg, Real.exp_nat_mul, Real.exp_log hc, zpow_negSucc]

private lemma exists_two_three_zpow_between {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    ∃ p q : ℤ, x < (2 : ℝ) ^ p * (3 : ℝ) ^ q ∧ (2 : ℝ) ^ p * (3 : ℝ) ^ q < y := by
  have hdense : Dense (AddSubgroup.closure ({Real.log 2, Real.log 3} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr irrational_log_two_div_log_three
  have hlog_lt : Real.log x < Real.log y := Real.log_lt_log hx hxy
  obtain ⟨z, hz_mem, hz_sub⟩ :=
    hdense.inter_open_nonempty (Set.Ioo (Real.log x) (Real.log y)) isOpen_Ioo
      (Set.nonempty_Ioo.mpr hlog_lt)
  obtain ⟨p, q, rfl⟩ := mem_closure_pair_exists_int hz_sub
  refine ⟨p, q, ?_, ?_⟩
  · have h1 := Real.exp_lt_exp.mpr hz_mem.1
    rw [Real.exp_log hx, Real.exp_add, exp_int_mul_log (by norm_num),
      exp_int_mul_log (by norm_num)] at h1
    exact h1
  · have h2 := Real.exp_lt_exp.mpr hz_mem.2
    rw [Real.exp_log (hx.trans hxy), Real.exp_add, exp_int_mul_log (by norm_num),
      exp_int_mul_log (by norm_num)] at h2
    exact h2

private lemma zpow_split_pos (c : ℝ) (hc : c ≠ 0) (p : ℤ) :
    c ^ p * c ^ ((-p).toNat) = c ^ (p.toNat) := by
  cases p with
  | ofNat n =>
    simp
  | negSucc n =>
    have h1 : (Int.negSucc n).toNat = 0 := rfl
    have h2 : (-Int.negSucc n).toNat = n + 1 := rfl
    rw [h1, h2, zpow_negSucc, pow_zero, inv_mul_cancel₀ (pow_ne_zero _ hc)]

private def disagreeCount (g : ℕ → Bool) (k d : ℕ) : ℕ :=
  ((Finset.Ico (2 ^ (k + d)) (2 ^ (k + d + 1))).filter (fun x => g x ≠ g (x / 2 ^ d))).card

private lemma disagreeCount_zero (g : ℕ → Bool) (k : ℕ) : disagreeCount g k 0 = 0 := by
  simp [disagreeCount]

private lemma disagreeCount_succ_le {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {k : ℕ} (hk : D₀ ≤ 2 ^ k) (d : ℕ) :
    disagreeCount g k (d + 1) ≤ 2 * disagreeCount g k d + adjChanges g (2 ^ (k + d + 2)) := by
  unfold disagreeCount
  let I := Finset.Ico (2 ^ (k + (d + 1))) (2 ^ (k + (d + 1) + 1))
  let A := I.filter (fun x => g x ≠ g (x / 2))
  let B := I.filter (fun x => g (x / 2) ≠ g (x / 2 ^ (d + 1)))
  have hsubAB : I.filter (fun x => g x ≠ g (x / 2 ^ (d + 1))) ⊆ A ∪ B := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_union, A, B] at hx ⊢
    by_cases h1 : g x = g (x / 2)
    · right; exact ⟨hx.1, by rw [← h1]; exact hx.2⟩
    · left; exact ⟨hx.1, h1⟩
  have hA : A.card ≤ adjChanges g (2 ^ (k + d + 2)) := by
    have hsubA : A.image (fun x => x - 1) ⊆
        (Finset.Icc 1 (2 ^ (k + d + 2))).filter (fun n => g n ≠ g (n + 1)) := by
      intro n hn
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hn
      simp only [Finset.mem_filter, Finset.mem_Ico, A, I] at hx
      have h2k_le : 2 ^ k ≤ 2 ^ (k + (d + 1)) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hodd : x % 2 = 1 := by
        by_contra he
        have he0 : x % 2 = 0 := by omega
        have hx2 : 2 * (x / 2) = x := by omega
        have hgx : g x = g (x / 2) := by
          simpa [hx2] using hdef.eq_two_mul (n := x / 2) (by omega)
        exact hx.2 hgx
      have h2even : 2 ^ (k + (d + 1)) % 2 = 0 := by
        have : k + (d + 1) = (k + d) + 1 := by omega
        rw [this, pow_succ']; omega
      have hx_gt : 2 ^ (k + (d + 1)) < x := by omega
      have hxm1_ge : 2 ^ (k + (d + 1)) ≤ x - 1 := by omega
      have hxm1_eq : x - 1 = 2 * (x / 2) := by omega
      have hxm1_succ : x - 1 + 1 = x := by omega
      have hg_prev : g (x - 1) = g (x / 2) := by
        rw [hxm1_eq]
        exact hdef.eq_two_mul (by omega)
      simp only [Finset.mem_filter, Finset.mem_Icc]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · have : 1 ≤ 2 ^ (k + (d + 1)) := Nat.one_le_pow _ _ (by omega)
        omega
      · have : k + (d + 1) + 1 = k + d + 2 := by omega
        rw [this] at hx
        omega
      · rw [hg_prev, hxm1_succ]
        exact Ne.symm hx.2
    have hinj : Set.InjOn (fun x => x - 1) (A : Set ℕ) := by
      intro x hx y hy hxy
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico, A, I] at hx hy
      dsimp only at hxy
      have : 1 ≤ 2 ^ (k + (d + 1)) := Nat.one_le_pow _ _ (by omega)
      omega
    calc A.card = (A.image (fun x => x - 1)).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ adjChanges g (2 ^ (k + d + 2)) := Finset.card_le_card hsubA
  have hB : B.card ≤ 2 * ((Finset.Ico (2 ^ (k + d)) (2 ^ (k + d + 1))).filter
      (fun y => g y ≠ g (y / 2 ^ d))).card := by
    let E := (Finset.Ico (2 ^ (k + d)) (2 ^ (k + d + 1))).filter (fun y => g y ≠ g (y / 2 ^ d))
    have hsubB : B ⊆ E.image (fun y => 2 * y) ∪ E.image (fun y => 2 * y + 1) := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico, B, I] at hx
      have hyE : x / 2 ∈ E := by
        simp only [Finset.mem_filter, Finset.mem_Ico, E]
        refine ⟨⟨?_, ?_⟩, ?_⟩
        · have hpow : 2 ^ (k + (d + 1)) = 2 * 2 ^ (k + d) := by
            rw [show k + (d + 1) = (k + d) + 1 by omega, pow_succ']
          rw [hpow] at hx; omega
        · have hpow : 2 ^ (k + (d + 1) + 1) = 2 * 2 ^ (k + d + 1) := by
            rw [show k + (d + 1) + 1 = (k + d + 1) + 1 by omega, pow_succ']
          rw [hpow] at hx; omega
        · have hdiv : x / 2 ^ (d + 1) = (x / 2) / 2 ^ d := by
            rw [pow_succ', ← Nat.div_div_eq_div_mul]
          rw [← hdiv]
          exact hx.2
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
      by_cases he : x % 2 = 0
      · left; exact ⟨x / 2, hyE, by omega⟩
      · right; exact ⟨x / 2, hyE, by omega⟩
    calc B.card ≤ (E.image (fun y => 2 * y) ∪ E.image (fun y => 2 * y + 1)).card :=
          Finset.card_le_card hsubB
      _ ≤ (E.image (fun y => 2 * y)).card + (E.image (fun y => 2 * y + 1)).card :=
          Finset.card_union_le _ _
      _ ≤ E.card + E.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * E.card := by ring
  calc (I.filter (fun x => g x ≠ g (x / 2 ^ (d + 1)))).card
      ≤ (A ∪ B).card := Finset.card_le_card hsubAB
    _ ≤ A.card + B.card := Finset.card_union_le _ _
    _ ≤ adjChanges g (2 ^ (k + d + 2)) +
          2 * ((Finset.Ico (2 ^ (k + d)) (2 ^ (k + d + 1))).filter
            (fun y => g y ≠ g (y / 2 ^ d))).card := add_le_add hA hB
    _ = 2 * ((Finset.Ico (2 ^ (k + d)) (2 ^ (k + d + 1))).filter
            (fun y => g y ≠ g (y / 2 ^ d))).card +
          adjChanges g (2 ^ (k + d + 2)) := by omega

private lemma disagreeCount_div_le_sum {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {k : ℕ} (hk : D₀ ≤ 2 ^ k) :
    ∀ d : ℕ,
      (disagreeCount g k d : ℝ) / ((2 ^ (k + d) : ℕ) : ℝ) ≤
        2 * ∑ j ∈ Finset.range d,
          (adjChanges g (2 ^ (k + j + 2)) : ℝ) / ((2 ^ (k + j + 2) : ℕ) : ℝ)
  | 0 => by simp [disagreeCount_zero]
  | d + 1 => by
    have ih := disagreeCount_div_le_sum hdef hk d
    have hrec : (disagreeCount g k (d + 1) : ℝ) ≤
        2 * (disagreeCount g k d : ℝ) + (adjChanges g (2 ^ (k + d + 2)) : ℝ) := by
      exact_mod_cast disagreeCount_succ_le hdef hk d
    have hpow1 : ((2 ^ (k + (d + 1)) : ℕ) : ℝ) = 2 * ((2 ^ (k + d) : ℕ) : ℝ) := by
      rw [show k + (d + 1) = (k + d) + 1 by omega, pow_succ', Nat.cast_mul]; norm_num
    have hpow2 : ((2 ^ (k + d + 2) : ℕ) : ℝ) = 2 * ((2 ^ (k + (d + 1)) : ℕ) : ℝ) := by
      rw [show k + d + 2 = (k + (d + 1)) + 1 by omega, pow_succ', Nat.cast_mul]; norm_num
    have hpos : (0 : ℝ) < ((2 ^ (k + (d + 1)) : ℕ) : ℝ) := by positivity
    rw [Finset.sum_range_succ, mul_add]
    calc (disagreeCount g k (d + 1) : ℝ) / ((2 ^ (k + (d + 1)) : ℕ) : ℝ)
        ≤ (2 * (disagreeCount g k d : ℝ) + (adjChanges g (2 ^ (k + d + 2)) : ℝ)) /
            ((2 ^ (k + (d + 1)) : ℕ) : ℝ) := div_le_div_of_nonneg_right hrec hpos.le
      _ = (disagreeCount g k d : ℝ) / ((2 ^ (k + d) : ℕ) : ℝ) +
            2 * ((adjChanges g (2 ^ (k + d + 2)) : ℝ) / ((2 ^ (k + d + 2) : ℕ) : ℝ)) := by
          rw [add_div]
          congr 1
          · rw [hpow1]; field_simp
          · rw [hpow2]; field_simp
      _ ≤ 2 * (∑ j ∈ Finset.range d,
              (adjChanges g (2 ^ (k + j + 2)) : ℝ) / ((2 ^ (k + j + 2) : ℕ) : ℝ)) +
            2 * ((adjChanges g (2 ^ (k + d + 2)) : ℝ) / ((2 ^ (k + d + 2) : ℕ) : ℝ)) :=
          add_le_add ih le_rfl

private lemma disagreeCount_eq_sum_blocks (g : ℕ → Bool) (k d : ℕ) :
    disagreeCount g k d =
      ∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        ((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x ≠ g m)).card := by
  unfold disagreeCount
  have hbi :
      (Finset.Ico (2 ^ (k + d)) (2 ^ (k + d + 1))).filter (fun x => g x ≠ g (x / 2 ^ d)) =
        (Finset.Ico (2 ^ k) (2 ^ (k + 1))).biUnion
          (fun m => (Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x ≠ g m)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_biUnion]
    have h2d_pos : 0 < 2 ^ d := by positivity
    constructor
    · rintro ⟨⟨hx1, hx2⟩, hne⟩
      refine ⟨x / 2 ^ d, ⟨?_, ?_⟩, ⟨?_, ?_⟩, hne⟩
      · rw [Nat.le_div_iff_mul_le h2d_pos, ← pow_add]
        exact hx1
      · rw [Nat.div_lt_iff_lt_mul h2d_pos, ← pow_add, show k + 1 + d = k + d + 1 by omega]
        exact hx2
      · exact Nat.div_mul_le_self x (2 ^ d)
      · have hlt := Nat.lt_div_mul_add (a := x) h2d_pos
        linarith
    · rintro ⟨m, ⟨hm1, hm2⟩, ⟨hx1, hx2⟩, hne⟩
      have hdiv : x / 2 ^ d = m := by
        apply Nat.div_eq_of_lt_le
        · exact hx1
        · simpa [add_mul, one_mul] using hx2
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · calc 2 ^ (k + d) = 2 ^ k * 2 ^ d := pow_add 2 k d
          _ ≤ m * 2 ^ d := Nat.mul_le_mul_right _ hm1
          _ ≤ x := hx1
      · calc x < (m + 1) * 2 ^ d := hx2
          _ ≤ 2 ^ (k + 1) * 2 ^ d := Nat.mul_le_mul_right _ hm2
          _ = 2 ^ (k + d + 1) := by rw [← pow_add]; congr 1; omega
      · rw [hdiv]; exact hne
  rw [hbi, Finset.card_biUnion]
  intro m₁ _ m₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  simp only [Finset.mem_filter, Finset.mem_Ico] at hx1 hx2
  have h2d_pos : 0 < 2 ^ d := by positivity
  have h1 : x / 2 ^ d = m₁ :=
    Nat.div_eq_of_lt_le hx1.1.1 (by simpa [add_mul, one_mul] using hx1.1.2)
  have h2 : x / 2 ^ d = m₂ :=
    Nat.div_eq_of_lt_le hx2.1.1 (by simpa [add_mul, one_mul] using hx2.1.2)
  exact hne (h1.symm.trans h2)

private lemma Hcount_sub_eq_Ioc (g : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    Hcount g b - Hcount g a = ((Finset.Ioc a b).filter (fun x => g x = true)).card := by
  unfold Hcount
  have hdisj : Disjoint
      ((Finset.Icc 1 a).filter (fun x => g x = true))
      ((Finset.Ioc a b).filter (fun x => g x = true)) := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega
  have hunion :
      (Finset.Icc 1 b).filter (fun x => g x = true) =
        (Finset.Icc 1 a).filter (fun x => g x = true) ∪
          (Finset.Ioc a b).filter (fun x => g x = true) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]
    by_cases hg : g x = true
    · simp only [hg, and_true]; omega
    · simp [hg]
  rw [hunion, Finset.card_union_of_disjoint hdisj, Nat.add_sub_cancel_left]

private lemma abs_blockTrue_sub_Hcount_le_one (g : ℕ → Bool) (m d : ℕ) :
    |(((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x = true)).card : ℝ) -
      ((Hcount g ((m + 1) * 2 ^ d) : ℝ) - (Hcount g (m * 2 ^ d) : ℝ))| ≤ 1 := by
  have hle : m * 2 ^ d ≤ (m + 1) * 2 ^ d := Nat.mul_le_mul_right _ (Nat.le_succ m)
  have hlt : m * 2 ^ d < (m + 1) * 2 ^ d := by
    have : 0 < 2 ^ d := by positivity
    nlinarith
  have hsubH : (Hcount g ((m + 1) * 2 ^ d) : ℝ) - (Hcount g (m * 2 ^ d) : ℝ) =
      (((Finset.Ioc (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x = true)).card : ℝ) := by
    have hmono := Hcount_mono g hle
    rw [← Nat.cast_sub hmono, Hcount_sub_eq_Ioc g hle]
  rw [hsubH]
  let S_co := (Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x = true)
  let S_oc := (Finset.Ioc (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x = true)
  have h1 : S_co.card ≤ S_oc.card + 1 := by
    have hsub : S_co ⊆ insert (m * 2 ^ d) S_oc := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc,
        S_co, S_oc] at hx ⊢
      by_cases heq : x = m * 2 ^ d
      · left; exact heq
      · right; exact ⟨⟨by omega, by omega⟩, hx.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h2 : S_oc.card ≤ S_co.card + 1 := by
    have hsub : S_oc ⊆ insert ((m + 1) * 2 ^ d) S_co := by
      intro x hx
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_insert, Finset.mem_Ioc,
        S_co, S_oc] at hx ⊢
      by_cases heq : x = (m + 1) * 2 ^ d
      · left; exact heq
      · right; exact ⟨⟨by omega, by omega⟩, hx.2⟩
    exact (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
  have h1R : (S_co.card : ℝ) ≤ (S_oc.card : ℝ) + 1 := by exact_mod_cast h1
  have h2R : (S_oc.card : ℝ) ≤ (S_co.card : ℝ) + 1 := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

private lemma tendsto_Hcount_div_of_scaled {g : ℕ → Bool} {α : ℝ}
    (hα1 : α ≤ 1)
    (hlim : ∀ m : ℕ, Tendsto (fun i => scaled g m i) atTop (𝓝 (α * (m : ℝ)))) :
    Tendsto (fun N : ℕ => (Hcount g N : ℝ) / (N : ℝ)) atTop (𝓝 α) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  let M : ℕ := Nat.ceil (2 / ε) + 1
  have hM_pos : 1 ≤ M := by omega
  have h2M_lt : (2 : ℝ) / (M : ℝ) < ε := by
    have hceil : 2 / ε < (M : ℝ) := by
      have : 2 / ε ≤ (Nat.ceil (2 / ε) : ℝ) := Nat.le_ceil _
      have : ((Nat.ceil (2 / ε) : ℝ) + 1) = (M : ℝ) := by dsimp [M]; push_cast; rfl
      linarith
    have hM_posR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
    rw [div_lt_iff₀ hM_posR]
    have := (div_lt_iff₀ hε).mp hceil
    linarith
  have hev_all : ∀ᶠ i in atTop, ∀ m ∈ Finset.Icc M (2 * M),
      |scaled g m i - α * (m : ℝ)| < 1 := by
    rw [Filter.eventually_all_finset]
    intro m _
    have hm := (Metric.tendsto_atTop.mp (hlim m)) 1 zero_lt_one
    rw [Filter.eventually_atTop]
    simpa [Real.dist_eq] using hm
  obtain ⟨i₀, hi₀⟩ := Filter.eventually_atTop.mp hev_all
  refine ⟨M * 2 ^ i₀, fun N hN => ?_⟩
  have hNM_ge : 2 ^ i₀ ≤ N / M := (Nat.le_div_iff_mul_le hM_pos).mpr (by simpa [mul_comm] using hN)
  have hNM_pos : 0 < N / M := lt_of_lt_of_le (by positivity) hNM_ge
  let i : ℕ := Nat.log 2 (N / M)
  have hi_ge : i₀ ≤ i := Nat.le_log_of_pow_le (by decide) hNM_ge
  have h2i_le : 2 ^ i ≤ N / M := Nat.pow_log_le_self 2 hNM_pos.ne'
  have hNM_lt : N / M < 2 ^ (i + 1) := Nat.lt_pow_succ_log_self (by decide) (N / M)
  have hM2i_le : M * 2 ^ i ≤ N := by
    have := (Nat.le_div_iff_mul_le hM_pos).mp h2i_le
    linarith
  have hN_lt_2M2i : N < 2 * M * 2 ^ i := by
    have h1 : N / M < 2 * 2 ^ i := by rw [pow_succ'] at hNM_lt; exact hNM_lt
    have h2 : N < (N / M + 1) * M := by
      have := Nat.div_add_mod N M
      have := Nat.mod_lt N hM_pos
      nlinarith
    have h3 : N / M + 1 ≤ 2 * 2 ^ i := by omega
    nlinarith
  let m : ℕ := N / 2 ^ i
  have h2i_pos_nat : 0 < 2 ^ i := by positivity
  have hm_ge : M ≤ m := (Nat.le_div_iff_mul_le h2i_pos_nat).mpr hM2i_le
  have hm_lt : m < 2 * M := (Nat.div_lt_iff_lt_mul h2i_pos_nat).mpr hN_lt_2M2i
  have hm_mem : m ∈ Finset.Icc M (2 * M) := Finset.mem_Icc.mpr ⟨hm_ge, hm_lt.le⟩
  have hm1_mem : m + 1 ∈ Finset.Icc M (2 * M) := Finset.mem_Icc.mpr ⟨by omega, hm_lt⟩
  have hm2i_le_N : m * 2 ^ i ≤ N := Nat.div_mul_le_self N (2 ^ i)
  have hN_lt_m12i : N < (m + 1) * 2 ^ i := by
    have hlt := Nat.lt_div_mul_add (a := N) h2i_pos_nat
    change N < (N / 2 ^ i + 1) * 2 ^ i
    nlinarith
  have hbd_m := hi₀ i hi_ge m hm_mem
  have hbd_m1 := hi₀ i hi_ge (m + 1) hm1_mem
  have hm_posR : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hm1_posR : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have h2i_posR : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
  have hN_posR : (0 : ℝ) < (N : ℝ) := by
    have : 0 < M * 2 ^ i₀ := Nat.mul_pos hM_pos (by positivity)
    exact_mod_cast (show 0 < N by omega)
  have hupper : (Hcount g N : ℝ) / (N : ℝ) < α + ε := by
    have hH_le : (Hcount g N : ℝ) ≤ (Hcount g ((m + 1) * 2 ^ i) : ℝ) := by
      exact_mod_cast Hcount_mono g hN_lt_m12i.le
    have hm2i_leR : (m : ℝ) * ((2 ^ i : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast hm2i_le_N
    have hsc_lt : scaled g (m + 1) i < α * ((m + 1 : ℕ) : ℝ) + 1 := by
      linarith [(abs_lt.mp hbd_m1).2]
    have hdiv_le : (Hcount g N : ℝ) / (N : ℝ) ≤ scaled g (m + 1) i / (m : ℝ) := by
      dsimp only [scaled]
      rw [div_div, mul_comm ((2 ^ i : ℕ) : ℝ) (m : ℝ)]
      exact (div_le_div_of_nonneg_right hH_le hN_posR.le).trans
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hm2i_leR)
    have hdiv_lt : scaled g (m + 1) i / (m : ℝ) < α + (2 : ℝ) / (M : ℝ) := by
      have h1 : scaled g (m + 1) i / (m : ℝ) < (α * ((m + 1 : ℕ) : ℝ) + 1) / (m : ℝ) :=
        div_lt_div_of_pos_right hsc_lt hm_posR
      have h2 : (α * ((m + 1 : ℕ) : ℝ) + 1) / (m : ℝ) = α + (α + 1) / (m : ℝ) := by
        push_cast; field_simp; ring
      have h3 : (α + 1) / (m : ℝ) ≤ 2 / (M : ℝ) := by
        have hM_le_m : (M : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge
        calc (α + 1) / (m : ℝ) ≤ 2 / (m : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hm_posR.le
          _ ≤ 2 / (M : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_le_m
      linarith
    linarith
  have hlower : α - ε < (Hcount g N : ℝ) / (N : ℝ) := by
    have hH_ge : (Hcount g (m * 2 ^ i) : ℝ) ≤ (Hcount g N : ℝ) := by
      exact_mod_cast Hcount_mono g hm2i_le_N
    have hN_leR : (N : ℝ) ≤ ((m + 1 : ℕ) : ℝ) * ((2 ^ i : ℕ) : ℝ) := by
      exact_mod_cast hN_lt_m12i.le
    have hsc_gt : α * (m : ℝ) - 1 < scaled g m i := by
      linarith [(abs_lt.mp hbd_m).1]
    have hdiv_ge : scaled g m i / ((m + 1 : ℕ) : ℝ) ≤ (Hcount g N : ℝ) / (N : ℝ) := by
      dsimp only [scaled]
      rw [div_div, mul_comm ((2 ^ i : ℕ) : ℝ) ((m + 1 : ℕ) : ℝ)]
      exact (div_le_div_of_nonneg_left (by positivity) hN_posR hN_leR).trans
        (div_le_div_of_nonneg_right hH_ge hN_posR.le)
    have hdiv_gt : α - (2 : ℝ) / (M : ℝ) < scaled g m i / ((m + 1 : ℕ) : ℝ) := by
      have h1 : (α * (m : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) < scaled g m i / ((m + 1 : ℕ) : ℝ) :=
        div_lt_div_of_pos_right hsc_gt hm1_posR
      have h2 : (α * (m : ℝ) - 1) / ((m + 1 : ℕ) : ℝ) = α - (α + 1) / ((m + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      have h3 : (α + 1) / ((m + 1 : ℕ) : ℝ) ≤ 2 / (M : ℝ) := by
        have hM_le_m1 : (M : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by exact_mod_cast (show M ≤ m + 1 by omega)
        calc (α + 1) / ((m + 1 : ℕ) : ℝ) ≤ 2 / ((m + 1 : ℕ) : ℝ) :=
              div_le_div_of_nonneg_right (by linarith) hm1_posR.le
          _ ≤ 2 / (M : ℝ) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hM_le_m1
      linarith
    linarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma tendsto_sum_finset {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℕ → ℝ} {l : ι → ℝ}
    (hf : ∀ x ∈ s, Tendsto (f x) atTop (𝓝 (l x))) :
    Tendsto (fun n => ∑ x ∈ s, f x n) atTop (𝓝 (∑ x ∈ s, l x)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_lim := hf a (Finset.mem_insert_self a s)
    have hs_lim := ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))
    simpa [Finset.sum_insert ha] using ha_lim.add hs_lim

/-- Part I §5: A finitely-defective binary label with summable adjacent-change densities
cannot have both colors of positive upper density. -/
theorem not_both_pos_upper_density_of_summable_adj
    {g : ℕ → Bool} (hdef : HasFinDefects g) (hs : SummableAdjChanges g)
    (h1 : HasPosUpperDensity g true) (h0 : HasPosUpperDensity g false) :
    False := by
  obtain ⟨D₀, hD₀⟩ := hdef
  let u : ℕ → ℝ := fun m => Classical.choose (exists_limit_scaled hD₀ hs m)
  have hu : ∀ m : ℕ, Tendsto (fun i => scaled g m i) atTop (𝓝 (u m)) :=
    fun m => Classical.choose_spec (exists_limit_scaled hD₀ hs m)
  have hu_mono : Monotone u := by
    intro a b hab
    refine le_of_tendsto_of_tendsto (hu a) (hu b) (Eventually.of_forall fun i => ?_)
    dsimp only [scaled]
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact_mod_cast Hcount_mono g (Nat.mul_le_mul_right _ hab)
  have hu0 : u 0 = 0 := by
    have hzero : Tendsto (fun i : ℕ => scaled g 0 i) atTop (𝓝 0) := by
      have : (fun i : ℕ => scaled g 0 i) = fun _ => 0 := by
        ext i; simp [scaled, Hcount_zero]
      rw [this]
      exact tendsto_const_nhds
    exact tendsto_nhds_unique (hu 0) hzero
  have hu1_nonneg : 0 ≤ u 1 := by
    rw [← hu0]; exact hu_mono (Nat.zero_le 1)
  have hu1_le_one : u 1 ≤ 1 := by
    refine le_of_tendsto (hu 1) (Eventually.of_forall fun i => ?_)
    dsimp only [scaled]
    rw [one_mul, div_le_one (by positivity)]
    exact_mod_cast Hcount_le_self g (2 ^ i)
  have hu_two : ∀ m : ℕ, u (2 * m) = 2 * u m := by
    intro m
    have hshift : Tendsto (fun i => 2 * scaled g m (i + 1)) atTop (𝓝 (2 * u m)) :=
      ((hu m).comp (tendsto_add_atTop_nat 1)).const_mul 2
    have heq : (fun i => scaled g (2 * m) i) = fun i => 2 * scaled g m (i + 1) := by
      ext i
      dsimp only [scaled]
      have h1 : 2 * m * 2 ^ i = m * 2 ^ (i + 1) := by rw [pow_succ']; ring
      have h2 : ((2 ^ (i + 1) : ℕ) : ℝ) = 2 * ((2 ^ i : ℕ) : ℝ) := by
        rw [pow_succ', Nat.cast_mul]; norm_num
      rw [h1, h2]
      field_simp
    rw [← heq] at hshift
    exact tendsto_nhds_unique (hu (2 * m)) hshift
  have hu_three : ∀ m : ℕ, u (3 * m) = 3 * u m := by
    intro m
    have hdiff_zero : Tendsto (fun i => scaled g (3 * m) i - 3 * scaled g m i) atTop (𝓝 0) := by
      have hbound : ∀ i : ℕ,
          |scaled g (3 * m) i - 3 * scaled g m i| ≤
            2 * ((adjChanges g (3 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) +
            3 * ((adjChanges g (2 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) +
            6 * (D₀ : ℝ) * (1 / 2 : ℝ) ^ i := by
        intro i
        dsimp only [scaled]
        have hpos : (0 : ℝ) < ((2 ^ i : ℕ) : ℝ) := by positivity
        have hrew :
            (Hcount g (3 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ) -
              3 * ((Hcount g (m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) =
            ((Hcount g (3 * (m * 2 ^ i)) : ℝ) - 3 * (Hcount g (m * 2 ^ i) : ℝ)) /
              ((2 ^ i : ℕ) : ℝ) := by
          rw [mul_assoc]; ring
        rw [hrew, abs_div, abs_of_pos hpos]
        have hbd := abs_Hcount_three_mul_sub hD₀ (m * 2 ^ i)
        calc |(Hcount g (3 * (m * 2 ^ i)) : ℝ) - 3 * (Hcount g (m * 2 ^ i) : ℝ)| /
              ((2 ^ i : ℕ) : ℝ)
            ≤ (2 * (adjChanges g (3 * (m * 2 ^ i)) : ℝ) +
                3 * (adjChanges g (2 * (m * 2 ^ i)) : ℝ) + 6 * (D₀ : ℝ)) /
                ((2 ^ i : ℕ) : ℝ) := div_le_div_of_nonneg_right hbd hpos.le
          _ = 2 * ((adjChanges g (3 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) +
              3 * ((adjChanges g (2 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) +
              6 * (D₀ : ℝ) * (1 / 2 : ℝ) ^ i := by
              rw [mul_assoc 3 m, mul_assoc 2 m, Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
              field_simp
      have ht1 : Tendsto (fun i : ℕ =>
          2 * ((adjChanges g (3 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ))) atTop (𝓝 0) := by
        simpa using (summable_adj_mul_pow hs (3 * m)).tendsto_atTop_zero.const_mul 2
      have ht2 : Tendsto (fun i : ℕ =>
          3 * ((adjChanges g (2 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ))) atTop (𝓝 0) := by
        simpa using (summable_adj_mul_pow hs (2 * m)).tendsto_atTop_zero.const_mul 3
      have ht3 : Tendsto (fun i : ℕ => 6 * (D₀ : ℝ) * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
          (by norm_num : (1 / 2 : ℝ) < 1)).const_mul (6 * (D₀ : ℝ))
      have htrhs : Tendsto (fun i : ℕ =>
          2 * ((adjChanges g (3 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) +
          3 * ((adjChanges g (2 * m * 2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ)) +
          6 * (D₀ : ℝ) * (1 / 2 : ℝ) ^ i) atTop (𝓝 0) := by
        simpa using (ht1.add ht2).add ht3
      exact squeeze_zero_norm (fun i => by simpa [Real.norm_eq_abs] using hbound i) htrhs
    have hdiff_lim : Tendsto (fun i => scaled g (3 * m) i - 3 * scaled g m i) atTop
        (𝓝 (u (3 * m) - 3 * u m)) := (hu (3 * m)).sub ((hu m).const_mul 3)
    have hsub0 : u (3 * m) - 3 * u m = 0 := tendsto_nhds_unique hdiff_lim hdiff_zero
    linarith
  have hu_pow : ∀ a b m : ℕ, u (2 ^ a * 3 ^ b * m) = (2 : ℝ) ^ a * (3 : ℝ) ^ b * u m := by
    intro a b m
    induction a with
    | zero =>
      simp only [pow_zero, one_mul]
      induction b with
      | zero => simp
      | succ b ihb =>
        rw [pow_succ', mul_assoc, hu_three, ihb, pow_succ']; ring
    | succ a iha =>
      rw [pow_succ', mul_assoc, mul_assoc, hu_two, ← mul_assoc, iha, pow_succ']; ring
  let α : ℝ := u 1
  have hu_linear : ∀ m : ℕ, u m = α * (m : ℝ) := by
    intro m
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos_nat
    · simp [hu0]
    · have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm_pos_nat
      have hupper : ∀ δ : ℝ, 0 < δ → u m ≤ α * ((m : ℝ) + δ) := by
        intro δ hδ
        obtain ⟨p, q, hlo, hhi⟩ :=
          exists_two_three_zpow_between hm_pos (by linarith : (m : ℝ) < (m : ℝ) + δ)
        let a_p := p.toNat
        let a_m := (-p).toNat
        let b_p := q.toNat
        let b_m := (-q).toNat
        have hD_pos : (0 : ℝ) < (2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m := by positivity
        have hmul_eq :
            ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m) =
              (2 : ℝ) ^ a_p * (3 : ℝ) ^ b_p := by
          calc ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m)
              = ((2 : ℝ) ^ p * (2 : ℝ) ^ a_m) * ((3 : ℝ) ^ q * (3 : ℝ) ^ b_m) := by ring
            _ = (2 : ℝ) ^ a_p * (3 : ℝ) ^ b_p := by
                rw [zpow_split_pos 2 (by norm_num) p, zpow_split_pos 3 (by norm_num) q]
        have hnat_le : 2 ^ a_m * 3 ^ b_m * m ≤ 2 ^ a_p * 3 ^ b_p := by
          have hR : ((2 ^ a_m * 3 ^ b_m * m : ℕ) : ℝ) ≤ ((2 ^ a_p * 3 ^ b_p : ℕ) : ℝ) := by
            push_cast
            have := mul_le_mul_of_nonneg_right hlo.le hD_pos.le
            rw [hmul_eq] at this
            linarith
          exact_mod_cast hR
        have hu_le := hu_mono hnat_le
        rw [hu_pow a_m b_m m] at hu_le
        have hu_rhs : u (2 ^ a_p * 3 ^ b_p) = (2 : ℝ) ^ a_p * (3 : ℝ) ^ b_p * α := by
          simpa [α] using hu_pow a_p b_p 1
        rw [hu_rhs, ← hmul_eq] at hu_le
        have hdiv : u m ≤ ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * α := by
          have : ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m) * u m ≤
              ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m) * (((2 : ℝ) ^ p * (3 : ℝ) ^ q) * α) := by
            linarith
          exact le_of_mul_le_mul_left this hD_pos
        calc u m ≤ ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * α := hdiv
          _ = α * ((2 : ℝ) ^ p * (3 : ℝ) ^ q) := by ring
          _ ≤ α * ((m : ℝ) + δ) := mul_le_mul_of_nonneg_left hhi.le hu1_nonneg
      have hlower : ∀ δ : ℝ, 0 < δ → δ < (m : ℝ) → α * ((m : ℝ) - δ) ≤ u m := by
        intro δ hδ hδm
        obtain ⟨p, q, hlo, hhi⟩ :=
          exists_two_three_zpow_between (by linarith : (0 : ℝ) < (m : ℝ) - δ)
            (by linarith : (m : ℝ) - δ < (m : ℝ))
        let a_p := p.toNat
        let a_m := (-p).toNat
        let b_p := q.toNat
        let b_m := (-q).toNat
        have hD_pos : (0 : ℝ) < (2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m := by positivity
        have hmul_eq :
            ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m) =
              (2 : ℝ) ^ a_p * (3 : ℝ) ^ b_p := by
          calc ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m)
              = ((2 : ℝ) ^ p * (2 : ℝ) ^ a_m) * ((3 : ℝ) ^ q * (3 : ℝ) ^ b_m) := by ring
            _ = (2 : ℝ) ^ a_p * (3 : ℝ) ^ b_p := by
                rw [zpow_split_pos 2 (by norm_num) p, zpow_split_pos 3 (by norm_num) q]
        have hnat_le : 2 ^ a_p * 3 ^ b_p ≤ 2 ^ a_m * 3 ^ b_m * m := by
          have hR : ((2 ^ a_p * 3 ^ b_p : ℕ) : ℝ) ≤ ((2 ^ a_m * 3 ^ b_m * m : ℕ) : ℝ) := by
            push_cast
            have := mul_le_mul_of_nonneg_right hhi.le hD_pos.le
            rw [hmul_eq] at this
            linarith
          exact_mod_cast hR
        have hu_le := hu_mono hnat_le
        rw [hu_pow a_m b_m m] at hu_le
        have hu_lhs : u (2 ^ a_p * 3 ^ b_p) = (2 : ℝ) ^ a_p * (3 : ℝ) ^ b_p * α := by
          simpa [α] using hu_pow a_p b_p 1
        rw [hu_lhs, ← hmul_eq] at hu_le
        have hdiv : ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * α ≤ u m := by
          have : ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m) * (((2 : ℝ) ^ p * (3 : ℝ) ^ q) * α) ≤
              ((2 : ℝ) ^ a_m * (3 : ℝ) ^ b_m) * u m := by
            linarith
          exact le_of_mul_le_mul_left this hD_pos
        calc α * ((m : ℝ) - δ) ≤ α * ((2 : ℝ) ^ p * (3 : ℝ) ^ q) :=
              mul_le_mul_of_nonneg_left hlo.le hu1_nonneg
          _ = ((2 : ℝ) ^ p * (3 : ℝ) ^ q) * α := by ring
          _ ≤ u m := hdiv
      apply le_antisymm
      · by_contra hgt
        push Not at hgt
        set δ := (u m - α * (m : ℝ)) / 2 with hδ_def
        have hδ : 0 < δ := by linarith
        have hup := hupper δ hδ
        rw [mul_add] at hup
        have : α * δ ≤ δ := by nlinarith
        linarith
      · by_contra hlt
        push Not at hlt
        set δ := min ((α * (m : ℝ) - u m) / 2) ((m : ℝ) / 2) with hδ_def
        have hδ : 0 < δ := lt_min (by linarith) (by linarith)
        have hδm : δ < (m : ℝ) := lt_of_le_of_lt (min_le_right _ _) (by linarith)
        have hlo := hlower δ hδ hδm
        rw [mul_sub] at hlo
        have hδ1 : δ ≤ (α * (m : ℝ) - u m) / 2 := min_le_left _ _
        have : α * δ ≤ δ := by nlinarith
        linarith
  have hu_scaled : ∀ m : ℕ, Tendsto (fun i => scaled g m i) atTop (𝓝 (α * (m : ℝ))) := by
    intro m; rw [← hu_linear m]; exact hu m
  -- Step E: Ancestor comparison forces `min α (1 - α) = 0`.
  let adjTerm : ℕ → ℝ := fun r => (adjChanges g (2 ^ r) : ℝ) / ((2 ^ r : ℕ) : ℝ)
  let tailBound : ℕ → ℝ := fun k => 2 * ((∑' r, adjTerm r) - ∑ r ∈ Finset.range (k + 2), adjTerm r)
  have htail_zero : Tendsto tailBound atTop (𝓝 0) := by
    have hsum_tend : Tendsto (fun k : ℕ => ∑ r ∈ Finset.range (k + 2), adjTerm r) atTop
        (𝓝 (∑' r, adjTerm r)) :=
      hs.hasSum.tendsto_sum_nat.comp (tendsto_add_atTop_nat 2)
    have hsub :
        Tendsto (fun k : ℕ => (∑' r, adjTerm r) - ∑ r ∈ Finset.range (k + 2), adjTerm r)
          atTop (𝓝 ((∑' r, adjTerm r) - (∑' r, adjTerm r))) :=
      tendsto_const_nhds.sub hsum_tend
    simpa [tailBound] using hsub.const_mul 2
  have hmin_le_tail : ∀ k : ℕ, D₀ ≤ 2 ^ k → min α (1 - α) ≤ tailBound k := by
    intro k hk
    have hblock_lim : ∀ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        Tendsto (fun d : ℕ =>
          min ((((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                  (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ))
              (1 - (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                  (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ)))
          atTop (𝓝 (min α (1 - α))) := by
      intro m _
      have htrue_lim : Tendsto (fun d : ℕ =>
          (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
              (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ))
          atTop (𝓝 α) := by
        have hdiff_lim : Tendsto (fun d : ℕ => scaled g (m + 1) d - scaled g m d) atTop (𝓝 α) := by
          have := (hu_scaled (m + 1)).sub (hu_scaled m)
          simpa [Nat.cast_add, Nat.cast_one, mul_add, mul_one] using this
        have herr_zero : Tendsto (fun d : ℕ =>
            (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ) -
              (scaled g (m + 1) d - scaled g m d)) atTop (𝓝 0) := by
          refine squeeze_zero_norm (fun d => ?_)
            (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) (by norm_num : (1 / 2 : ℝ) < 1))
          rw [Real.norm_eq_abs]
          dsimp only [scaled]
          rw [← sub_div, ← sub_div, abs_div, abs_of_pos (by positivity : (0 : ℝ) < ((2 ^ d : ℕ) : ℝ))]
          calc |(((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                    (fun x => g x = true)).card : ℝ) -
                  ((Hcount g ((m + 1) * 2 ^ d) : ℝ) - (Hcount g (m * 2 ^ d) : ℝ))| /
                ((2 ^ d : ℕ) : ℝ)
              ≤ 1 / ((2 ^ d : ℕ) : ℝ) :=
                div_le_div_of_nonneg_right (abs_blockTrue_sub_Hcount_le_one g m d) (by positivity)
            _ = (1 / 2 : ℝ) ^ d := by rw [Nat.cast_pow, Nat.cast_ofNat, one_div_pow]
        have := herr_zero.add hdiff_lim
        simpa using this
      exact htrue_lim.min (tendsto_const_nhds.sub htrue_lim)
    have havg_lim : Tendsto (fun d : ℕ =>
        (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          min ((((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                  (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ))
              (1 - (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                  (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ))) /
        ((2 ^ k : ℕ) : ℝ)) atTop (𝓝 (min α (1 - α))) := by
      have hsum := tendsto_sum_finset _ hblock_lim
      have hcard : ((Finset.Ico (2 ^ k) (2 ^ (k + 1))).card : ℝ) = ((2 ^ k : ℕ) : ℝ) := by
        rw [Nat.card_Ico, pow_succ']
        have : 2 * 2 ^ k - 2 ^ k = 2 ^ k := by omega
        rw [this]
      have hdiv := hsum.div_const ((2 ^ k : ℕ) : ℝ)
      simp only [Finset.sum_const, nsmul_eq_mul, hcard] at hdiv
      rwa [mul_div_cancel_left₀ _ (by positivity : ((2 ^ k : ℕ) : ℝ) ≠ 0)] at hdiv
    refine le_of_tendsto havg_lim (Eventually.of_forall fun d => ?_)
    have hblock_le : ∀ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
        min ((((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ))
            (1 - (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ)) ≤
        (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
            (fun x => g x ≠ g m)).card : ℝ) / ((2 ^ d : ℕ) : ℝ) := by
      intro m _
      cases hgm : g m
      · refine (min_le_left _ _).trans ?_
        apply div_le_div_of_nonneg_right _ (by positivity)
        have : (Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x = true) =
            (Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x ≠ false) := by
          ext x; simp
        rw [this]
      · refine (min_le_right _ _).trans ?_
        have htot :
            ((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x = true)).card +
            ((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x ≠ true)).card =
            2 ^ d := by
          have := Finset.card_filter_add_card_filter_not
            (s := Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)) (fun x => g x = true)
          rw [Nat.card_Ico, show (m + 1) * 2 ^ d - m * 2 ^ d = 2 ^ d by
            rw [add_mul, one_mul, Nat.add_sub_cancel_left]] at this
          exact this
        have htotR :
            (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x = true)).card : ℝ) +
            (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter (fun x => g x ≠ true)).card : ℝ) =
            ((2 ^ d : ℕ) : ℝ) := by exact_mod_cast htot
        have h2d_ne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
        have heq :
            1 - (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                    (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ) =
            (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                (fun x => g x ≠ true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ) := by
          field_simp
          linarith
        exact heq.le
    have hsum_le_dis :
        (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
          min ((((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                  (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ))
              (1 - (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                  (fun x => g x = true)).card : ℝ) / ((2 ^ d : ℕ) : ℝ))) /
        ((2 ^ k : ℕ) : ℝ) ≤ (disagreeCount g k d : ℝ) / ((2 ^ (k + d) : ℕ) : ℝ) := by
      calc (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              min _ _) / ((2 ^ k : ℕ) : ℝ)
          ≤ (∑ m ∈ Finset.Ico (2 ^ k) (2 ^ (k + 1)),
              (((Finset.Ico (m * 2 ^ d) ((m + 1) * 2 ^ d)).filter
                (fun x => g x ≠ g m)).card : ℝ) / ((2 ^ d : ℕ) : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum hblock_le) (by positivity)
        _ = (disagreeCount g k d : ℝ) / ((2 ^ (k + d) : ℕ) : ℝ) := by
            rw [← Finset.sum_div, div_div, disagreeCount_eq_sum_blocks, Nat.cast_sum]
            congr 1
            rw [pow_add, Nat.cast_mul, mul_comm]
    have hdis_le_tail : (disagreeCount g k d : ℝ) / ((2 ^ (k + d) : ℕ) : ℝ) ≤ tailBound k := by
      have h1 := disagreeCount_div_le_sum hD₀ hk d
      have h2 : ∑ j ∈ Finset.range d, adjTerm (k + j + 2) ≤
          (∑' r, adjTerm r) - ∑ r ∈ Finset.range (k + 2), adjTerm r := by
        have hsplit :
            ∑ r ∈ Finset.range (k + 2), adjTerm r +
              ∑ j ∈ Finset.range d, adjTerm (k + j + 2) =
            ∑ r ∈ Finset.range (k + 2 + d), adjTerm r := by
          rw [Finset.sum_range_add adjTerm (k + 2) d]
          congr 1
          apply Finset.sum_congr rfl
          intro j _
          congr 1; omega
        have hle_tsum : ∑ r ∈ Finset.range (k + 2 + d), adjTerm r ≤ ∑' r, adjTerm r :=
          hs.sum_le_tsum (Finset.range (k + 2 + d)) (fun r _ => by dsimp [adjTerm]; positivity)
        linarith
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))
    exact hsum_le_dis.trans hdis_le_tail
  have hmin_le_zero : min α (1 - α) ≤ 0 := by
    refine ge_of_tendsto htail_zero ?_
    rw [Filter.eventually_atTop]
    exact ⟨D₀, fun k hk => hmin_le_tail k ((Nat.lt_two_pow_self (n := D₀)).le.trans
      (Nat.pow_le_pow_right (by norm_num) hk))⟩
  have hα_zero_or_one : α = 0 ∨ α = 1 := by
    rcases le_total α (1 - α) with hle | hle
    · rw [min_eq_left hle] at hmin_le_zero
      left; linarith
    · rw [min_eq_right hle] at hmin_le_zero
      right; linarith
  -- Step F: Deduce `Hcount g N / N → α` and contradict `h1` or `h0`.
  have hdensity_lim : Tendsto (fun N : ℕ => (Hcount g N : ℝ) / (N : ℝ)) atTop (𝓝 α) :=
    tendsto_Hcount_div_of_scaled hu1_le_one hu_scaled
  rcases hα_zero_or_one with hα0 | hα1
  · rw [hα0] at hdensity_lim
    obtain ⟨δ, hδ, hfreq⟩ := h1
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp (hdensity_lim.eventually (Iio_mem_nhds hδ))
    obtain ⟨N, hN, hcard⟩ := hfreq (max N₀ 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hlt := hN₀ N ((le_max_left _ _).trans hN)
    rw [← Hcount_eq_range_true] at hcard
    have hge : δ ≤ (Hcount g N : ℝ) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hcard
    linarith
  · rw [hα1] at hdensity_lim
    obtain ⟨δ, hδ, hfreq⟩ := h0
    obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp
      (hdensity_lim.eventually (Ioi_mem_nhds (by linarith : 1 - δ < 1)))
    obtain ⟨N, hN, hcard⟩ := hfreq (max N₀ 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hgt := hN₀ N ((le_max_left _ _).trans hN)
    have hcomp :
        ((Finset.range N).filter (fun i => g (i + 1) = true)).card +
        ((Finset.range N).filter (fun i => g (i + 1) = false)).card = N := by
      have hnot : (Finset.range N).filter (fun i => g (i + 1) = false) =
          (Finset.range N).filter (fun i => ¬(g (i + 1) = true)) := by
        ext i; simp
      rw [hnot]
      simpa using Finset.card_filter_add_card_filter_not (s := Finset.range N)
        (fun i => g (i + 1) = true)
    rw [← Hcount_eq_range_true] at hcomp
    have hcompR : (Hcount g N : ℝ) +
        (((Finset.range N).filter (fun i => g (i + 1) = false)).card : ℝ) = (N : ℝ) := by
      exact_mod_cast hcomp
    have hle : (Hcount g N : ℝ) / (N : ℝ) ≤ 1 - δ := by
      rw [div_le_iff₀ hN_pos]
      linarith
    linarith

/-- Boolean indicator of whether a natural number reaches `1` under Collatz iteration. -/
noncomputable def reachesOneBool (n : ℕ) : Bool := by
  classical exact decide (ReachesOne n)

private lemma reachesOneBool_eq_true_iff (n : ℕ) :
    reachesOneBool n = true ↔ ReachesOne n := by
  unfold reachesOneBool
  by_cases h : ReachesOne n <;> simp [h]

private lemma reachesOneBool_eq_false_iff (n : ℕ) :
    reachesOneBool n = false ↔ ¬ReachesOne n := by
  unfold reachesOneBool
  by_cases h : ReachesOne n <;> simp [h]

private lemma reachesOne_shortcutStep_iff (x : ℕ) :
    ReachesOne (shortcutStep x) ↔ ReachesOne x := by
  by_cases he : Even x
  · have hstep : shortcutStep x = collatzStep^[1] x := by
      simp [shortcutStep, collatzStep, he]
    rw [hstep]
    exact reachesOne_iff_iterate 1 x
  · have hodd : x % 2 = 1 := by rw [Nat.even_iff] at he; omega
    have hstep : shortcutStep x = collatzStep^[2] x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, Function.iterate_succ_apply', Function.iterate_one]
      have h1 : collatzStep x = 3 * x + 1 := by unfold collatzStep; rw [ite_eq_right he]
      have he2 : Even (3 * x + 1) := by rw [Nat.even_iff]; omega
      rw [h1, collatzStep, ite_eq_left he2, shortcutStep, ite_eq_right he]
    rw [hstep]
    exact reachesOne_iff_iterate 2 x

/-- The Collatz reach-one indicator has no defects at positive integers. -/
theorem reachesOneBool_finDefect : FinDefect reachesOneBool 1 := by
  intro x _
  unfold reachesOneBool
  have hiff := reachesOne_shortcutStep_iff x
  by_cases h : ReachesOne x
  · have h' : ReachesOne (shortcutStep x) := hiff.mpr h
    simp [h, h']
  · have h' : ¬ReachesOne (shortcutStep x) := fun hs => h (hiff.mp hs)
    simp [h, h']

/-- If the Collatz conjecture fails (equivalently, `¬(NoNontrivialCycle ∧ NoDivergentOrbit)`),
then by Mazur's predecessor-density theorem both reach-one and non-reach-one sets have
positive upper density. -/
theorem reachesOneBool_both_pos_upper_density_of_not_collatz
    (hpred : PositiveUnitPredecessorMass)
    (hbad : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit)) :
    HasPosUpperDensity reachesOneBool true ∧ HasPosUpperDensity reachesOneBool false := by
  classical
  have hnot_all : ¬ ∀ n : ℕ, n > 0 → ∃ m, collatzStep^[m] n = 1 :=
    fun hall => hbad (open_steps_of_collatz hall)
  push Not at hnot_all
  obtain ⟨n₀, hn₀, hfail⟩ := hnot_all
  have hnot_reach : ¬ReachesOne n₀ := by
    rintro ⟨m, hm⟩
    exact hfail m hm
  constructor
  · obtain ⟨δ, hδ, N₀, hmass⟩ := hpred 1 (by decide) (by decide)
    apply HasPosLowerDensity.toUpper
    refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
    rcases N with _ | N'
    · simp
    · have hN_pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
      have h := hmass (N' + 1) hN
      unfold predecessorFraction positiveStartsFraction at h
      have hmul := (le_div_iff₀ hN_pos).mp h
      refine hmul.trans_eq (congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_))
      ext i
      simp only [Finset.mem_filter, reachesOneBool_eq_true_iff, ReachesOne]
  · obtain ⟨δ, hδ, N₀, hmass⟩ :=
      badStartFraction_eventually_lower_bound hpred hn₀ hnot_reach
    apply HasPosLowerDensity.toUpper
    refine ⟨δ, hδ, N₀, fun N hN => ?_⟩
    rcases N with _ | N'
    · simp
    · have hN_pos : (0 : ℝ) < ((N' + 1 : ℕ) : ℝ) := by positivity
      have h := hmass (N' + 1) hN
      unfold badStartFraction positiveStartsFraction at h
      have hmul := (le_div_iff₀ hN_pos).mp h
      refine hmul.trans_eq (congrArg (fun n : ℕ => (n : ℝ)) (congrArg Finset.card ?_))
      ext i
      simp only [Finset.mem_filter, reachesOneBool_eq_false_iff]

end CollatzConjecture.AffineCriterion
