import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.BlockConv
import SelectedResults.Proofs.AffineRank.HartCriterion.Energy

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionRefresh`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- Block amplification: for `m = 10 * (A + 2)` and sufficiently large `n`, `tritTV G n D r`
decays as `O_{D, A}((n + 1)^{-(A + 1)})` uniformly across the band `r ∈ [n - H, n + k)`. -/
theorem tritTV_band_bound (D k A : ℕ) [NeZero D] (hD : D % 2 = 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
      let m := 10 * (A + 2)
      let l := n / 16 ^ m
      let H := l / 32
      let G := 4 * n + 1
      H < n ∧ k ≤ H ∧
      ∀ r ∈ Finset.Ico (n - H) (n + k),
        tritTV G n D r ≤ C / ((n + 1 : ℕ) : ℝ) ^ (A + 1) := by
  let m := 10 * (A + 2)
  have hm_pos : 1 ≤ m := by omega
  let C_E : ℝ := 12 * (D : ℝ) + 5000000
  have hCE_pos : 0 < C_E := by positivity
  let C_1 : ℝ := 50 * C_E
  have hC1_pos : 0 < C_1 := by positivity
  let C_amp : ℝ := (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) * (2 : ℝ) ^ (A + 1)
  refine ⟨C_amp, by positivity, max (2 * 16 ^ m) (16 ^ m * max 100000 (32 * (k + 1))), ?_⟩
  intro n hn
  have h16m_pos : 0 < 16 ^ m := by positivity
  let l := n / 16 ^ m
  let H := l / 32
  let G := 4 * n + 1
  have hn1 : 2 * 16 ^ m ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 16 ^ m * max 100000 (32 * (k + 1)) ≤ n := le_trans (le_max_right _ _) hn
  have hl_ge : max 100000 (32 * (k + 1)) ≤ l :=
    (Nat.le_div_iff_mul_le h16m_pos).mpr (by rw [mul_comm]; exact hn2)
  have hl_big : 100000 ≤ l := le_trans (le_max_left _ _) hl_ge
  have hk_le_H : k ≤ H := by
    have : 32 * (k + 1) ≤ l := le_trans (le_max_right _ _) hl_ge
    omega
  have hl_le_n : l ≤ n := Nat.div_le_self n (16 ^ m)
  have hH_lt_n : H < n := by omega
  refine ⟨hH_lt_n, hk_le_H, ?_⟩
  intro r hr
  rw [Finset.mem_Ico] at hr
  have hr_lo : n - H ≤ r := hr.1
  have hr_hi : r < n + k := hr.2
  let li : Fin m → ℕ := fun i => 16 ^ i.val * l
  have hli_ge : ∀ i : Fin m, l ≤ li i := fun i => by
    dsimp only [li]
    calc l = 1 * l := (one_mul l).symm
      _ ≤ 16 ^ i.val * l := Nat.mul_le_mul_right l (Nat.one_le_pow _ _ (by norm_num))
  have hli_bound : ∀ i : Fin m, 16 * li i ≤ n := fun i => by
    dsimp only [li]
    have hi : i.val + 1 ≤ m := i.isLt
    calc 16 * (16 ^ i.val * l) = 16 ^ (i.val + 1) * l := by rw [pow_succ']; ring
      _ ≤ 16 ^ m * l := Nat.mul_le_mul_right l (Nat.pow_le_pow_right (by norm_num) hi)
      _ ≤ n := Nat.mul_div_le n (16 ^ m)
  have hex_d : ∀ i : Fin m, ∃ d ∈ Finset.Icc (li i / 10) (li i / 8),
      (tritTV G (li i) D (li i + d + r - n)) ^ 2 ≤ C_1 / (fifthRoot l : ℝ) := by
    intro i
    have hli_big : 100000 ≤ li i := le_trans hl_big (hli_ge i)
    have hH_le_li : 32 * H ≤ li i := by
      have : 32 * H ≤ l := by dsimp only [H]; omega
      have := hli_ge i
      omega
    set I := Finset.Icc (li i / 10) (li i / 8)
    have hI_card : li i / 50 ≤ I.card := by
      rw [Nat.card_Icc]; omega
    have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
    have hsum_I :
        ∑ d ∈ I, (tritTV G (li i) D (li i + d + r - n)) ^ 2 ≤
          ∑ u ∈ Finset.range (6 * li i / 5), (tritTV G (li i) D u) ^ 2 := by
      have himg : I.image (fun d => li i + d + r - n) ⊆ Finset.range (6 * li i / 5) := by
        intro u hu
        rcases Finset.mem_image.mp hu with ⟨d, hd, rfl⟩
        rw [Finset.mem_Icc] at hd
        rw [Finset.mem_range]
        omega
      have hinj : Set.InjOn (fun d => li i + d + r - n) (I : Set ℕ) := by
        intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_coe, Finset.mem_Icc] at hd₁ hd₂
        dsimp only at heq
        omega
      have hsum_eq : ∑ d ∈ I, (tritTV G (li i) D (li i + d + r - n)) ^ 2 =
          ∑ u ∈ I.image (fun d => li i + d + r - n), (tritTV G (li i) D u) ^ 2 :=
        (Finset.sum_image (f := fun u => (tritTV G (li i) D u) ^ 2)
          (fun d₁ hd₁ d₂ hd₂ heq => hinj hd₁ hd₂ heq)).symm
      rw [hsum_eq]
      exact Finset.sum_le_sum_of_subset_of_nonneg himg (fun _ _ _ => sq_nonneg _)
    have h8 : ∑ u ∈ Finset.range (6 * li i / 5), (tritTV G (li i) D u) ^ 2 ≤
        C_E * (fifthRoot (li i) : ℝ) ^ 4 := by
      have hGl : 3 * li i < G := by have := hli_bound i; omega
      exact tritTV_sq_sum_bound (by omega : 4 ≤ G) hGl (by omega : 3125 ≤ li i)
    have havg : ∃ d ∈ I, (I.card : ℝ) * (tritTV G (li i) D (li i + d + r - n)) ^ 2 ≤
        C_E * (fifthRoot (li i) : ℝ) ^ 4 := by
      by_contra hall
      push Not at hall
      have hlt : ∑ _d ∈ I, C_E * (fifthRoot (li i) : ℝ) ^ 4 <
          ∑ d ∈ I, (I.card : ℝ) * (tritTV G (li i) D (li i + d + r - n)) ^ 2 :=
        Finset.sum_lt_sum_of_nonempty hI_ne (fun d hd => hall d hd)
      rw [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum] at hlt
      have hcard_pos : (0 : ℝ) < (I.card : ℝ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hI_ne)
      have hgt : C_E * (fifthRoot (li i) : ℝ) ^ 4 <
          ∑ d ∈ I, (tritTV G (li i) D (li i + d + r - n)) ^ 2 :=
        lt_of_mul_lt_mul_left hlt hcard_pos.le
      exact not_lt.mpr (hsum_I.trans h8) hgt
    obtain ⟨d, hdI, hd_le⟩ := havg
    refine ⟨d, hdI, ?_⟩
    have hMi_ge : fifthRoot l ≤ fifthRoot (li i) := fifthRoot_mono (hli_ge i)
    have hM0_pos : (0 : ℝ) < (fifthRoot l : ℝ) := by
      have : 1 ≤ fifthRoot l := le_fifthRoot_of_pow_le (by omega)
      exact_mod_cast (show 0 < fifthRoot l by omega)
    have hMi_pos : (0 : ℝ) < (fifthRoot (li i) : ℝ) :=
      lt_of_lt_of_le hM0_pos (by exact_mod_cast hMi_ge)
    have hI_ge_R : (fifthRoot (li i) : ℝ) ^ 5 / 50 ≤ (I.card : ℝ) := by
      have h1 : (fifthRoot (li i)) ^ 5 ≤ li i := fifthRoot_pow_le (li i)
      have h3 : (fifthRoot (li i)) ^ 5 ≤ 50 * I.card := by
        rw [Nat.card_Icc] at hI_card ⊢
        omega
      have hR : ((fifthRoot (li i) : ℝ) ^ 5) ≤ 50 * (I.card : ℝ) := by exact_mod_cast h3
      linarith
    have hdiv1 : (tritTV G (li i) D (li i + d + r - n)) ^ 2 ≤ C_1 / (fifthRoot (li i) : ℝ) := by
      rw [le_div_iff₀ hMi_pos]
      have hM4_pos : (0 : ℝ) < (fifthRoot (li i) : ℝ) ^ 4 := by positivity
      have hmul : ((fifthRoot (li i) : ℝ) ^ 5 / 50) * (tritTV G (li i) D (li i + d + r - n)) ^ 2 ≤
          C_E * (fifthRoot (li i) : ℝ) ^ 4 :=
        (mul_le_mul_of_nonneg_right hI_ge_R (sq_nonneg _)).trans hd_le
      have hmul2 : (fifthRoot (li i) : ℝ) ^ 4 *
            ((tritTV G (li i) D (li i + d + r - n)) ^ 2 * (fifthRoot (li i) : ℝ)) ≤
          (fifthRoot (li i) : ℝ) ^ 4 * C_1 := by
        have hrew1 : (fifthRoot (li i) : ℝ) ^ 4 *
              ((tritTV G (li i) D (li i + d + r - n)) ^ 2 * (fifthRoot (li i) : ℝ)) =
            50 * (((fifthRoot (li i) : ℝ) ^ 5 / 50) * (tritTV G (li i) D (li i + d + r - n)) ^ 2) := by
          ring
        have hrew2 : (fifthRoot (li i) : ℝ) ^ 4 * C_1 = 50 * (C_E * (fifthRoot (li i) : ℝ) ^ 4) := by
          dsimp only [C_1]; ring
        rw [hrew1, hrew2]
        exact mul_le_mul_of_nonneg_left hmul (by norm_num)
      exact le_of_mul_le_mul_left hmul2 hM4_pos
    exact hdiv1.trans (div_le_div_of_nonneg_left hC1_pos.le hM0_pos (by exact_mod_cast hMi_ge))
  choose d hd_mem hd_bound using hex_d
  let B : BlockSpec n m :=
    { a := fun i => n - d i - li i
      l := li
      hfit := fun i => by
        have hdi := (Finset.mem_Icc.mp (hd_mem i)).2
        have hbi := hli_bound i
        omega
      hdisj := fun i j hij => by
        have hdi := Finset.mem_Icc.mp (hd_mem i)
        have hdj := Finset.mem_Icc.mp (hd_mem j)
        have hbi := hli_bound i
        have hbj := hli_bound j
        have hstep : ∀ u v : Fin m, u.val < v.val → 16 * li u ≤ li v := fun u v huv => by
          dsimp only [li]
          have : u.val + 1 ≤ v.val := huv
          calc 16 * (16 ^ u.val * l) = 16 ^ (u.val + 1) * l := by rw [pow_succ']; ring
            _ ≤ 16 ^ v.val * l := Nat.mul_le_mul_right l (Nat.pow_le_pow_right (by norm_num) this)
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
        · right
          have h16 := hstep i j hlt
          have hli_big : 100000 ≤ li i := le_trans hl_big (hli_ge i)
          omega
        · left
          have h16 := hstep j i hgt
          have hlj_big : 100000 ≤ li j := le_trans hl_big (hli_ge j)
          omega }
  have ha_le : ∀ i : Fin m, B.a i ≤ r := fun i => by
    dsimp only [B]
    have hdi := (Finset.mem_Icc.mp (hd_mem i)).2
    have hli_big := hli_ge i
    have hbi := hli_bound i
    omega
  have hr_eq : ∀ i : Fin m, r - B.a i = li i + d i + r - n := fun i => by
    dsimp only [B]
    have hdi := (Finset.mem_Icc.mp (hd_mem i)).2
    have hbi := hli_bound i
    omega
  have h9 := tritTV_le_prod_blocks (G := G) (n := n) (D := D) (m := m) hD (by omega) hm_pos B r ha_le
  have hM0_pos : (0 : ℝ) < (fifthRoot l : ℝ) := by
    have : 1 ≤ fifthRoot l := le_fifthRoot_of_pow_le (by omega)
    exact_mod_cast (show 0 < fifthRoot l by omega)
  have hsq : (tritTV G n D r) ^ 2 ≤ ((C_1 ^ 5 / (fifthRoot l : ℝ) ^ 5) ^ (A + 2)) ^ 2 := by
    have h1 : (tritTV G n D r) ^ 2 ≤ (∏ i : Fin m, tritTV G (li i) D (r - B.a i)) ^ 2 :=
      pow_le_pow_left₀ (tritTV_nonneg G n D r) h9 2
    rw [← Finset.prod_pow] at h1
    have h2 : ∏ i : Fin m, (tritTV G (li i) D (r - B.a i)) ^ 2 ≤
        ∏ _i : Fin m, (C_1 / (fifthRoot l : ℝ)) := by
      have hall : ∀ s : Finset (Fin m),
          ∏ i ∈ s, (tritTV G (li i) D (r - B.a i)) ^ 2 ≤
            ∏ _i ∈ s, (C_1 / (fifthRoot l : ℝ)) := by
        intro s
        refine Finset.induction_on s (by simp) ?_
        intro a s ha ih
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        have ha_le' : (tritTV G (li a) D (r - B.a a)) ^ 2 ≤ C_1 / (fifthRoot l : ℝ) := by
          rw [hr_eq a]; exact hd_bound a
        exact mul_le_mul ha_le' ih
          (Finset.prod_nonneg (fun _ _ => sq_nonneg _)) (by positivity)
      exact hall Finset.univ
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h2
    have hpow : (C_1 / (fifthRoot l : ℝ)) ^ m =
        ((C_1 ^ 5 / (fifthRoot l : ℝ) ^ 5) ^ (A + 2)) ^ 2 := by
      have hm_eq : m = 5 * (A + 2) * 2 := by dsimp only [m]; ring
      rw [hm_eq, pow_mul, pow_mul, div_pow]
    exact (h1.trans h2).trans (le_of_eq hpow)
  have htrit_le : tritTV G n D r ≤ (C_1 ^ 5 / (fifthRoot l : ℝ) ^ 5) ^ (A + 2) := by
    have hrhs_nn : 0 ≤ (C_1 ^ 5 / (fifthRoot l : ℝ) ^ 5) ^ (A + 2) := by positivity
    rw [← Real.sqrt_sq (tritTV_nonneg G n D r), ← Real.sqrt_sq hrhs_nn]
    exact Real.sqrt_le_sqrt hsq
  have hl_pos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h32 : (l : ℝ) ≤ 32 * (fifthRoot l : ℝ) ^ 5 := by
    exact_mod_cast l_le_32_mul_fifthRoot_pow (by omega)
  have hl_low : (n : ℝ) ≤ 2 * (16 : ℝ) ^ m * (l : ℝ) := by
    have hdiv : n < 16 ^ m * (l + 1) := by
      have := Nat.lt_mul_div_succ n h16m_pos
      simpa [l] using this
    have h2 : l + 1 ≤ 2 * l := by omega
    have h3 : n ≤ 16 ^ m * (2 * l) := le_trans hdiv.le (Nat.mul_le_mul_left _ h2)
    have hR : (n : ℝ) ≤ ((16 ^ m * (2 * l) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at hR
    linarith
  have hratio : C_1 ^ 5 / (fifthRoot l : ℝ) ^ 5 ≤ 64 * (16 : ℝ) ^ m * C_1 ^ 5 / (n : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hn_pos]
    have hn_le : (n : ℝ) ≤ 64 * (16 : ℝ) ^ m * (fifthRoot l : ℝ) ^ 5 := by
      calc (n : ℝ) ≤ 2 * (16 : ℝ) ^ m * (l : ℝ) := hl_low
        _ ≤ 2 * (16 : ℝ) ^ m * (32 * (fifthRoot l : ℝ) ^ 5) :=
            mul_le_mul_of_nonneg_left h32 (by positivity)
        _ = 64 * (16 : ℝ) ^ m * (fifthRoot l : ℝ) ^ 5 := by ring
    calc C_1 ^ 5 * (n : ℝ)
        ≤ C_1 ^ 5 * (64 * (16 : ℝ) ^ m * (fifthRoot l : ℝ) ^ 5) :=
          mul_le_mul_of_nonneg_left hn_le (by positivity)
      _ = 64 * (16 : ℝ) ^ m * C_1 ^ 5 * (fifthRoot l : ℝ) ^ 5 := by ring
  have hstep1 : tritTV G n D r ≤ (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) / (n : ℝ) ^ (A + 2) := by
    calc tritTV G n D r
        ≤ (C_1 ^ 5 / (fifthRoot l : ℝ) ^ 5) ^ (A + 2) := htrit_le
      _ ≤ (64 * (16 : ℝ) ^ m * C_1 ^ 5 / (n : ℝ)) ^ (A + 2) :=
          pow_le_pow_left₀ (by positivity) hratio (A + 2)
      _ = (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) / (n : ℝ) ^ (A + 2) := div_pow _ _ _
  have hn1_le : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
    push_cast
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
    linarith
  have hpow_cmp : ((n + 1 : ℕ) : ℝ) ^ (A + 1) ≤ (2 : ℝ) ^ (A + 1) * (n : ℝ) ^ (A + 2) := by
    have h1 : ((n + 1 : ℕ) : ℝ) ^ (A + 1) ≤ (2 : ℝ) ^ (A + 1) * (n : ℝ) ^ (A + 1) := by
      rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn1_le (A + 1)
    have h2 : (n : ℝ) ^ (A + 1) ≤ (n : ℝ) ^ (A + 2) := by
      have h1n : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
      rw [pow_succ]
      exact le_mul_of_one_le_right (by positivity) h1n
    exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
  calc tritTV G n D r
      ≤ (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) / (n : ℝ) ^ (A + 2) := hstep1
    _ ≤ C_amp / ((n + 1 : ℕ) : ℝ) ^ (A + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        dsimp only [C_amp]
        have hpos : 0 ≤ (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) := by positivity
        calc (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) * ((n + 1 : ℕ) : ℝ) ^ (A + 1)
            ≤ (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) * ((2 : ℝ) ^ (A + 1) * (n : ℝ) ^ (A + 2)) :=
              mul_le_mul_of_nonneg_left hpow_cmp hpos
          _ = (64 * (16 : ℝ) ^ m * C_1 ^ 5) ^ (A + 2) * (2 : ℝ) ^ (A + 1) * (n : ℝ) ^ (A + 2) := by
              ring

/-- Top-down trit replacement telescoping from `a` up to `b` (`a ≤ b`). -/
theorem top_down_trit_telescope {G n D a b : ℕ} [NeZero D] (hab : a ≤ b) :
    ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ b),
        |capHist G n D b s d z -
          capHist G n D a s d (zmodThreeProjLe hab z) / (3 : ℝ) ^ (b - a)| ≤
      ∑ r ∈ Finset.Ico a b, tritTV G n D r := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [Nat.sub_self, pow_zero, div_one, Finset.Ico_self, Finset.sum_empty]
    apply le_of_eq
    apply Finset.sum_eq_zero; intro s _
    apply Finset.sum_eq_zero; intro d _
    apply Finset.sum_eq_zero; intro z _
    rw [zmodThreeProjLe_refl, sub_self, abs_zero]
  | succ m ih =>
    have : NeZero (3 ^ (m + 1)) := ⟨by positivity⟩
    by_cases hEq : a = m + 1
    · subst hEq
      simp only [Nat.sub_self, pow_zero, div_one, Finset.Ico_self, Finset.sum_empty]
      apply le_of_eq
      apply Finset.sum_eq_zero; intro s _
      apply Finset.sum_eq_zero; intro d _
      apply Finset.sum_eq_zero; intro z _
      rw [zmodThreeProjLe_refl, sub_self, abs_zero]
    · have ham : a ≤ m := by omega
      have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hm_not : m ∉ Finset.Ico a m := by simp
      rw [hIco, Finset.sum_insert hm_not]
      have h1 :
          ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (m + 1)),
            |capHist G n D (m + 1) s d z -
              capHist G n D a s d (zmodThreeProjLe hab z) / (3 : ℝ) ^ (m + 1 - a)| ≤
          (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (m + 1)),
            |capHist G n D m s d (zmodThreeProj m z) / 3 -
              capHist G n D a s d (zmodThreeProjLe hab z) / (3 : ℝ) ^ (m + 1 - a)|) +
          tritTV G n D m := by
        unfold tritTV tritTVOn capHist
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro s _
        apply Finset.sum_le_sum; intro d _
        apply Finset.sum_le_sum; intro z _
        have htri := abs_sub_le
          (capHistOn G n D (m + 1) (fun _ => True) s d z)
          (capHistOn G n D m (fun _ => True) s d (zmodThreeProj m z) / 3)
          (capHistOn G n D a (fun _ => True) s d (zmodThreeProjLe hab z) / (3 : ℝ) ^ (m + 1 - a))
        linarith
      have hfib :
          ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (m + 1)),
            |capHist G n D m s d (zmodThreeProj m z) / 3 -
              capHist G n D a s d (zmodThreeProjLe hab z) / (3 : ℝ) ^ (m + 1 - a)| =
          ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ m),
            |capHist G n D m s d z₀ -
              capHist G n D a s d (zmodThreeProjLe ham z₀) / (3 : ℝ) ^ (m - a)| := by
        have : NeZero (3 ^ m) := ⟨by positivity⟩
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro d _
        rw [← Finset.sum_fiberwise_of_maps_to (g := zmodThreeProj m)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro z₀ _
        have hconst :
            ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProj m z = z₀),
              |capHist G n D m s d (zmodThreeProj m z) / 3 -
                capHist G n D a s d (zmodThreeProjLe hab z) / (3 : ℝ) ^ (m + 1 - a)| =
            ∑ _z ∈ Finset.univ.filter (fun z => zmodThreeProj m z = z₀),
              |capHist G n D m s d z₀ -
                capHist G n D a s d (zmodThreeProjLe ham z₀) / (3 : ℝ) ^ (m - a)| / 3 := by
          apply Finset.sum_congr rfl; intro z hz
          have hzz : zmodThreeProj m z = z₀ := (Finset.mem_filter.mp hz).2
          have hproj : zmodThreeProjLe hab z = zmodThreeProjLe ham z₀ := by
            rw [← hzz]
            exact (zmodThreeProjLe_comp ham (Nat.le_succ m) z).symm
          rw [hzz, hproj, show m + 1 - a = (m - a) + 1 by omega, pow_succ']
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 3), ← abs_div]
          congr 1
          ring
        rw [hconst, Finset.sum_const, card_fiber_zmodThreeProj m z₀, nsmul_eq_mul]
        ring
      rw [hfib] at h1
      linarith [ih ham]

/-- Explicit inverse of `3` in `ZMod D` when `D % 3 ≠ 0`. -/
def threeInvMod (D : ℕ) : ZMod D :=
  if D % 3 = 1 then (((2 * D + 1) / 3 : ℕ) : ZMod D) else (((D + 1) / 3 : ℕ) : ZMod D)

theorem three_mul_threeInvMod {D : ℕ} (hD3 : D % 3 ≠ 0) :
    (3 : ZMod D) * threeInvMod D = 1 := by
  unfold threeInvMod
  by_cases h1 : D % 3 = 1
  · rw [ite_eq_left h1]
    have hmul : 3 * ((2 * D + 1) / 3) = 2 * D + 1 := by omega
    calc (3 : ZMod D) * (((2 * D + 1) / 3 : ℕ) : ZMod D)
        = ((3 * ((2 * D + 1) / 3) : ℕ) : ZMod D) := by push_cast; rfl
      _ = ((2 * D + 1 : ℕ) : ZMod D) := by rw [hmul]
      _ = 2 * (D : ZMod D) + 1 := by push_cast; rfl
      _ = 1 := by simp
  · rw [ite_eq_right h1]
    have h2 : D % 3 = 2 := by omega
    have hmul : 3 * ((D + 1) / 3) = D + 1 := by omega
    calc (3 : ZMod D) * (((D + 1) / 3 : ℕ) : ZMod D)
        = ((3 * ((D + 1) / 3) : ℕ) : ZMod D) := by push_cast; rfl
      _ = ((D + 1 : ℕ) : ZMod D) := by rw [hmul]
      _ = (D : ZMod D) + 1 := by push_cast; rfl
      _ = 1 := by simp

theorem isUnit_three_zmod {D : ℕ} (hD3 : D % 3 ≠ 0) : IsUnit (3 : ZMod D) :=
  isUnit_iff_exists_inv.mpr ⟨threeInvMod D, three_mul_threeInvMod hD3⟩

/-- Subset-sum coverage on `ZMod D`: sums of `D - 1` units hit every element of `ZMod D`. -/
theorem subset_sum_units_surj {D : ℕ} [NeZero D] (u : Fin (D - 1) → ZMod D)
    (hu : ∀ i, IsUnit (u i)) :
    ∀ x : ZMod D, ∃ b : Fin (D - 1) → Bool, (∑ i : Fin (D - 1), if b i then u i else 0) = x := by
  have hDpos : 1 ≤ D := NeZero.one_le
  have hcard : ∀ k (hk : k ≤ D - 1),
      k + 1 ≤ ((Finset.univ : Finset (Fin k → Bool)).image
        (fun b => ∑ i : Fin k, if b i then u ⟨i.val, by omega⟩ else 0)).card := by
    intro k
    induction k with
    | zero =>
      intro _
      simp
    | succ k ih =>
      intro hk
      set S_k := (Finset.univ : Finset (Fin k → Bool)).image
        (fun b => ∑ i : Fin k, if b i then u ⟨i.val, by omega⟩ else 0)
      set S_k1 := (Finset.univ : Finset (Fin (k + 1) → Bool)).image
        (fun b => ∑ i : Fin (k + 1), if b i then u ⟨i.val, by omega⟩ else 0)
      have hIH : k + 1 ≤ S_k.card := ih (by omega)
      set u_last : ZMod D := u ⟨k, by omega⟩
      have hsub1 : S_k ⊆ S_k1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨b, _, rfl⟩
        refine Finset.mem_image.mpr ⟨Fin.snoc b false, Finset.mem_univ _, ?_⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
        apply Finset.sum_congr rfl; intro i _
        rw [Fin.snoc_castSucc]; rfl
      have hsub2 : S_k.image (fun y => y + u_last) ⊆ S_k1 := by
        intro y hy
        rcases Finset.mem_image.mp hy with ⟨z, hz, rfl⟩
        rcases Finset.mem_image.mp hz with ⟨b, _, rfl⟩
        refine Finset.mem_image.mpr ⟨Fin.snoc b true, Finset.mem_univ _, ?_⟩
        rw [Fin.sum_univ_castSucc, Fin.snoc_last]
        simp only [↓reduceIte]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        rw [Fin.snoc_castSucc]; rfl
      have h0_mem : (0 : ZMod D) ∈ S_k := by
        refine Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, ?_⟩
        simp
      by_cases hstrict : ∃ z ∈ S_k, z + u_last ∉ S_k
      · rcases hstrict with ⟨z, hz, hnot⟩
        have hmem_k1 : z + u_last ∈ S_k1 := hsub2 (Finset.mem_image_of_mem _ hz)
        have hcard_lt : S_k.card < S_k1.card :=
          Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨hsub1, fun heq => hnot (heq ▸ hmem_k1)⟩)
        omega
      · push Not at hstrict
        have hmul_mem : ∀ m : ℕ, (m : ZMod D) * u_last ∈ S_k := by
          intro m
          induction m with
          | zero => simpa using h0_mem
          | succ m ihm =>
            push_cast
            rw [add_mul, one_mul]
            exact hstrict _ ihm
        have huniv : S_k = Finset.univ := by
          ext y
          simp only [Finset.mem_univ, iff_true]
          obtain ⟨v, hv⟩ := hu ⟨k, by omega⟩
          have hy : y = ((y * (v⁻¹ : (ZMod D)ˣ)).val : ZMod D) * u_last := by
            dsimp only [u_last]
            rw [ZMod.natCast_zmod_val, ← hv, mul_assoc, Units.inv_mul, mul_one]
          rw [hy]
          exact hmul_mem _
        have hD_le : D ≤ S_k1.card := by
          calc D = (Finset.univ : Finset (ZMod D)).card := (ZMod.card D).symm
            _ = S_k.card := by rw [huniv]
            _ ≤ S_k1.card := Finset.card_le_card hsub1
        omega
  set S_full := (Finset.univ : Finset (Fin (D - 1) → Bool)).image
    (fun b => ∑ i : Fin (D - 1), if b i then u i else 0)
  have hfull : S_full = Finset.univ := by
    apply Finset.eq_univ_of_card
    have h1 : (D - 1) + 1 ≤ S_full.card := by
      simpa [S_full] using hcard (D - 1) le_rfl
    have h3 : S_full.card ≤ D := by
      have := Finset.card_le_univ S_full
      rwa [ZMod.card] at this
    rw [ZMod.card]
    omega
  intro x
  have hx : x ∈ S_full := by rw [hfull]; exact Finset.mem_univ x
  rcases Finset.mem_image.mp hx with ⟨b, _, hb⟩
  exact ⟨b, hb⟩

theorem le_two_pow_pred (D : ℕ) (hD : 1 ≤ D) : D ≤ 2 ^ (D - 1) := by
  induction D with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero => norm_num
    | succ r =>
      have h1 := ih (by omega)
      simp only [Nat.add_sub_cancel] at h1 ⊢
      rw [pow_succ']
      omega

/-- Marginal histogram without the `D`-residue: `P_u^{noD}(s, z)`. -/
noncomputable def capHistNoD (G l u : ℕ) (s : ℕ) (z : ZMod (3 ^ u)) : ℝ :=
  ∑ w ∈ Finset.univ.filter (fun w : Fin l → Fin G =>
      gapSum (toWord w) = s ∧ wordBMod (3 ^ u) (toWord w) = z),
    capWordProb G l w

theorem sum_capHist_D (G l D u : ℕ) [NeZero D] (s : ℕ) (z : ZMod (3 ^ u)) :
    ∑ d : ZMod D, capHist G l D u s d z = capHistNoD G l u s z := by
  unfold capHist capHistOn capHistNoD
  rw [← Finset.sum_biUnion]
  · congr 1; ext w; simp
  · intro d₁ _ d₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
    exact hne (hw₁.2.1.symm.trans hw₂.2.1)

/-- Pair-swap mod-`D` refresh bound for `D = 1` (trivial: zero error). -/
theorem modD_refresh_one (G n H : ℕ) :
    ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod 1, ∑ z : ZMod (3 ^ (n - H)),
        |capHist G n 1 (n - H) s d z - capHistNoD G n (n - H) s z / (1 : ℝ)| = 0 := by
  apply Finset.sum_eq_zero; intro s _
  apply Finset.sum_eq_zero; intro d _
  apply Finset.sum_eq_zero; intro z _
  have h1 : capHistNoD G n (n - H) s z = capHist G n 1 (n - H) s d z := by
    rw [← sum_capHist_D G n 1 (n - H) s z]
    have huniv : (Finset.univ : Finset (ZMod 1)) = {d} := by
      ext x
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim x d
    rw [huniv, Finset.sum_singleton]
  rw [h1, div_one, sub_self, abs_zero]

/-- Pair-swap mod-`D` refresh bound for `D ≥ 2` coprime to `6`:
`∑_{s, d, z} |P_{n-H}(s, d, z) - P_{n-H}^{noD}(s, z) / D| ≤ 2 * (1 - D / 8^(D-1))^K`
where `K = H / (2 * (D - 1))`. -/
theorem modD_refresh_bound {G n H D : ℕ} [NeZero D] (hD2 : 2 ≤ D) (hDodd : D % 2 = 1)
    (hD3 : D % 3 ≠ 0) (hG4 : 4 ≤ G) (hHn : H ≤ n) :
    ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n - H)),
        |capHist G n D (n - H) s d z - capHistNoD G n (n - H) s z / (D : ℝ)| ≤
      2 * (1 - (D : ℝ) / (8 : ℝ) ^ (D - 1)) ^ (H / (2 * (D - 1))) := by
  classical
  have hG1 : 1 ≤ G := by omega
  let base := n - H
  have : NeZero (3 ^ base) := ⟨by positivity⟩
  let K := H / (2 * (D - 1))
  let tailStart := base + 2 * (K * (D - 1))
  have h2KD : 2 * (K * (D - 1)) ≤ H := by
    calc 2 * (K * (D - 1)) = 2 * (D - 1) * K := by ring
      _ ≤ H := Nat.mul_div_le H (2 * (D - 1))
  have htail_le : tailStart ≤ n := by dsimp only [tailStart, base]; omega
  let remLen := n - tailStart
  let g1 : Fin G := ⟨0, by omega⟩
  let g2 : Fin G := ⟨1, by omega⟩
  let isSwap : Fin G × Fin G → Prop := fun p => p = (g1, g2) ∨ p = (g2, g1)
  let pairKey : Fin G × Fin G → Option (Fin G × Fin G) :=
    fun p => if isSwap p then none else some p
  let pairPos (j : Fin K) (r : Fin (D - 1)) : ℕ :=
    base + 2 * (j.val * (D - 1) + r.val)
  have hpos_lt : ∀ (j : Fin K) (r : Fin (D - 1)), pairPos j r + 1 < tailStart := by
    intro j r
    have h1 : j.val * (D - 1) + r.val < K * (D - 1) := by
      have hj : j.val + 1 ≤ K := j.isLt
      have hr : r.val < D - 1 := r.isLt
      calc j.val * (D - 1) + r.val
          < j.val * (D - 1) + (D - 1) := by omega
        _ = (j.val + 1) * (D - 1) := by ring
        _ ≤ K * (D - 1) := Nat.mul_le_mul_right _ hj
    dsimp only [pairPos, tailStart]
    omega
  -- Helper arithmetic for decoding `(p - base)` into `(j, r, parity)`.
  have hdecode : ∀ (p : ℕ), base ≤ p → p < tailStart →
      (p - base) / 2 < K * (D - 1) ∧
      ((p - base) / 2) / (D - 1) < K ∧
      ((p - base) / 2) / (D - 1) * (D - 1) + ((p - base) / 2) % (D - 1) = (p - base) / 2 := by
    intro p hp1 hp2
    have hlt1 : (p - base) / 2 < K * (D - 1) := by dsimp only [tailStart] at hp2; omega
    have hlt2 : ((p - base) / 2) / (D - 1) < K :=
      Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have heq : ((p - base) / 2) / (D - 1) * (D - 1) + ((p - base) / 2) % (D - 1) = (p - base) / 2 := by
      rw [mul_comm]
      exact Nat.div_add_mod ((p - base) / 2) (D - 1)
    exact ⟨hlt1, hlt2, heq⟩
  -- Equivalence decomposing `Fin n → Fin G` into prefix, leftover, and `K` groups of `D - 1` pairs.
  let wordDecomp : (Fin n → Fin G) ≃
      (Fin base → Fin G) × (Fin remLen → Fin G) × (Fin K → Fin (D - 1) → Fin G × Fin G) :=
    { toFun := fun w =>
        (fun i => w ⟨i.val, by omega⟩,
         fun i => w ⟨tailStart + i.val, by omega⟩,
         fun j r => (w ⟨pairPos j r, by have := hpos_lt j r; omega⟩,
                     w ⟨pairPos j r + 1, by have := hpos_lt j r; omega⟩))
      invFun := fun ⟨pref, left, pairs⟩ p =>
        if h1 : p.val < base then
          pref ⟨p.val, h1⟩
        else if h2 : p.val < tailStart then
          let off := (p.val - base) / 2
          let j : Fin K := ⟨off / (D - 1), (hdecode p.val (by omega) h2).2.1⟩
          let r : Fin (D - 1) := ⟨off % (D - 1), Nat.mod_lt _ (by omega)⟩
          if (p.val - base) % 2 = 0 then (pairs j r).1 else (pairs j r).2
        else
          left ⟨p.val - tailStart, by omega⟩
      left_inv := fun w => by
        funext p
        dsimp only
        split_ifs with h1 h2 hpar
        · rfl
        · have hd := (hdecode p.val (by omega) h2).2.2
          congr 1; apply Fin.ext; dsimp only [pairPos]; omega
        · have hd := (hdecode p.val (by omega) h2).2.2
          congr 1; apply Fin.ext; dsimp only [pairPos]; omega
        · congr 1; apply Fin.ext; dsimp only; omega
      right_inv := fun ⟨pref, left, pairs⟩ => by
        apply Prod.ext
        · funext i
          simp [i.isLt]
        · apply Prod.ext
          · funext i
            have h1 : ¬ (tailStart + i.val < base) := by dsimp only [tailStart]; omega
            have h2 : ¬ (tailStart + i.val < tailStart) := by omega
            dsimp only
            rw [dite_eq_right h1, dite_eq_right h2]
            congr 1; apply Fin.ext; dsimp only; omega
          · funext j r
            have hlt := hpos_lt j r
            have h1a : ¬ (pairPos j r < base) := by dsimp only [pairPos]; omega
            have h2a : pairPos j r < tailStart := by omega
            have h1b : ¬ (pairPos j r + 1 < base) := by dsimp only [pairPos]; omega
            have h2b : pairPos j r + 1 < tailStart := by omega
            have hdiva : (pairPos j r - base) / 2 = j.val * (D - 1) + r.val := by
              dsimp only [pairPos]; omega
            have hdivb : (pairPos j r + 1 - base) / 2 = j.val * (D - 1) + r.val := by
              dsimp only [pairPos]; omega
            have hpara : (pairPos j r - base) % 2 = 0 := by dsimp only [pairPos]; omega
            have hparb : ¬ ((pairPos j r + 1 - base) % 2 = 0) := by dsimp only [pairPos]; omega
            have hj_eq : (j.val * (D - 1) + r.val) / (D - 1) = j.val := by
              rw [mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt r.isLt, add_zero]
            have hr_eq : (j.val * (D - 1) + r.val) % (D - 1) = r.val := by
              rw [mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt r.isLt]
            apply Prod.ext
            · dsimp only
              rw [dite_eq_right h1a, dite_eq_left h2a, ite_eq_left hpara]
              simp only [hdiva, hj_eq, hr_eq]
            · dsimp only
              rw [dite_eq_right h1b, dite_eq_left h2b, ite_eq_right hparb]
              simp only [hdivb, hj_eq, hr_eq] }
  -- Clean bijection for the even/odd pair positions in `S2`.
  let S1 : Finset (Fin n) := Finset.univ.filter (fun p => p.val < base)
  let S2 : Finset (Fin n) := Finset.univ.filter (fun p => base ≤ p.val ∧ p.val < tailStart)
  let S3 : Finset (Fin n) := Finset.univ.filter (fun p => tailStart ≤ p.val)
  let S2e := S2.filter (fun p => (p.val - base) % 2 = 0)
  let S2o := S2.filter (fun p => (p.val - base) % 2 ≠ 0)
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S1, S2, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S1, S2, S3, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    dsimp only [tailStart] at h2; omega
  have huniv : (Finset.univ : Finset (Fin n)) = (S1 ∪ S2) ∪ S3 := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, S1, S2, S3, Finset.mem_filter, true_and, true_iff]
    dsimp only [tailStart]; omega
  have hde : Disjoint S2e S2o := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [S2e, S2o, Finset.mem_filter] at h1 h2; exact h2.2 h1.2
  have hue : S2 = S2e ∪ S2o := by
    ext p; simp only [S2e, S2o, Finset.mem_union, Finset.mem_filter]; tauto
  have hS2e_bij : ∀ (jr : Fin K × Fin (D - 1)),
      (⟨pairPos jr.1 jr.2, by have := hpos_lt jr.1 jr.2; omega⟩ : Fin n) ∈ S2e := by
    intro ⟨j, r⟩
    have hlt := hpos_lt j r
    simp only [S2e, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [pairPos]; omega
    · omega
    · dsimp only [pairPos]; omega
  have hS2o_bij : ∀ (jr : Fin K × Fin (D - 1)),
      (⟨pairPos jr.1 jr.2 + 1, by have := hpos_lt jr.1 jr.2; omega⟩ : Fin n) ∈ S2o := by
    intro ⟨j, r⟩
    have hlt := hpos_lt j r
    simp only [S2o, S2, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · dsimp only [pairPos]; omega
    · omega
    · dsimp only [pairPos]; omega
  -- Split any sum over `Fin n` into prefix, pairs, and leftover.
  have hsum_split : ∀ {β : Type} [AddCommMonoid β] (f : Fin n → β),
      ∑ p : Fin n, f p =
        (∑ i : Fin base, f ⟨i.val, by omega⟩) +
        (∑ j : Fin K, ∑ r : Fin (D - 1),
          (f ⟨pairPos j r, by have := hpos_lt j r; omega⟩ +
           f ⟨pairPos j r + 1, by have := hpos_lt j r; omega⟩)) +
        ∑ i : Fin remLen, f ⟨tailStart + i.val, by omega⟩ := by
    intro β _ f
    rw [huniv, Finset.sum_union hd123, Finset.sum_union hd12]
    congr 1
    · congr 1
      · refine Finset.sum_bij (fun p hp => ⟨p.val, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro i _; exact ⟨⟨i.val, by omega⟩, by simp [S1, i.isLt], rfl⟩
        · intro _ _; rfl
      · rw [hue, Finset.sum_union hde]
        have hsum_e : ∑ p ∈ S2e, f p =
            ∑ jr : Fin K × Fin (D - 1), f ⟨pairPos jr.1 jr.2, by have := hpos_lt jr.1 jr.2; omega⟩ := by
          symm
          refine Finset.sum_bij (fun jr _ => ⟨pairPos jr.1 jr.2, by have := hpos_lt jr.1 jr.2; omega⟩)
            ?_ ?_ ?_ ?_
          · intro jr _; exact hS2e_bij jr
          · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ heq
            have hv : j₁.val * (D - 1) + r₁.val = j₂.val * (D - 1) + r₂.val := by
              have h := Fin.mk.inj heq; dsimp only [pairPos] at h; omega
            have hj : j₁.val = j₂.val := by
              have h1 := congrArg (· / (D - 1)) hv
              rw [mul_comm j₁.val, mul_comm j₂.val, Nat.mul_add_div (by omega),
                Nat.mul_add_div (by omega), Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt,
                add_zero, add_zero] at h1
              exact h1
            have hr : r₁.val = r₂.val := by rw [hj] at hv; omega
            exact Prod.ext (Fin.ext hj) (Fin.ext hr)
          · intro p hp
            have hpf := Finset.mem_filter.mp hp
            have hps := (Finset.mem_filter.mp hpf.1).2
            have hd := hdecode p.val hps.1 hps.2
            refine ⟨(⟨((p.val - base) / 2) / (D - 1), hd.2.1⟩,
                     ⟨((p.val - base) / 2) % (D - 1), Nat.mod_lt _ (by omega)⟩),
              Finset.mem_univ _, ?_⟩
            apply Fin.ext; dsimp only [pairPos]; have := hd.2.2; have := hpf.2; omega
          · intro _ _; rfl
        have hsum_o : ∑ p ∈ S2o, f p =
            ∑ jr : Fin K × Fin (D - 1),
              f ⟨pairPos jr.1 jr.2 + 1, by have := hpos_lt jr.1 jr.2; omega⟩ := by
          symm
          refine Finset.sum_bij (fun jr _ =>
              ⟨pairPos jr.1 jr.2 + 1, by have := hpos_lt jr.1 jr.2; omega⟩) ?_ ?_ ?_ ?_
          · intro jr _; exact hS2o_bij jr
          · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ heq
            have hv : j₁.val * (D - 1) + r₁.val = j₂.val * (D - 1) + r₂.val := by
              have h := Fin.mk.inj heq; dsimp only [pairPos] at h; omega
            have hj : j₁.val = j₂.val := by
              have h1 := congrArg (· / (D - 1)) hv
              rw [mul_comm j₁.val, mul_comm j₂.val, Nat.mul_add_div (by omega),
                Nat.mul_add_div (by omega), Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt,
                add_zero, add_zero] at h1
              exact h1
            have hr : r₁.val = r₂.val := by rw [hj] at hv; omega
            exact Prod.ext (Fin.ext hj) (Fin.ext hr)
          · intro p hp
            have hpf := Finset.mem_filter.mp hp
            have hps := (Finset.mem_filter.mp hpf.1).2
            have hd := hdecode p.val hps.1 hps.2
            refine ⟨(⟨((p.val - base) / 2) / (D - 1), hd.2.1⟩,
                     ⟨((p.val - base) / 2) % (D - 1), Nat.mod_lt _ (by omega)⟩),
              Finset.mem_univ _, ?_⟩
            apply Fin.ext; dsimp only [pairPos]; have := hd.2.2; have := hpf.2; omega
          · intro _ _; rfl
        rw [hsum_e, hsum_o, ← Finset.sum_add_distrib, Fintype.sum_prod_type]
    · refine Finset.sum_bij (fun p hp =>
          ⟨p.val - tailStart, by have := (Finset.mem_filter.mp hp).2; omega⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hv := Fin.mk.inj h
        exact Fin.ext (by omega)
      · intro i _
        refine ⟨⟨tailStart + i.val, by omega⟩, ?_, ?_⟩
        · simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        · apply Fin.ext; dsimp only; omega
      · intro p hp
        have h1 := (Finset.mem_filter.mp hp).2
        congr 1; apply Fin.ext; dsimp only; omega
  -- Product split for `capWordProb`.
  have hprob_split : ∀ w : Fin n → Fin G,
      capWordProb G n w =
        (∏ i : Fin base, capProb G ((wordDecomp w).1 i)) *
        (∏ i : Fin remLen, capProb G ((wordDecomp w).2.1 i)) *
        (∏ j : Fin K, ∏ r : Fin (D - 1),
          capProb G ((wordDecomp w).2.2 j r).1 * capProb G ((wordDecomp w).2.2 j r).2) := by
    intro w
    unfold capWordProb
    rw [huniv, Finset.prod_union hd123, Finset.prod_union hd12, mul_right_comm]
    congr 1
    · congr 1
      · refine Finset.prod_bij (fun p hp => ⟨p.val, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ _ p₂ _ h; exact Fin.ext (Fin.mk.inj h)
        · intro i _; exact ⟨⟨i.val, by omega⟩, by simp [S1, i.isLt], rfl⟩
        · intro _ _; rfl
      · refine Finset.prod_bij (fun p hp =>
            ⟨p.val - tailStart, by have := (Finset.mem_filter.mp hp).2; omega⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro p₁ hp₁ p₂ hp₂ h
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          have hv := Fin.mk.inj h
          exact Fin.ext (by omega)
        · intro i _
          refine ⟨⟨tailStart + i.val, by omega⟩, ?_, ?_⟩
          · simp only [S3, Finset.mem_filter, Finset.mem_univ, true_and]; omega
          · apply Fin.ext; dsimp only; omega
        · intro p hp
          have h1 := (Finset.mem_filter.mp hp).2
          dsimp only [wordDecomp]; congr 2; apply Fin.ext; dsimp only; omega
    · rw [hue, Finset.prod_union hde]
      have hpe : ∏ p ∈ S2e, capProb G (w p) =
          ∏ jr : Fin K × Fin (D - 1), capProb G ((wordDecomp w).2.2 jr.1 jr.2).1 := by
        symm
        refine Finset.prod_bij (fun jr _ => ⟨pairPos jr.1 jr.2, by have := hpos_lt jr.1 jr.2; omega⟩)
          ?_ ?_ ?_ ?_
        · intro jr _; exact hS2e_bij jr
        · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ heq
          have hv : j₁.val * (D - 1) + r₁.val = j₂.val * (D - 1) + r₂.val := by
            have h := Fin.mk.inj heq; dsimp only [pairPos] at h; omega
          have hj : j₁.val = j₂.val := by
            have h1 := congrArg (· / (D - 1)) hv
            rw [mul_comm j₁.val, mul_comm j₂.val, Nat.mul_add_div (by omega),
              Nat.mul_add_div (by omega), Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt,
              add_zero, add_zero] at h1
            exact h1
          have hr : r₁.val = r₂.val := by rw [hj] at hv; omega
          exact Prod.ext (Fin.ext hj) (Fin.ext hr)
        · intro p hp
          have hpf := Finset.mem_filter.mp hp
          have hps := (Finset.mem_filter.mp hpf.1).2
          have hd := hdecode p.val hps.1 hps.2
          refine ⟨(⟨((p.val - base) / 2) / (D - 1), hd.2.1⟩,
                   ⟨((p.val - base) / 2) % (D - 1), Nat.mod_lt _ (by omega)⟩),
            Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only [pairPos]; have := hd.2.2; have := hpf.2; omega
        · intro _ _; rfl
      have hpo : ∏ p ∈ S2o, capProb G (w p) =
          ∏ jr : Fin K × Fin (D - 1), capProb G ((wordDecomp w).2.2 jr.1 jr.2).2 := by
        symm
        refine Finset.prod_bij (fun jr _ =>
            ⟨pairPos jr.1 jr.2 + 1, by have := hpos_lt jr.1 jr.2; omega⟩) ?_ ?_ ?_ ?_
        · intro jr _; exact hS2o_bij jr
        · intro ⟨j₁, r₁⟩ _ ⟨j₂, r₂⟩ _ heq
          have hv : j₁.val * (D - 1) + r₁.val = j₂.val * (D - 1) + r₂.val := by
            have h := Fin.mk.inj heq; dsimp only [pairPos] at h; omega
          have hj : j₁.val = j₂.val := by
            have h1 := congrArg (· / (D - 1)) hv
            rw [mul_comm j₁.val, mul_comm j₂.val, Nat.mul_add_div (by omega),
              Nat.mul_add_div (by omega), Nat.div_eq_of_lt r₁.isLt, Nat.div_eq_of_lt r₂.isLt,
              add_zero, add_zero] at h1
            exact h1
          have hr : r₁.val = r₂.val := by rw [hj] at hv; omega
          exact Prod.ext (Fin.ext hj) (Fin.ext hr)
        · intro p hp
          have hpf := Finset.mem_filter.mp hp
          have hps := (Finset.mem_filter.mp hpf.1).2
          have hd := hdecode p.val hps.1 hps.2
          refine ⟨(⟨((p.val - base) / 2) / (D - 1), hd.2.1⟩,
                   ⟨((p.val - base) / 2) % (D - 1), Nat.mod_lt _ (by omega)⟩),
            Finset.mem_univ _, ?_⟩
          apply Fin.ext; dsimp only [pairPos]; have := hd.2.2; have := hpf.2; omega
        · intro _ _; rfl
      rw [hpe, hpo, ← Finset.prod_mul_distrib, Fintype.prod_prod_type]
  -- Define revealed data `Rev := (Fin base → Fin G) × (Fin remLen → Fin G) × (Fin K → GroupKey)`.
  let GroupKey : Type := Fin (D - 1) → Option (Fin G × Fin G)
  let Rev : Type := (Fin base → Fin G) × (Fin remLen → Fin G) × (Fin K → GroupKey)
  let keySum : Option (Fin G × Fin G) → ℕ := fun k =>
    match k with
    | none => 3
    | some p => (p.1.val + 1) + (p.2.val + 1)
  have hpairSum_eq : ∀ p : Fin G × Fin G,
      (p.1.val + 1) + (p.2.val + 1) = keySum (pairKey p) := by
    intro p
    unfold pairKey keySum
    split_ifs with h
    · rcases h with rfl | rfl <;> rfl
    · rfl
  let revOf (w : Fin n → Fin G) : Rev :=
    ((wordDecomp w).1, (wordDecomp w).2.1, fun j r => pairKey ((wordDecomp w).2.2 j r))
  let prefSumOf (r : Rev) (p : ℕ) : ℕ :=
    (∑ i ∈ (Finset.univ : Finset (Fin base)).filter (fun i => i.val < p), ((r.1 i).val + 1)) +
    (∑ j : Fin K, ∑ t ∈ (Finset.univ : Finset (Fin (D - 1))).filter (fun t => pairPos j t < p),
      keySum (r.2.2 j t)) +
    ∑ i ∈ (Finset.univ : Finset (Fin remLen)).filter (fun i => tailStart + i.val < p),
      ((r.2.1 i).val + 1)
  have hpref_eq : ∀ (w : Fin n → Fin G) (p : ℕ)
      (hp : ∀ j t, pairPos j t < p → pairPos j t + 1 < p),
      gapPrefix (toWord w) p = prefSumOf (revOf w) p := by
    intro w p hp
    unfold gapPrefix prefSumOf revOf
    rw [Finset.sum_filter, hsum_split]
    congr 1
    · congr 1
      · rw [Finset.sum_filter]; rfl
      · apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl; intro t _
        by_cases hlt : pairPos j t < p
        · have hlt2 := hp j t hlt
          simp only [hlt, hlt2, ↓reduceIte]
          exact hpairSum_eq ((wordDecomp w).2.2 j t)
        · have hlt2 : ¬ (pairPos j t + 1 < p) := by omega
          simp only [hlt, hlt2, ↓reduceIte, add_zero]
    · rw [Finset.sum_filter]; rfl
  let sumOf (r : Rev) : ℕ := prefSumOf r n
  let zBaseOf (pref : Fin base → Fin G) : ZMod (3 ^ base) :=
    wordBMod (3 ^ base) (toWord pref)
  have hsum_rev : ∀ w, gapSum (toWord w) = sumOf (revOf w) := by
    intro w
    rw [← gapPrefix_self (toWord w)]
    exact hpref_eq w n (fun j t _ => by have := hpos_lt j t; omega)
  have hzbase_rev : ∀ w, wordBMod (3 ^ base) (toWord w) = zBaseOf (revOf w).1 := by
    intro w
    unfold zBaseOf revOf
    rw [wordBMod_eq_sum (three_pow_odd base), wordBMod_eq_sum (three_pow_odd base), hsum_split]
    have hzero2 : ∑ j : Fin K, ∑ r : Fin (D - 1),
        ((3 : ZMod (3 ^ base)) ^ pairPos j r *
            (twoInvMod (3 ^ base)) ^ gapPrefix (toWord w) (pairPos j r + 1) +
         (3 : ZMod (3 ^ base)) ^ (pairPos j r + 1) *
            (twoInvMod (3 ^ base)) ^ gapPrefix (toWord w) (pairPos j r + 1 + 1)) = 0 := by
      apply Finset.sum_eq_zero; intro j _
      apply Finset.sum_eq_zero; intro r _
      have h1 : (3 : ZMod (3 ^ base)) ^ pairPos j r = 0 := by
        have hle : base ≤ pairPos j r := by dsimp only [pairPos]; omega
        rw [show pairPos j r = base + (pairPos j r - base) by omega, pow_add]
        have hself : (3 : ZMod (3 ^ base)) ^ base = 0 := by
          exact_mod_cast ZMod.natCast_self (3 ^ base)
        rw [hself, zero_mul]
      have h2 : (3 : ZMod (3 ^ base)) ^ (pairPos j r + 1) = 0 := by
        rw [pow_succ, h1, zero_mul]
      rw [h1, h2]; simp
    have hzero3 : ∑ i : Fin remLen,
        (3 : ZMod (3 ^ base)) ^ (tailStart + i.val) *
          (twoInvMod (3 ^ base)) ^ gapPrefix (toWord w) (tailStart + i.val + 1) = 0 := by
      apply Finset.sum_eq_zero; intro i _
      have hle : base ≤ tailStart + i.val := by dsimp only [tailStart]; omega
      rw [show tailStart + i.val = base + (tailStart + i.val - base) by omega, pow_add]
      have hself : (3 : ZMod (3 ^ base)) ^ base = 0 := by
        exact_mod_cast ZMod.natCast_self (3 ^ base)
      rw [hself, zero_mul, zero_mul]
    rw [hzero2, hzero3, add_zero, add_zero]
    apply Finset.sum_congr rfl; intro i _
    congr 2
    unfold gapPrefix
    refine Finset.sum_bij (fun h hh => ⟨h.val, by
        have hlt : h.val < i.val + 1 := (Finset.mem_filter.mp hh).2
        have hi := i.isLt
        omega⟩)
      ?_ ?_ ?_ ?_
    · intro h hh
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢; exact hh
    · intro h₁ _ h₂ _ h; exact Fin.ext (Fin.mk.inj h)
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact ⟨⟨j.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩, rfl⟩
    · intro _ _; rfl
  let fixedD (r : Rev) : ZMod D :=
    (∑ i : Fin base, (3 : ZMod D) ^ i.val * (twoInvMod D) ^ (prefSumOf r (i.val + 1))) +
    (∑ i : Fin remLen, (3 : ZMod D) ^ (tailStart + i.val) *
      (twoInvMod D) ^ (prefSumOf r (tailStart + i.val + 1)))
  let groupVal (r : Rev) (j : Fin K) (grp : Fin (D - 1) → Fin G × Fin G) : ZMod D :=
    ∑ t : Fin (D - 1),
      (3 : ZMod D) ^ (pairPos j t) * (twoInvMod D) ^ (prefSumOf r (pairPos j t)) *
        ((twoInvMod D) ^ ((grp t).1.val + 1) +
         (3 : ZMod D) * (twoInvMod D) ^ ((grp t).1.val + 1 + ((grp t).2.val + 1)))
  have hd_rev : ∀ w : Fin n → Fin G,
      wordBMod D (toWord w) =
        fixedD (revOf w) + ∑ j : Fin K, groupVal (revOf w) j ((wordDecomp w).2.2 j) := by
    intro w
    rw [wordBMod_eq_sum hDodd, hsum_split]
    unfold fixedD groupVal
    have h1 :
        ∑ i : Fin base, (3 : ZMod D) ^ i.val * (twoInvMod D) ^ gapPrefix (toWord w) (i.val + 1) =
        ∑ i : Fin base, (3 : ZMod D) ^ i.val * (twoInvMod D) ^ prefSumOf (revOf w) (i.val + 1) := by
      apply Finset.sum_congr rfl; intro i _
      rw [hpref_eq w (i.val + 1) (fun j t hlt => by dsimp only [pairPos] at hlt; omega)]
    have h3 :
        ∑ i : Fin remLen, (3 : ZMod D) ^ (tailStart + i.val) *
            (twoInvMod D) ^ gapPrefix (toWord w) (tailStart + i.val + 1) =
        ∑ i : Fin remLen, (3 : ZMod D) ^ (tailStart + i.val) *
            (twoInvMod D) ^ prefSumOf (revOf w) (tailStart + i.val + 1) := by
      apply Finset.sum_congr rfl; intro i _
      rw [hpref_eq w (tailStart + i.val + 1) (fun j t _ => by have := hpos_lt j t; omega)]
    have h2 :
        ∑ j : Fin K, ∑ t : Fin (D - 1),
          ((3 : ZMod D) ^ pairPos j t * (twoInvMod D) ^ gapPrefix (toWord w) (pairPos j t + 1) +
           (3 : ZMod D) ^ (pairPos j t + 1) *
             (twoInvMod D) ^ gapPrefix (toWord w) (pairPos j t + 1 + 1)) =
        ∑ j : Fin K, ∑ t : Fin (D - 1),
          (3 : ZMod D) ^ pairPos j t * (twoInvMod D) ^ prefSumOf (revOf w) (pairPos j t) *
            ((twoInvMod D) ^ (((wordDecomp w).2.2 j t).1.val + 1) +
             3 * (twoInvMod D) ^ (((wordDecomp w).2.2 j t).1.val + 1 +
               (((wordDecomp w).2.2 j t).2.val + 1))) := by
      apply Finset.sum_congr rfl; intro j _
      apply Finset.sum_congr rfl; intro t _
      have hlt := hpos_lt j t
      have hp0 : gapPrefix (toWord w) (pairPos j t) = prefSumOf (revOf w) (pairPos j t) :=
        hpref_eq w (pairPos j t) (fun j' t' hlt' => by dsimp only [pairPos] at hlt' ⊢; omega)
      have hp1 : gapPrefix (toWord w) (pairPos j t + 1) =
          gapPrefix (toWord w) (pairPos j t) + (((wordDecomp w).2.2 j t).1.val + 1) :=
        gapPrefix_succ (toWord w) ⟨pairPos j t, by omega⟩
      have hp2 : gapPrefix (toWord w) (pairPos j t + 1 + 1) =
          gapPrefix (toWord w) (pairPos j t) +
            ((((wordDecomp w).2.2 j t).1.val + 1) + (((wordDecomp w).2.2 j t).2.val + 1)) := by
        rw [gapPrefix_succ (toWord w) ⟨pairPos j t + 1, by omega⟩, hp1, add_assoc]
        rfl
      rw [hp1, hp2, hp0, pow_succ, pow_add, pow_add]
      ring
    rw [h1, h2, h3]
    ring
  -- Group fiber type, probability, and good-group contraction!
  let grpFib (gk : GroupKey) : Type :=
    { grp : Fin (D - 1) → Fin G × Fin G // ∀ t, pairKey (grp t) = gk t }
  let grpProb (gk : GroupKey) (g : grpFib gk) : ℝ :=
    ∏ t : Fin (D - 1), capProb G (g.1 t).1 * capProb G (g.1 t).2
  let grpMass (gk : GroupKey) : ℝ := ∑ g : grpFib gk, grpProb gk g
  have hgrpMass_nn : ∀ gk, 0 ≤ grpMass gk := fun gk =>
    Finset.sum_nonneg (fun g _ => Finset.prod_nonneg (fun t _ =>
      mul_nonneg (capProb_nonneg G _) (capProb_nonneg G _)))
  have hsum_grpMass : ∑ gk : GroupKey, grpMass gk = 1 := by
    unfold grpMass grpProb
    have h1 : ∑ gk : GroupKey, ∑ g : grpFib gk,
          ∏ t : Fin (D - 1), capProb G (g.1 t).1 * capProb G (g.1 t).2 =
        ∑ grp : Fin (D - 1) → Fin G × Fin G,
          ∏ t : Fin (D - 1), capProb G (grp t).1 * capProb G (grp t).2 := by
      let S : GroupKey → Finset (Fin (D - 1) → Fin G × Fin G) := fun gk =>
        Finset.univ.filter (fun grp => ∀ t, pairKey (grp t) = gk t)
      have hrew : ∀ gk : GroupKey,
          ∑ g : grpFib gk, ∏ t : Fin (D - 1), capProb G (g.1 t).1 * capProb G (g.1 t).2 =
            ∑ grp ∈ S gk, ∏ t : Fin (D - 1), capProb G (grp t).1 * capProb G (grp t).2 := by
        intro gk
        refine Finset.sum_bij (fun g _ => g.1) ?_ ?_ ?_ ?_
        · intro g _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, g.2⟩
        · intro g₁ _ g₂ _ h; exact Subtype.ext h
        · intro grp hgrp; exact ⟨⟨grp, (Finset.mem_filter.mp hgrp).2⟩, Finset.mem_univ _, rfl⟩
        · intro _ _; rfl
      simp_rw [hrew]
      rw [← Finset.sum_biUnion]
      · congr 1; ext grp
        simp only [S, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter, iff_true]
        exact ⟨fun t => pairKey (grp t), fun _ => rfl⟩
      · intro k₁ _ k₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro grp h1 h2
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact hne (funext fun t => (h1 t).symm.trans (h2 t))
    rw [h1, ← Fintype.prod_sum (fun (_ : Fin (D - 1)) (p : Fin G × Fin G) =>
      capProb G p.1 * capProb G p.2)]
    have hpair : ∑ p : Fin G × Fin G, capProb G p.1 * capProb G p.2 = 1 := by
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, sum_capProb_eq_one hG1, mul_one]
      exact sum_capProb_eq_one hG1
    simp [hpair]
  let gk₀ : GroupKey := fun _ => none
  have hgood_contraction : ∀ (r : Rev) (j : Fin K) (hrj : r.2.2 j = gk₀) (μ : ZMod D → ℝ),
      zmodL1 (zmodDev (zmodConv μ (pushMeas (grpProb (r.2.2 j)) (fun g => groupVal r j g.1)))) ≤
        zmodL1 (zmodDev μ) * (grpMass (r.2.2 j) - (D : ℝ) * ((8 : ℝ)⁻¹) ^ (D - 1)) := by
    intro r j hrj μ
    have hlower : ∀ x : ZMod D, ((8 : ℝ)⁻¹) ^ (D - 1) ≤
        pushMeas (grpProb (r.2.2 j)) (fun g => groupVal r j g.1) x := by
      intro x
      let baseT : Fin (D - 1) → ZMod D := fun t =>
        (3 : ZMod D) ^ pairPos j t * (twoInvMod D) ^ prefSumOf r (pairPos j t) *
          ((twoInvMod D) ^ 2 + (3 : ZMod D) * (twoInvMod D) ^ 3)
      let unitT : Fin (D - 1) → ZMod D := fun t =>
        (3 : ZMod D) ^ pairPos j t * (twoInvMod D) ^ (prefSumOf r (pairPos j t) + 2)
      have hu_unit : ∀ t : Fin (D - 1), IsUnit (unitT t) := fun t =>
        ((isUnit_three_zmod hD3).pow _).mul ((isUnit_twoInvMod hDodd).pow _)
      have hdiff_twoInv : twoInvMod D - (twoInvMod D) ^ 2 = (twoInvMod D) ^ 2 := by
        have h1 : twoInvMod D = twoInvMod D * ((2 : ZMod D) * twoInvMod D) := by
          rw [two_mul_twoInvMod hDodd, mul_one]
        have h2 : twoInvMod D = (twoInvMod D) ^ 2 + (twoInvMod D) ^ 2 := by
          calc twoInvMod D = twoInvMod D * ((2 : ZMod D) * twoInvMod D) := h1
            _ = (2 : ZMod D) * (twoInvMod D) ^ 2 := by ring
            _ = (twoInvMod D) ^ 2 + (twoInvMod D) ^ 2 := by ring
        linear_combination h2
      obtain ⟨b, hb⟩ := subset_sum_units_surj unitT hu_unit (x - ∑ t : Fin (D - 1), baseT t)
      let grpB : Fin (D - 1) → Fin G × Fin G := fun t => if b t then (g1, g2) else (g2, g1)
      have hkeyB : ∀ t, pairKey (grpB t) = r.2.2 j t := by
        intro t
        rw [hrj]
        unfold grpB pairKey isSwap gk₀
        by_cases hbt : b t = true
        · rw [ite_eq_left hbt, ite_eq_left (Or.inl rfl)]
        · rw [ite_eq_right hbt, ite_eq_left (Or.inr rfl)]
      let gB : grpFib (r.2.2 j) := ⟨grpB, hkeyB⟩
      have hvalB : groupVal r j gB.1 = x := by
        unfold groupVal
        have hterm : ∀ t : Fin (D - 1),
            (3 : ZMod D) ^ pairPos j t * (twoInvMod D) ^ prefSumOf r (pairPos j t) *
              ((twoInvMod D) ^ ((grpB t).1.val + 1) +
               (3 : ZMod D) * (twoInvMod D) ^ ((grpB t).1.val + 1 + ((grpB t).2.val + 1))) =
            baseT t + (if b t then unitT t else 0) := by
          intro t
          unfold grpB baseT unitT
          by_cases hbt : b t = true
          · rw [ite_eq_left hbt, ite_eq_left hbt]
            dsimp only [g1, g2]
            rw [pow_add]
            linear_combination
              (3 : ZMod D) ^ pairPos j t * (twoInvMod D) ^ prefSumOf r (pairPos j t) * hdiff_twoInv
          · rw [ite_eq_right hbt, ite_eq_right hbt]
            dsimp only [g1, g2]
            ring
        dsimp only [gB]
        simp_rw [hterm]
        rw [Finset.sum_add_distrib, hb]
        ring
      have hprobB : grpProb (r.2.2 j) gB = ((8 : ℝ)⁻¹) ^ (D - 1) := by
        unfold grpProb
        have hpair : ∀ t : Fin (D - 1),
            capProb G (grpB t).1 * capProb G (grpB t).2 = (8 : ℝ)⁻¹ := by
          intro t
          unfold grpB
          have h1 : capProb G g1 = (2 : ℝ)⁻¹ := by
            rw [capProb_eq_of_lt (by dsimp [g1]; omega)]; norm_num
          have h2 : capProb G g2 = (4 : ℝ)⁻¹ := by
            rw [capProb_eq_of_lt (by dsimp [g2]; omega)]; norm_num
          split_ifs <;> [rw [h1, h2]; rw [h2, h1]] <;> norm_num
        dsimp only [gB]
        simp_rw [hpair]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      unfold pushMeas
      calc ((8 : ℝ)⁻¹) ^ (D - 1)
          = grpProb (r.2.2 j) gB := hprobB.symm
        _ ≤ ∑ g ∈ Finset.univ.filter (fun g : grpFib (r.2.2 j) => groupVal r j g.1 = x),
              grpProb (r.2.2 j) g :=
            Finset.single_le_sum (fun g _ => Finset.prod_nonneg (fun t _ =>
              mul_nonneg (capProb_nonneg G _) (capProb_nonneg G _)))
              (Finset.mem_filter.mpr ⟨Finset.mem_univ gB, hvalB⟩)
    have hsum_push : ∑ y : ZMod D,
        pushMeas (grpProb (r.2.2 j)) (fun g => groupVal r j g.1) y = grpMass (r.2.2 j) :=
      sum_pushMeas _ _
    simpa [hsum_push] using zmodL1_dev_conv_le_lower μ
      (pushMeas (grpProb (r.2.2 j)) (fun g => groupVal r j g.1)) (((8 : ℝ)⁻¹) ^ (D - 1)) hlower
  let grpFactor (gk : GroupKey) : ℝ :=
    if gk = gk₀ then grpMass gk - (D : ℝ) * ((8 : ℝ)⁻¹) ^ (D - 1) else grpMass gk
  have hgk0_mass : grpMass gk₀ = ((4 : ℝ)⁻¹) ^ (D - 1) := by
    unfold grpMass grpProb
    let e : (Fin (D - 1) → Bool) ≃ grpFib gk₀ :=
      { toFun := fun b => ⟨fun t => if b t then (g1, g2) else (g2, g1), fun t => by
          unfold pairKey isSwap gk₀
          dsimp only
          by_cases hbt : b t = true <;> simp [hbt]⟩
        invFun := fun g t => decide ((g.1 t).1 = g1)
        left_inv := fun b => by
          funext t
          have hgne : g2 ≠ g1 := by
            intro h; have := congrArg Fin.val h; dsimp [g1, g2] at this; omega
          by_cases hbt : b t = true
          · simp [hbt]
          · have hbf : b t = false := Bool.eq_false_iff.mpr hbt
            simp [hbf, hgne]
        right_inv := fun g => by
          apply Subtype.ext
          funext t
          have ht := g.2 t
          unfold pairKey isSwap gk₀ at ht
          have hsw : g.1 t = (g1, g2) ∨ g.1 t = (g2, g1) := by
            by_contra hnot
            rw [ite_eq_right hnot] at ht
            cases ht
          rcases hsw with h1 | h2
          · simp [h1]
          · have hgne : g2 ≠ g1 := by
              intro h; have := congrArg Fin.val h; dsimp [g1, g2] at this; omega
            simp [h2, hgne] }
    rw [← Equiv.sum_comp e]
    have hconst : ∀ b : Fin (D - 1) → Bool,
        ∏ t : Fin (D - 1), capProb G ((e b).1 t).1 * capProb G ((e b).1 t).2 =
          ((8 : ℝ)⁻¹) ^ (D - 1) := by
      intro b
      have hpair : ∀ t : Fin (D - 1),
          capProb G ((e b).1 t).1 * capProb G ((e b).1 t).2 = (8 : ℝ)⁻¹ := by
        intro t
        have h1 : capProb G g1 = (2 : ℝ)⁻¹ := by
          rw [capProb_eq_of_lt (by dsimp [g1]; omega)]; norm_num
        have h2 : capProb G g2 = (4 : ℝ)⁻¹ := by
          rw [capProb_eq_of_lt (by dsimp [g2]; omega)]; norm_num
        change capProb G (if b t then (g1, g2) else (g2, g1)).1 *
          capProb G (if b t then (g1, g2) else (g2, g1)).2 = (8 : ℝ)⁻¹
        by_cases hbt : b t = true
        · rw [ite_eq_left hbt, h1, h2]; norm_num
        · rw [ite_eq_right hbt, h2, h1]; norm_num
      simp_rw [hpair]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
      Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rw [← mul_pow]
    norm_num
  have hgrpFactor_nn : ∀ gk, 0 ≤ grpFactor gk := by
    intro gk
    unfold grpFactor
    split_ifs with h
    · subst h
      rw [hgk0_mass]
      have hDle : (D : ℝ) ≤ (2 : ℝ) ^ (D - 1) := by
        exact_mod_cast le_two_pow_pred D (by omega)
      have hpow : ((4 : ℝ)⁻¹) ^ (D - 1) = (2 : ℝ) ^ (D - 1) * ((8 : ℝ)⁻¹) ^ (D - 1) := by
        rw [← mul_pow]; norm_num
      rw [hpow]
      have h8pos : (0 : ℝ) ≤ ((8 : ℝ)⁻¹) ^ (D - 1) := by positivity
      nlinarith
    · exact hgrpMass_nn gk
  have hsum_grpFactor : ∑ gk : GroupKey, grpFactor gk = 1 - (D : ℝ) / (8 : ℝ) ^ (D - 1) := by
    unfold grpFactor
    have hsplit : ∑ gk : GroupKey,
        (if gk = gk₀ then grpMass gk - (D : ℝ) * ((8 : ℝ)⁻¹) ^ (D - 1) else grpMass gk) =
        (∑ gk : GroupKey, grpMass gk) - (D : ℝ) * ((8 : ℝ)⁻¹) ^ (D - 1) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ gk₀),
        ← Finset.add_sum_erase _ grpMass (Finset.mem_univ gk₀)]
      simp only [↓reduceIte]
      have hrest : ∑ gk ∈ Finset.univ.erase gk₀,
          (if gk = gk₀ then grpMass gk - (D : ℝ) * ((8 : ℝ)⁻¹) ^ (D - 1) else grpMass gk) =
          ∑ gk ∈ Finset.univ.erase gk₀, grpMass gk := by
        apply Finset.sum_congr rfl; intro gk hgk
        rw [ite_eq_right (Finset.mem_erase.mp hgk).1]
      rw [hrest]; ring
    rw [hsplit, hsum_grpMass, inv_pow, div_eq_mul_inv]
  let ν (r : Rev) (d : ZMod D) : ℝ :=
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin G => revOf w = r ∧ wordBMod D (toWord w) = d),
      capWordProb G n w
  have hhist_eq : ∀ (s : ℕ) (z : ZMod (3 ^ base)) (d : ZMod D),
      capHist G n D base s d z =
        ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s ∧ zBaseOf r.1 = z), ν r d := by
    intro s z d
    unfold capHist capHistOn ν
    rw [← Finset.sum_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hs, hd, hz⟩
        exact ⟨revOf w, ⟨by rw [← hsum_rev w, hs], by rw [← hzbase_rev w, hz]⟩, rfl, hd⟩
      · rintro ⟨r, ⟨hs, hz⟩, hrev, hd⟩
        exact ⟨by rw [hsum_rev w, hrev, hs], hd, by rw [hzbase_rev w, hrev, hz]⟩
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1.1.symm.trans h2.1)
  have hν_bound : ∀ r : Rev,
      zmodL1 (zmodDev (ν r)) ≤
        (∏ i : Fin base, capProb G (r.1 i)) *
        (∏ i : Fin remLen, capProb G (r.2.1 i)) *
        (2 * ∏ j : Fin K, grpFactor (r.2.2 j)) := by
    intro r
    let prefW : ℝ := (∏ i : Fin base, capProb G (r.1 i)) * (∏ i : Fin remLen, capProb G (r.2.1 i))
    have hprefW_nn : 0 ≤ prefW :=
      mul_nonneg (Finset.prod_nonneg (fun _ _ => capProb_nonneg G _))
        (Finset.prod_nonneg (fun _ _ => capProb_nonneg G _))
    have hν_eq : ν r = fun d =>
        prefW * pushMeasFin K (fun j => grpFib (r.2.2 j))
          (fun j => grpProb (r.2.2 j)) (fun j g => groupVal r j g.1)
          (Equiv.subRight (fixedD r) d) := by
      funext d
      unfold ν pushMeasFin pushMeas
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun w hw => fun j =>
          ⟨(wordDecomp w).2.2 j, fun t => by
            have hrev := (Finset.mem_filter.mp hw).2.1
            exact congrFun (congrFun (congrArg (fun x : Rev => x.2.2) hrev) j) t⟩)
        ?_ ?_ ?_ ?_
      · intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
        have hd := hd_rev w
        rw [hw'.1] at hd
        have hEq : fixedD r + ∑ j : Fin K, groupVal r j ((wordDecomp w).2.2 j) = d :=
          hd.symm.trans hw'.2
        linear_combination hEq
      · intro w₁ hw₁ w₂ hw₂ heq
        have h1 := (Finset.mem_filter.mp hw₁).2.1
        have h2 := (Finset.mem_filter.mp hw₂).2.1
        apply wordDecomp.injective
        apply Prod.ext
        · exact (congrArg Prod.fst h1).trans (congrArg Prod.fst h2).symm
        · apply Prod.ext
          · exact (congrArg (fun x : Rev => x.2.1) h1).trans
              (congrArg (fun x : Rev => x.2.1) h2).symm
          · funext j
            exact congrArg Subtype.val (congrFun heq j)
      · intro gs hgs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply] at hgs
        let w := wordDecomp.symm (r.1, r.2.1, fun j => (gs j).1)
        have hweq : wordDecomp w = (r.1, r.2.1, fun j => (gs j).1) := wordDecomp.apply_symm_apply _
        have hrevw : revOf w = r := by
          unfold revOf
          rw [hweq]
          apply Prod.ext
          · rfl
          · apply Prod.ext
            · rfl
            · funext j t
              exact (gs j).2 t
        refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hrevw, ?_⟩
          have hd := hd_rev w
          rw [hrevw] at hd
          have hpair_eq : ∀ j, (wordDecomp w).2.2 j = (gs j).1 := fun j =>
            congrFun (congrArg (fun x => x.2.2) hweq) j
          simp_rw [hpair_eq] at hd
          rw [hd, hgs]
          ring
        · funext j
          apply Subtype.ext
          exact congrFun (congrArg (fun x => x.2.2) hweq) j
      · intro w hw
        have hrev := (Finset.mem_filter.mp hw).2.1
        rw [hprob_split w]
        dsimp only [prefW, grpProb]
        rw [congrArg Prod.fst hrev, congrArg (fun x : Rev => x.2.1) hrev]
    rw [hν_eq, zmodL1_dev_smul hprefW_nn, zmodL1_dev_comp_equiv (Equiv.subRight (fixedD r))]
    apply mul_le_mul_of_nonneg_left _ hprefW_nn
    refine zmodL1_dev_pushMeasFin_contraction _ _ _ (fun j => grpFactor (r.2.2 j))
      (fun j => hgrpFactor_nn (r.2.2 j)) ?_
    intro j μ
    unfold grpFactor
    split_ifs with hgood
    · exact hgood_contraction r j hgood μ
    · have hsum_push : ∑ y : ZMod D,
          pushMeas (grpProb (r.2.2 j)) (fun g => groupVal r j g.1) y = grpMass (r.2.2 j) :=
        sum_pushMeas _ _
      have hle := zmodL1_dev_conv_le_nonneg μ
        (pushMeas (grpProb (r.2.2 j)) (fun g => groupVal r j g.1))
        (fun x => pushMeas_nonneg (fun g => Finset.prod_nonneg (fun t _ =>
          mul_nonneg (capProb_nonneg G _) (capProb_nonneg G _))) _ x)
      rwa [hsum_push] at hle
  have h1 :
      ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ base),
          |capHist G n D base s d z - capHistNoD G n base s z / (D : ℝ)| =
      ∑ s ∈ Finset.range (n * G + 1), ∑ z : ZMod (3 ^ base),
          zmodL1 (zmodDev (fun d : ZMod D => capHist G n D base s d z)) := by
    apply Finset.sum_congr rfl; intro s _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro z _
    unfold zmodL1 zmodDev
    apply Finset.sum_congr rfl; intro d _
    rw [sum_capHist_D]
  rw [h1]
  calc ∑ s ∈ Finset.range (n * G + 1), ∑ z : ZMod (3 ^ base),
        zmodL1 (zmodDev (fun d : ZMod D => capHist G n D base s d z))
      = ∑ s ∈ Finset.range (n * G + 1), ∑ z : ZMod (3 ^ base),
          zmodL1 (zmodDev (fun d : ZMod D =>
            ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s ∧ zBaseOf r.1 = z),
              ν r d)) := by
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro z _
        congr 2; funext d; exact hhist_eq s z d
    _ ≤ ∑ s ∈ Finset.range (n * G + 1), ∑ z : ZMod (3 ^ base),
          ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s ∧ zBaseOf r.1 = z),
            zmodL1 (zmodDev (ν r)) := by
        apply Finset.sum_le_sum; intro s _
        apply Finset.sum_le_sum; intro z _
        exact zmodL1_dev_sum_le _ (fun r => ν r)
    _ ≤ ∑ r : Rev, zmodL1 (zmodDev (ν r)) := by
        have hcol : ∀ s,
            ∑ z : ZMod (3 ^ base),
              ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s ∧ zBaseOf r.1 = z),
                zmodL1 (zmodDev (ν r)) =
            ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s),
              zmodL1 (zmodDev (ν r)) := by
          intro s
          rw [← Finset.sum_biUnion]
          · congr 1; ext r; simp
          · intro z₁ _ z₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro r h1 h2
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
            exact hne (h1.2.symm.trans h2.2)
        simp_rw [hcol]
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun _ _ _ => zmodL1_nonneg _)
        · intro s₁ _ s₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro r h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
    _ ≤ ∑ r : Rev,
          (∏ i : Fin base, capProb G (r.1 i)) *
          (∏ i : Fin remLen, capProb G (r.2.1 i)) *
          (2 * ∏ j : Fin K, grpFactor (r.2.2 j)) :=
        Finset.sum_le_sum (fun r _ => hν_bound r)
    _ = 2 * (1 - (D : ℝ) / (8 : ℝ) ^ (D - 1)) ^ K := by
        rw [Fintype.sum_prod_type]
        have hinner : ∀ pref : Fin base → Fin G,
            ∑ p : (Fin remLen → Fin G) × (Fin K → GroupKey),
              (∏ i : Fin base, capProb G (pref i)) *
              (∏ i : Fin remLen, capProb G (p.1 i)) *
              (2 * ∏ j : Fin K, grpFactor (p.2 j)) =
            (∏ i : Fin base, capProb G (pref i)) *
              ((∑ left : Fin remLen → Fin G, ∏ i : Fin remLen, capProb G (left i)) *
               (2 * ∑ keys : Fin K → GroupKey, ∏ j : Fin K, grpFactor (keys j))) := by
          intro pref
          rw [Fintype.sum_prod_type]
          trans (∏ i : Fin base, capProb G (pref i)) *
              ∑ left : Fin remLen → Fin G,
                (∏ i : Fin remLen, capProb G (left i)) *
                  (2 * ∑ keys : Fin K → GroupKey, ∏ j : Fin K, grpFactor (keys j))
          · rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro left _
            dsimp only
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro keys _
            ring
          · rw [← Finset.sum_mul]
        simp_rw [hinner]
        rw [← Finset.sum_mul]
        have hpref_sum : ∑ pref : Fin base → Fin G, ∏ i : Fin base, capProb G (pref i) = 1 :=
          sum_capWordProb_eq_one hG1 base
        have hleft_sum : ∑ left : Fin remLen → Fin G, ∏ i : Fin remLen, capProb G (left i) = 1 :=
          sum_capWordProb_eq_one hG1 remLen
        have hkeys_sum : ∑ keys : Fin K → GroupKey, ∏ j : Fin K, grpFactor (keys j) =
            (1 - (D : ℝ) / (8 : ℝ) ^ (D - 1)) ^ K := by
          rw [← Fintype.prod_sum (fun (_ : Fin K) (gk : GroupKey) => grpFactor gk)]
          simp [hsum_grpFactor]
        rw [hpref_sum, hleft_sum, hkeys_sum, one_mul, one_mul]

/-- Elementary Bernoulli exponential-beats-polynomial bound. -/
theorem exp_decay_le_inv_poly {β : ℝ} (hβ0 : 0 < β) (hβ1 : β < 1) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ K : ℕ, 1 ≤ K → β ^ K ≤ C / (K : ℝ) ^ A := by
  let δ : ℝ := min (β⁻¹ - 1) 1
  have hδ_pos : 0 < δ := by
    apply lt_min _ zero_lt_one
    have : 1 < β⁻¹ := (one_lt_inv₀ hβ0).mpr hβ1
    linarith
  have hδ_le1 : δ ≤ 1 := min_le_right _ _
  have h1δ_le : 1 + δ ≤ β⁻¹ := by
    have : δ ≤ β⁻¹ - 1 := min_le_left _ _
    linarith
  cases A with
  | zero =>
    refine ⟨1, by norm_num, fun K _ => ?_⟩
    simp only [pow_zero, div_one]
    exact pow_le_one₀ hβ0.le hβ1.le
  | succ A' =>
    let A := A' + 1
    let C : ℝ := ((2 * (A : ℝ)) / δ) ^ A
    refine ⟨C, by positivity, fun K hK => ?_⟩
    have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
    rw [le_div_iff₀ (pow_pos hK_pos A)]
    by_cases hsmall : K < 2 * A
    · have hK_le : (K : ℝ) ≤ 2 * (A : ℝ) := by exact_mod_cast hsmall.le
      have hK_le' : (K : ℝ) ≤ (2 * (A : ℝ)) / δ := by
        rw [le_div_iff₀ hδ_pos]
        nlinarith
      calc β ^ K * (K : ℝ) ^ A
          ≤ 1 * (K : ℝ) ^ A :=
            mul_le_mul_of_nonneg_right (pow_le_one₀ hβ0.le hβ1.le) (by positivity)
        _ = (K : ℝ) ^ A := one_mul _
        _ ≤ ((2 * (A : ℝ)) / δ) ^ A := pow_le_pow_left₀ hK_pos.le hK_le' A
    · push Not at hsmall
      let M := K / A
      have hM_ge : (K : ℝ) ≤ 2 * (A : ℝ) * (M : ℝ) := by
        have hdiv : K < A * (M + 1) := Nat.lt_mul_div_succ K (by omega : 0 < A)
        have hM1 : 1 ≤ M := (Nat.le_div_iff_mul_le (by omega : 0 < A)).mpr (by omega)
        have h2 : M + 1 ≤ 2 * M := by omega
        have h3 : K ≤ 2 * A * M := by nlinarith
        exact_mod_cast h3
      have hMA_le : M * A ≤ K := by
        rw [mul_comm]; exact Nat.mul_div_le K A
      have hbern : 1 + (M : ℝ) * δ ≤ (1 + δ) ^ M := by
        have hall : ∀ m : ℕ, 1 + (m : ℝ) * δ ≤ (1 + δ) ^ m := by
          intro m
          induction m with
          | zero => simp
          | succ m ih =>
            push_cast
            rw [pow_succ]
            have hprod : (1 + (m : ℝ) * δ) * (1 + δ) ≤ (1 + δ) ^ m * (1 + δ) :=
              mul_le_mul_of_nonneg_right ih (by linarith)
            have hsq : 0 ≤ (m : ℝ) * δ * δ := by positivity
            nlinarith
        exact hall M
      have hpow_le : ((M : ℝ) * δ) ^ A ≤ (β⁻¹) ^ K := by
        calc ((M : ℝ) * δ) ^ A
            ≤ (1 + (M : ℝ) * δ) ^ A := pow_le_pow_left₀ (by positivity) (by linarith) A
          _ ≤ ((1 + δ) ^ M) ^ A := pow_le_pow_left₀ (by positivity) hbern A
          _ = (1 + δ) ^ (M * A) := by rw [← pow_mul]
          _ ≤ (1 + δ) ^ K := pow_le_pow_right₀ (by linarith) hMA_le
          _ ≤ (β⁻¹) ^ K := pow_le_pow_left₀ (by positivity) h1δ_le K
      have hK_bound : (K : ℝ) ^ A ≤ C * ((M : ℝ) * δ) ^ A := by
        dsimp only [C]
        rw [← mul_pow]
        apply pow_le_pow_left₀ hK_pos.le
        have hrew : (2 * (A : ℝ)) / δ * ((M : ℝ) * δ) = 2 * (A : ℝ) * (M : ℝ) := by
          field_simp [hδ_pos.ne']
        rw [hrew]
        exact hM_ge
      calc β ^ K * (K : ℝ) ^ A
          ≤ β ^ K * (C * ((M : ℝ) * δ) ^ A) :=
            mul_le_mul_of_nonneg_left hK_bound (by positivity)
        _ = C * (β ^ K * ((M : ℝ) * δ) ^ A) := by ring
        _ ≤ C * (β ^ K * (β⁻¹) ^ K) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) (by positivity)
        _ = C := by rw [← mul_pow, mul_inv_cancel₀ hβ0.ne', one_pow, mul_one]

end CollatzConjecture.AffineCriterion
