import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.BlockConv
import SelectedResults.Proofs.AffineRank.HartCriterion.Energy
import SelectedResults.Proofs.AffineRank.HartCriterion.Refresh

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionTransfer`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- Projection + triangle inequality (factor of 2): replacing `(B_w mod D, top k trits)` by
independent uniforms while keeping the exact marginal on `(S_n, B_w mod 3^n)`. -/
theorem projection_triangle_bound {G n D k H : ℕ} [NeZero D] (hHn : H ≤ n) :
    ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
        |capHist G n D (n + k) s d z -
          capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((D * 3 ^ k : ℕ) : ℝ)| ≤
      2 * ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
        |capHist G n D (n + k) s d z -
          capHistNoD G n (n - H) s (zmodThreeProjLe (by omega : n - H ≤ n + k) z) /
            ((D * 3 ^ (H + k) : ℕ) : ℝ)| := by
  have : NeZero (3 ^ (n + k)) := ⟨by positivity⟩
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  have : NeZero (3 ^ (n - H)) := ⟨by positivity⟩
  set P_true := fun s d z => capHist G n D (n + k) s d z
  set P_mid := fun s (_ : ZMod D) z =>
    capHistNoD G n (n - H) s (zmodThreeProjLe (by omega : n - H ≤ n + k) z) /
      ((D * 3 ^ (H + k) : ℕ) : ℝ)
  set P_unif := fun s (_ : ZMod D) z =>
    capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) /
      ((D * 3 ^ k : ℕ) : ℝ)
  have htri :
      ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |P_true s d z - P_unif s d z| ≤
        (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |P_true s d z - P_mid s d z|) +
        (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |P_unif s d z - P_mid s d z|) := by
    simp_rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum; intro s _
    apply Finset.sum_le_sum; intro d _
    apply Finset.sum_le_sum; intro z _
    have h := abs_sub_le (P_true s d z) (P_mid s d z) (P_unif s d z)
    rw [abs_sub_comm (P_mid s d z) (P_unif s d z)] at h
    exact h
  have hproj :
      ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |P_unif s d z - P_mid s d z| ≤
        ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |P_true s d z - P_mid s d z| := by
    apply Finset.sum_le_sum; intro s _
    have hlhs :
        ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)), |P_unif s d z - P_mid s d z| =
        ∑ z_n : ZMod (3 ^ n),
          |capHistNoD G n n s z_n -
            capHistNoD G n (n - H) s (zmodThreeProjLe (Nat.sub_le n H) z_n) / (3 : ℝ) ^ H| := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := zmodThreeProjLe (Nat.le_add_right n k))
        (fun _ _ => Finset.mem_univ _)]
      apply Finset.sum_congr rfl; intro z_n _
      have hconst :
          ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
            ∑ d : ZMod D, |P_unif s d z - P_mid s d z| =
          ∑ _z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
            (D : ℝ) *
              (|capHistNoD G n n s z_n -
                capHistNoD G n (n - H) s (zmodThreeProjLe (Nat.sub_le n H) z_n) / (3 : ℝ) ^ H| /
                ((D * 3 ^ k : ℕ) : ℝ)) := by
        apply Finset.sum_congr rfl; intro z hz
        have hzz : zmodThreeProjLe (Nat.le_add_right n k) z = z_n := (Finset.mem_filter.mp hz).2
        have hlow : zmodThreeProjLe (by omega : n - H ≤ n + k) z =
            zmodThreeProjLe (Nat.sub_le n H) z_n := by
          rw [← hzz]
          exact (zmodThreeProjLe_comp (Nat.sub_le n H) (Nat.le_add_right n k) z).symm
        simp only [P_unif, P_mid, hzz, hlow, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]
        congr 1
        have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
        have h3kpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
        have h3Hpos : (0 : ℝ) < (3 : ℝ) ^ H := by positivity
        have hD3kpos : (0 : ℝ) < ((D * 3 ^ k : ℕ) : ℝ) := by push_cast; positivity
        have hpow : ((D * 3 ^ (H + k) : ℕ) : ℝ) = (3 : ℝ) ^ H * ((D * 3 ^ k : ℕ) : ℝ) := by
          push_cast; rw [pow_add]; ring
        rw [hpow, ← div_div, ← sub_div, abs_div, abs_of_pos hD3kpos]
      rw [hconst, Finset.sum_const, card_fiber_zmodThreeProjLe (Nat.le_add_right n k) z_n,
        Nat.add_sub_cancel_left, nsmul_eq_mul]
      have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
      have h3kpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
      push_cast
      field_simp [hDpos.ne', h3kpos.ne']
    have hrhs :
        ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)), |P_true s d z - P_mid s d z| =
        ∑ z_n : ZMod (3 ^ n),
          ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
            ∑ d : ZMod D, |P_true s d z - P_mid s d z| := by
      rw [Finset.sum_comm]
      rw [← Finset.sum_fiberwise_of_maps_to (g := zmodThreeProjLe (Nat.le_add_right n k))
        (fun _ _ => Finset.mem_univ _)]
    rw [hlhs, hrhs]
    apply Finset.sum_le_sum; intro z_n _
    have hdiff_eq :
        capHistNoD G n n s z_n -
          capHistNoD G n (n - H) s (zmodThreeProjLe (Nat.sub_le n H) z_n) / (3 : ℝ) ^ H =
        ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
          ∑ d : ZMod D, (P_true s d z - P_mid s d z) := by
      simp_rw [Finset.sum_sub_distrib]
      congr 1
      · rw [← sum_capHist_D G n D n s z_n, Finset.sum_comm]
        apply Finset.sum_congr rfl; intro d _
        exact (sum_fiber_capHistOn (Nat.le_add_right n k) (fun _ => True) s d z_n).symm
      · have hconst :
            ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
              ∑ d : ZMod D, P_mid s d z =
            ∑ _z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
              (D : ℝ) * (capHistNoD G n (n - H) s (zmodThreeProjLe (Nat.sub_le n H) z_n) /
                ((D * 3 ^ (H + k) : ℕ) : ℝ)) := by
          apply Finset.sum_congr rfl; intro z hz
          have hzz : zmodThreeProjLe (Nat.le_add_right n k) z = z_n := (Finset.mem_filter.mp hz).2
          have hlow : zmodThreeProjLe (by omega : n - H ≤ n + k) z =
              zmodThreeProjLe (Nat.sub_le n H) z_n := by
            rw [← hzz]
            exact (zmodThreeProjLe_comp (Nat.sub_le n H) (Nat.le_add_right n k) z).symm
          simp only [P_mid, hlow, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
        rw [hconst, Finset.sum_const, card_fiber_zmodThreeProjLe (Nat.le_add_right n k) z_n,
          Nat.add_sub_cancel_left, nsmul_eq_mul]
        have hDpos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr (NeZero.pos D)
        have h3kpos : (0 : ℝ) < (3 : ℝ) ^ k := by positivity
        have h3Hpos : (0 : ℝ) < (3 : ℝ) ^ H := by positivity
        push_cast
        rw [pow_add]
        field_simp [hDpos.ne', h3kpos.ne', h3Hpos.ne']
    rw [hdiff_eq]
    calc |∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
            ∑ d : ZMod D, (P_true s d z - P_mid s d z)|
        ≤ ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
            |∑ d : ZMod D, (P_true s d z - P_mid s d z)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = z_n),
            ∑ d : ZMod D, |P_true s d z - P_mid s d z| :=
          Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
  linarith

/-- Cancel `3 ^ n` in a congruence modulo `3 ^ (n + k)`. -/
theorem zmod_cancel_three_pow {n k : ℕ} {a b : ℤ}
    (h : (((3 ^ n : ℤ) * a : ℤ) : ZMod (3 ^ (n + k))) = (((3 ^ n : ℤ) * b : ℤ) : ZMod (3 ^ (n + k)))) :
    (a : ZMod (3 ^ k)) = (b : ZMod (3 ^ k)) := by
  rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at h ⊢
  have hpow : ((3 ^ (n + k) : ℕ) : ℤ) = (3 ^ n : ℤ) * ((3 ^ k : ℕ) : ℤ) := by
    push_cast; rw [pow_add]
  rw [hpow, ← mul_sub] at h
  exact (mul_dvd_mul_iff_left (by positivity : (3 ^ n : ℤ) ≠ 0)).mp h

/-- Helper: `zmodThreeProjLe` applied to `x` equals the cast of `x.val`. -/
private theorem zmodThreeProjLe_eq_natCast_val {a b : ℕ} (hab : a ≤ b) (x : ZMod (3 ^ b)) :
    zmodThreeProjLe hab x = ((x.val : ℕ) : ZMod (3 ^ a)) := by
  have : NeZero (3 ^ b) := ⟨by positivity⟩
  unfold zmodThreeProjLe
  rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 3 hab) (ZMod (3 ^ a))),
    ZMod.natCast_zmod_val]

/-- Counting `y ∈ Finset.range (3 ^ n * q)` in a fixed residue class mod `3 ^ n`. -/
theorem card_range_mul_zmod_eq (n q : ℕ) (z₀ : ZMod (3 ^ n)) :
    ((Finset.range (3 ^ n * q)).filter (fun (y : ℕ) => (y : ZMod (3 ^ n)) = z₀)).card = q := by
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  have hcard :
      ((Finset.range (3 ^ n * q)).filter (fun (y : ℕ) => (y : ZMod (3 ^ n)) = z₀)).card =
        (Finset.univ : Finset (Fin q)).card := by
    symm
    refine Finset.card_bij (fun (t : Fin q) _ => z₀.val + 3 ^ n * t.val) ?_ ?_ ?_
    · intro t _
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, ?_⟩
      · have hz := z₀.val_lt
        have ht := t.isLt
        calc z₀.val + 3 ^ n * t.val
            < 3 ^ n + 3 ^ n * t.val := by omega
          _ = 3 ^ n * (t.val + 1) := by ring
          _ ≤ 3 ^ n * q := Nat.mul_le_mul_left _ ht
      · rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero, ZMod.natCast_zmod_val]
    · intro t₁ _ t₂ _ heq
      have hpos : 0 < 3 ^ n := by positivity
      have hmul : 3 ^ n * t₁.val = 3 ^ n * t₂.val := Nat.add_left_cancel heq
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hpos hmul)
    · intro y hy
      rw [Finset.mem_filter, Finset.mem_range] at hy
      have hdiv_lt : y / 3 ^ n < q := Nat.div_lt_of_lt_mul hy.1
      have hmod : y % 3 ^ n = z₀.val := by
        have hv := congrArg ZMod.val hy.2
        rw [ZMod.val_natCast] at hv
        exact hv
      refine ⟨⟨y / 3 ^ n, hdiv_lt⟩, Finset.mem_univ _, ?_⟩
      rw [← hmod, add_comm]
      exact Nat.div_add_mod y (3 ^ n)
  simpa using hcard

/-- Key transfer operator average bound via the L1 distance between `P_true` and `P_unif`. -/
theorem transferOp_avg_le_l1 {D k n : ℕ} [NeZero D] (hDodd : D % 2 = 1) (hD3 : D % 3 ≠ 0)
    (hn : 1 ≤ n) (f : ZMod (D * 3 ^ k) → ℝ)
    (hf0 : ∑ r : ZMod (D * 3 ^ k), f r = 0) (hf1 : ∀ r, |f r| ≤ 1) :
    let G := 4 * n + 1
    let q := D * 3 ^ k
    ∑ s ∈ Finset.Icc n (4 * n),
        (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
      ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
        |capHist G n D (n + k) s d z -
          capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  have : NeZero (3 ^ (n + k)) := ⟨by positivity⟩
  let q := D * 3 ^ k
  have : NeZero q := ⟨by have := NeZero.ne D; positivity⟩
  let G := 4 * n + 1
  have hcop : Nat.Coprime D (3 ^ k) := by
    have hcop3 : Nat.Coprime D 3 := by
      rw [Nat.coprime_comm]
      exact (Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr (by omega)
    exact hcop3.pow_right k
  let crt : ZMod q ≃+* ZMod D × ZMod (3 ^ k) := ZMod.chineseRemainder hcop
  have hs_bound : ∀ s ∈ Finset.Icc n (4 * n),
      (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
        ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |capHist G n D (n + k) s d z -
            capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| := by
    intro s hs
    have hs_hi : s ≤ 4 * n := (Finset.mem_Icc.mp hs).2
    have hs_lt_G : s < G := by dsimp only [G]; omega
    have hy_bound : ∀ y : ℕ,
        |transferOp n s q f y| ≤
          ((3 ^ n : ℕ) : ℝ) *
            ∑ d : ZMod D,
              ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ (n + k)))).filter
                (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = (y : ZMod (3 ^ n))),
                |capHist G n D (n + k) s d z -
                  capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| := by
      intro y
      let Fy : Type :=
        { z : ZMod (3 ^ (n + k)) // zmodThreeProjLe (Nat.le_add_right n k) z = (y : ZMod (3 ^ n)) }
      let eD : ZMod D ≃ ZMod D :=
        { toFun := fun d => (threeInvMod D) ^ n * (2 : ZMod D) ^ s * ((y : ZMod D) - d)
          invFun := fun r => (y : ZMod D) - (3 : ZMod D) ^ n * (twoInvMod D) ^ s * r
          left_inv := fun d => by
            have h3 : (3 : ZMod D) ^ n * (threeInvMod D) ^ n = 1 := by
              rw [← mul_pow, three_mul_threeInvMod hD3, one_pow]
            have h2 : (twoInvMod D) ^ s * (2 : ZMod D) ^ s = 1 := twoInvMod_pow_mul_two_pow hDodd s
            calc (y : ZMod D) - (3 : ZMod D) ^ n * (twoInvMod D) ^ s *
                    ((threeInvMod D) ^ n * (2 : ZMod D) ^ s * ((y : ZMod D) - d))
                = (y : ZMod D) - ((3 : ZMod D) ^ n * (threeInvMod D) ^ n) *
                    ((twoInvMod D) ^ s * (2 : ZMod D) ^ s) * ((y : ZMod D) - d) := by ring
              _ = (y : ZMod D) - 1 * 1 * ((y : ZMod D) - d) := by rw [h3, h2]
              _ = d := by ring
          right_inv := fun r => by
            have h3 : (threeInvMod D) ^ n * (3 : ZMod D) ^ n = 1 := by
              rw [mul_comm, ← mul_pow, three_mul_threeInvMod hD3, one_pow]
            have h2 : (2 : ZMod D) ^ s * (twoInvMod D) ^ s = 1 := two_pow_mul_twoInvMod_pow hDodd s
            calc (threeInvMod D) ^ n * (2 : ZMod D) ^ s *
                    ((y : ZMod D) - ((y : ZMod D) - (3 : ZMod D) ^ n * (twoInvMod D) ^ s * r))
                = ((threeInvMod D) ^ n * (3 : ZMod D) ^ n) *
                    ((2 : ZMod D) ^ s * (twoInvMod D) ^ s) * r := by ring
              _ = 1 * 1 * r := by rw [h3, h2]
              _ = r := by ring }
      let e3 : Fy ≃ ZMod (3 ^ k) :=
        { toFun := fun z =>
            (2 : ZMod (3 ^ k)) ^ s *
              (((((y : ZMod (3 ^ (n + k))) - z.1).val / 3 ^ n) : ℕ) : ZMod (3 ^ k))
          invFun := fun r =>
            ⟨(y : ZMod (3 ^ (n + k))) -
              ((3 ^ n * ((twoInvMod (3 ^ k)) ^ s * r).val : ℕ) : ZMod (3 ^ (n + k))), by
              rw [map_sub, map_natCast, map_natCast]
              change (y : ZMod (3 ^ n)) -
                ((3 ^ n * ((twoInvMod (3 ^ k)) ^ s * r).val : ℕ) : ZMod (3 ^ n)) = (y : ZMod (3 ^ n))
              rw [Nat.cast_mul, ZMod.natCast_self, zero_mul, sub_zero]⟩
          left_inv := fun z => by
            apply Subtype.ext
            dsimp only
            have hdiff_proj : zmodThreeProjLe (Nat.le_add_right n k) ((y : ZMod (3 ^ (n + k))) - z.1) = 0 := by
              rw [map_sub, map_natCast, z.2, sub_self]
            have hmod0 : ((y : ZMod (3 ^ (n + k))) - z.1).val % 3 ^ n = 0 := by
              have h1 := zmodThreeProjLe_eq_natCast_val (Nat.le_add_right n k)
                ((y : ZMod (3 ^ (n + k))) - z.1)
              rw [hdiff_proj] at h1
              have hv := congrArg ZMod.val h1.symm
              rw [ZMod.val_natCast, ZMod.val_zero] at hv
              exact hv
            set m := ((y : ZMod (3 ^ (n + k))) - z.1).val / 3 ^ n
            have hm_lt : m < 3 ^ k :=
              Nat.div_lt_of_lt_mul (lt_of_lt_of_eq ((y : ZMod (3 ^ (n + k))) - z.1).val_lt (pow_add 3 n k))
            have hprod_eq : (twoInvMod (3 ^ k)) ^ s * ((2 : ZMod (3 ^ k)) ^ s * (m : ZMod (3 ^ k))) =
                (m : ZMod (3 ^ k)) := by
              rw [← mul_assoc, twoInvMod_pow_mul_two_pow (three_pow_odd k), one_mul]
            rw [hprod_eq, ZMod.val_natCast, Nat.mod_eq_of_lt hm_lt]
            have h3nm : 3 ^ n * m = ((y : ZMod (3 ^ (n + k))) - z.1).val := by
              have h := Nat.div_add_mod ((y : ZMod (3 ^ (n + k))) - z.1).val (3 ^ n)
              rw [hmod0, add_zero] at h
              exact h
            rw [h3nm, ZMod.natCast_zmod_val]
            ring
          right_inv := fun r => by
            dsimp only
            set t := (twoInvMod (3 ^ k)) ^ s * r
            have hsub : (y : ZMod (3 ^ (n + k))) -
                ((y : ZMod (3 ^ (n + k))) - ((3 ^ n * t.val : ℕ) : ZMod (3 ^ (n + k)))) =
                ((3 ^ n * t.val : ℕ) : ZMod (3 ^ (n + k))) := by ring
            rw [hsub]
            have hlt : 3 ^ n * t.val < 3 ^ (n + k) := by
              rw [pow_add]
              exact Nat.mul_lt_mul_of_pos_left t.val_lt (by positivity)
            rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt, Nat.mul_div_right _ (by positivity),
              ZMod.natCast_zmod_val]
            dsimp only [t]
            rw [← mul_assoc, two_pow_mul_twoInvMod_pow (three_pow_odd k), one_mul] }
      let Φ : ZMod D × Fy ≃ ZMod q := (Equiv.prodCongr eD e3).trans crt.toEquiv.symm
      have hinv_eq : ∀ (w : Fin n → ℕ) (hsum : gapSum w = s) (hc : wordCompat n s w y),
          let z_w : Fy := ⟨wordBMod (3 ^ (n + k)) w, by
            rw [zmodThreeProjLe_wordBMod]
            have h2w : wordBMod (3 ^ n) w * (2 : ZMod (3 ^ n)) ^ s =
                (y : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n)) ^ s := by
              rw [← hsum, wordBMod_mul_two_pow (three_pow_odd n), hsum]
              unfold wordCompat at hc
              have hcast : ((wordNum w : ℕ) : ZMod (3 ^ n)) = ((2 ^ s * y : ℕ) : ZMod (3 ^ n)) := by
                rw [ZMod.natCast_eq_natCast_iff']
                exact hc.symm
              simpa [mul_comm] using hcast
            calc wordBMod (3 ^ n) w
                = wordBMod (3 ^ n) w * ((2 : ZMod (3 ^ n)) ^ s * (twoInvMod (3 ^ n)) ^ s) := by
                    rw [two_pow_mul_twoInvMod_pow (three_pow_odd n), mul_one]
              _ = (wordBMod (3 ^ n) w * (2 : ZMod (3 ^ n)) ^ s) * (twoInvMod (3 ^ n)) ^ s := by
                    ring
              _ = ((y : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n)) ^ s) * (twoInvMod (3 ^ n)) ^ s := by
                    rw [h2w]
              _ = (y : ZMod (3 ^ n)) * ((2 : ZMod (3 ^ n)) ^ s * (twoInvMod (3 ^ n)) ^ s) := by
                    ring
              _ = (y : ZMod (3 ^ n)) := by
                    rw [two_pow_mul_twoInvMod_pow (three_pow_odd n), mul_one]⟩
          invWordMod n s q w y = Φ (wordBMod D w, z_w) := by
        intro w hsum hc z_w
        apply crt.injective
        have hΦ : crt (Φ (wordBMod D w, z_w)) = (eD (wordBMod D w), e3 z_w) := by
          dsimp only [Φ]
          exact crt.toEquiv.apply_symm_apply (eD (wordBMod D w), e3 z_w)
        rw [hΦ]
        let I : ℤ := ((2 ^ s * y : ℤ) - (wordNum w : ℤ)) / (3 ^ n : ℤ)
        have hI_eq : (3 ^ n : ℤ) * I = (2 ^ s * y : ℤ) - (wordNum w : ℤ) := by
          have hdvd : (3 ^ n : ℤ) ∣ (2 ^ s * y : ℤ) - (wordNum w : ℤ) := by
            unfold wordCompat at hc
            have hcZ : ((2 ^ s * y : ℕ) : ℤ) % ((3 ^ n : ℕ) : ℤ) =
                ((wordNum w : ℕ) : ℤ) % ((3 ^ n : ℕ) : ℤ) := by exact_mod_cast hc
            have hmod : (((2 ^ s * y : ℕ) : ℤ) - ((wordNum w : ℕ) : ℤ)) % ((3 ^ n : ℕ) : ℤ) = 0 :=
              Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcZ
            push_cast at hmod
            exact Int.dvd_of_emod_eq_zero hmod
          exact Int.mul_ediv_cancel' hdvd
        have hinv_I : invWordMod n s q w y = (I : ZMod q) := rfl
        have hcrt_I : crt (invWordMod n s q w y) = ((I : ZMod D), (I : ZMod (3 ^ k))) := by
          rw [hinv_I, map_intCast]; rfl
        have hcrt_fst : (crt (invWordMod n s q w y)).1 = (I : ZMod D) := congrArg Prod.fst hcrt_I
        have hcrt_snd : (crt (invWordMod n s q w y)).2 = (I : ZMod (3 ^ k)) := congrArg Prod.snd hcrt_I
        apply Prod.ext
        · rw [hcrt_fst]
          have hID : (3 : ZMod D) ^ n * (I : ZMod D) =
              (2 : ZMod D) ^ s * ((y : ZMod D) - wordBMod D w) := by
            have h1 : (((3 ^ n : ℤ) * I : ℤ) : ZMod D) =
                (((2 ^ s * y : ℤ) - (wordNum w : ℤ) : ℤ) : ZMod D) := by rw [hI_eq]
            push_cast at h1
            rw [h1, ← hsum, ← wordBMod_mul_two_pow hDodd w, hsum]
            ring
          dsimp only [eD]
          calc (I : ZMod D)
              = ((threeInvMod D) ^ n * (3 : ZMod D) ^ n) * (I : ZMod D) := by
                  rw [← mul_pow, mul_comm (threeInvMod D) 3, three_mul_threeInvMod hD3,
                    one_pow, one_mul]
            _ = (threeInvMod D) ^ n * ((3 : ZMod D) ^ n * (I : ZMod D)) := by ring
            _ = (threeInvMod D) ^ n * ((2 : ZMod D) ^ s * ((y : ZMod D) - wordBMod D w)) := by
                  rw [hID]
            _ = (threeInvMod D) ^ n * (2 : ZMod D) ^ s * ((y : ZMod D) - wordBMod D w) := by ring
        · rw [hcrt_snd]
          dsimp only [e3]
          set m := ((y : ZMod (3 ^ (n + k))) - z_w.1).val / 3 ^ n
          have hmod0 : ((y : ZMod (3 ^ (n + k))) - z_w.1).val % 3 ^ n = 0 := by
            have hdiff_proj : zmodThreeProjLe (Nat.le_add_right n k)
                ((y : ZMod (3 ^ (n + k))) - z_w.1) = 0 := by
              rw [map_sub, map_natCast, z_w.2, sub_self]
            have h1 := zmodThreeProjLe_eq_natCast_val (Nat.le_add_right n k)
              ((y : ZMod (3 ^ (n + k))) - z_w.1)
            rw [hdiff_proj] at h1
            have hv := congrArg ZMod.val h1.symm
            rw [ZMod.val_natCast, ZMod.val_zero] at hv
            exact hv
          have h3nm : 3 ^ n * m = ((y : ZMod (3 ^ (n + k))) - z_w.1).val := by
            have h := Nat.div_add_mod ((y : ZMod (3 ^ (n + k))) - z_w.1).val (3 ^ n)
            rw [hmod0, add_zero] at h
            exact h
          have hcong : (((3 ^ n : ℤ) * I : ℤ) : ZMod (3 ^ (n + k))) =
              (((3 ^ n : ℤ) * ((2 ^ s * m : ℕ) : ℤ) : ℤ) : ZMod (3 ^ (n + k))) := by
            have h1 : (((3 ^ n : ℤ) * I : ℤ) : ZMod (3 ^ (n + k))) =
                (((2 ^ s * y : ℤ) - (wordNum w : ℤ) : ℤ) : ZMod (3 ^ (n + k))) := by rw [hI_eq]
            have h2 : (((2 ^ s * y : ℤ) - (wordNum w : ℤ) : ℤ) : ZMod (3 ^ (n + k))) =
                (2 : ZMod (3 ^ (n + k))) ^ s * ((y : ZMod (3 ^ (n + k))) - z_w.1) := by
              push_cast
              dsimp only [z_w]
              rw [← hsum, ← wordBMod_mul_two_pow (three_pow_odd (n + k)) w, hsum]
              ring
            have h3 : (y : ZMod (3 ^ (n + k))) - z_w.1 = ((3 ^ n * m : ℕ) : ZMod (3 ^ (n + k))) := by
              rw [h3nm, ZMod.natCast_zmod_val]
            rw [h1, h2, h3]
            push_cast
            ring
          have hres := zmod_cancel_three_pow hcong
          simpa using hres
      have htrans_eq :
          transferOp n s q f y =
            ((3 ^ n : ℕ) : ℝ) *
              ∑ d : ZMod D, ∑ z : Fy, capHist G n D (n + k) s d z.1 * f (Φ (d, z)) := by
        unfold transferOp
        rw [div_mul_eq_mul_div, mul_div_assoc]
        congr 1
        have hword_sum :
            (∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y), f (invWordMod n s q w y)) /
              ((2 ^ s : ℕ) : ℝ) =
            ∑ w ∈ (Finset.univ : Finset (Fin n → Fin G)).filter (fun w =>
                gapSum (toWord w) = s ∧ wordCompat n s (toWord w) y),
              capWordProb G n w * f (invWordMod n s q (toWord w) y) := by
          rw [Finset.sum_div]
          refine Finset.sum_bij (fun w hw => fun i =>
              ⟨w i - 1, by
                have hw' := (Finset.mem_filter.mp hw).1
                simp only [wordsOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hw'
                have hi := hw'.1 i
                omega⟩) ?_ ?_ ?_ ?_
          · intro w hw
            have hwf := Finset.mem_filter.mp hw
            have hw' := hwf.1
            simp only [wordsOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hw'
            have hto : toWord (fun i : Fin n => (⟨w i - 1, by have := hw'.1 i; omega⟩ : Fin G)) = w := by
              funext i; unfold toWord; dsimp only; have := (hw'.1 i).1; omega
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, hto]
            exact ⟨hw'.2, hwf.2⟩
          · intro w₁ hw₁ w₂ hw₂ heq
            have h1 := (Finset.mem_filter.mp hw₁).1
            have h2 := (Finset.mem_filter.mp hw₂).1
            simp only [wordsOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at h1 h2
            funext i
            have hi := congrArg Fin.val (congrFun heq i)
            dsimp only at hi
            have := (h1.1 i).1; have := (h2.1 i).1; omega
          · intro w hw
            have hwf := (Finset.mem_filter.mp hw).2
            refine ⟨toWord w, ?_, ?_⟩
            · simp only [Finset.mem_filter, wordsOfSum, Fintype.mem_piFinset, Finset.mem_Icc]
              refine ⟨⟨fun i => ⟨toWord_pos w i, ?_⟩, hwf.1⟩, hwf.2⟩
              rw [← hwf.1]
              unfold gapSum
              exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            · funext i; apply Fin.ext; unfold toWord; dsimp only; omega
          · intro w hw
            have hwf := Finset.mem_filter.mp hw
            have hw' := hwf.1
            simp only [wordsOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hw'
            let w' : Fin n → Fin G := fun i => ⟨w i - 1, by have := hw'.1 i; omega⟩
            have hto : toWord w' = w := by
              funext i; unfold toWord w'; dsimp only; have := (hw'.1 i).1; omega
            have hprob : capWordProb G n w' = ((2 : ℝ)⁻¹) ^ s := by
              rw [capWordProb_eq_inv_two_pow w' (by rw [hto, hw'.2]; exact hs_lt_G), hto, hw'.2]
            rw [hto, hprob, inv_pow]
            push_cast
            ring
        have hgroup :
            ∑ d : ZMod D, ∑ z : Fy, capHist G n D (n + k) s d z.1 * f (Φ (d, z)) =
            ∑ p : ZMod D × Fy,
              ∑ w ∈ (Finset.univ : Finset (Fin n → Fin G)).filter (fun w =>
                  gapSum (toWord w) = s ∧ wordBMod D (toWord w) = p.1 ∧
                    wordBMod (3 ^ (n + k)) (toWord w) = p.2.1),
                capWordProb G n w * f (invWordMod n s q (toWord w) y) := by
          rw [← Fintype.sum_prod_type (fun p : ZMod D × Fy =>
            capHist G n D (n + k) s p.1 p.2.1 * f (Φ p))]
          apply Finset.sum_congr rfl; intro ⟨d, z⟩ _
          unfold capHist capHistOn
          have hfilt_eq :
              (Finset.univ : Finset (Fin n → Fin G)).filter (fun w =>
                True ∧ gapSum (toWord w) = s ∧ wordBMod D (toWord w) = d ∧
                  wordBMod (3 ^ (n + k)) (toWord w) = z.1) =
              (Finset.univ : Finset (Fin n → Fin G)).filter (fun w =>
                gapSum (toWord w) = s ∧ wordBMod D (toWord w) = d ∧
                  wordBMod (3 ^ (n + k)) (toWord w) = z.1) := by
            ext w; simp
          rw [hfilt_eq, Finset.sum_mul]
          apply Finset.sum_congr rfl; intro w hw
          have hwf := (Finset.mem_filter.mp hw).2
          have hsum_w : gapSum (toWord w) = s := hwf.1
          have hd_w : wordBMod D (toWord w) = d := hwf.2.1
          have hz_w : wordBMod (3 ^ (n + k)) (toWord w) = z.1 := hwf.2.2
          have hcompat : wordCompat n s (toWord w) y := by
            unfold wordCompat
            have hproj : wordBMod (3 ^ n) (toWord w) = (y : ZMod (3 ^ n)) := by
              rw [← zmodThreeProjLe_wordBMod (Nat.le_add_right n k), hz_w, z.2]
            have hmul : (wordNum (toWord w) : ZMod (3 ^ n)) = ((2 ^ s * y : ℕ) : ZMod (3 ^ n)) := by
              rw [← wordBMod_mul_two_pow (three_pow_odd n), hsum_w, hproj]
              push_cast; ring
            have hv := congrArg ZMod.val hmul
            rw [ZMod.val_natCast, ZMod.val_natCast] at hv
            exact hv.symm
          have hinv := hinv_eq (toWord w) hsum_w hcompat
          dsimp only at hinv
          have hpair : (wordBMod D (toWord w),
              (⟨wordBMod (3 ^ (n + k)) (toWord w), by rw [hz_w]; exact z.2⟩ : Fy)) = (d, z) :=
            Prod.ext hd_w (Subtype.ext hz_w)
          rw [hinv, hpair]
        rw [hword_sum, hgroup]
        symm
        rw [← Finset.sum_biUnion]
        · congr 1
          ext w
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
          constructor
          · rintro ⟨⟨d, z⟩, hsum, _, hz⟩
            refine ⟨hsum, ?_⟩
            unfold wordCompat
            have hproj : wordBMod (3 ^ n) (toWord w) = (y : ZMod (3 ^ n)) := by
              rw [← zmodThreeProjLe_wordBMod (Nat.le_add_right n k), hz, z.2]
            have hmul : (wordNum (toWord w) : ZMod (3 ^ n)) = ((2 ^ s * y : ℕ) : ZMod (3 ^ n)) := by
              rw [← wordBMod_mul_two_pow (three_pow_odd n), hsum, hproj]
              push_cast; ring
            have hv := congrArg ZMod.val hmul
            rw [ZMod.val_natCast, ZMod.val_natCast] at hv
            exact hv.symm
          · rintro ⟨hsum, hc⟩
            have hproj : zmodThreeProjLe (Nat.le_add_right n k) (wordBMod (3 ^ (n + k)) (toWord w)) =
                (y : ZMod (3 ^ n)) := by
              rw [zmodThreeProjLe_wordBMod]
              have h2w : wordBMod (3 ^ n) (toWord w) * (2 : ZMod (3 ^ n)) ^ s =
                  (y : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n)) ^ s := by
                rw [← hsum, wordBMod_mul_two_pow (three_pow_odd n), hsum]
                unfold wordCompat at hc
                have hcast : ((wordNum (toWord w) : ℕ) : ZMod (3 ^ n)) =
                    ((2 ^ s * y : ℕ) : ZMod (3 ^ n)) := by
                  rw [ZMod.natCast_eq_natCast_iff']; exact hc.symm
                simpa [mul_comm] using hcast
              calc wordBMod (3 ^ n) (toWord w)
                  = wordBMod (3 ^ n) (toWord w) * ((2 : ZMod (3 ^ n)) ^ s * (twoInvMod (3 ^ n)) ^ s) := by
                      rw [two_pow_mul_twoInvMod_pow (three_pow_odd n), mul_one]
                _ = (wordBMod (3 ^ n) (toWord w) * (2 : ZMod (3 ^ n)) ^ s) * (twoInvMod (3 ^ n)) ^ s := by
                      ring
                _ = ((y : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n)) ^ s) * (twoInvMod (3 ^ n)) ^ s := by
                      rw [h2w]
                _ = (y : ZMod (3 ^ n)) := by
                      rw [mul_assoc, two_pow_mul_twoInvMod_pow (three_pow_odd n), mul_one]
            exact ⟨(wordBMod D (toWord w), ⟨wordBMod (3 ^ (n + k)) (toWord w), hproj⟩),
              hsum, rfl, rfl⟩
        · intro p₁ _ p₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro w h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          apply hne
          exact Prod.ext (h1.2.1.symm.trans h2.2.1) (Subtype.ext (h1.2.2.symm.trans h2.2.2))
      have hunif_zero :
          ∑ d : ZMod D, ∑ z : Fy,
            (capHistNoD G n n s (y : ZMod (3 ^ n)) / ((q : ℕ) : ℝ)) * f (Φ (d, z)) = 0 := by
        simp_rw [← Finset.mul_sum]
        rw [← Fintype.sum_prod_type (fun p : ZMod D × Fy => f (Φ p))]
        have hsum_f : ∑ p : ZMod D × Fy, f (Φ p) = 0 := by
          rw [Equiv.sum_comp Φ f, hf0]
        rw [hsum_f, mul_zero]
      rw [htrans_eq]
      have hsub :
          ∑ d : ZMod D, ∑ z : Fy, capHist G n D (n + k) s d z.1 * f (Φ (d, z)) =
          ∑ d : ZMod D, ∑ z : Fy,
            (capHist G n D (n + k) s d z.1 -
              capHistNoD G n n s (y : ZMod (3 ^ n)) / ((q : ℕ) : ℝ)) * f (Φ (d, z)) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, hunif_zero, sub_zero]
      rw [hsub, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ ((3 ^ n : ℕ) : ℝ))]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc |∑ d : ZMod D, ∑ z : Fy,
              (capHist G n D (n + k) s d z.1 -
                capHistNoD G n n s (y : ZMod (3 ^ n)) / ((q : ℕ) : ℝ)) * f (Φ (d, z))|
          ≤ ∑ d : ZMod D, |∑ z : Fy,
              (capHist G n D (n + k) s d z.1 -
                capHistNoD G n n s (y : ZMod (3 ^ n)) / ((q : ℕ) : ℝ)) * f (Φ (d, z))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d : ZMod D, ∑ z : Fy,
              |(capHist G n D (n + k) s d z.1 -
                capHistNoD G n n s (y : ZMod (3 ^ n)) / ((q : ℕ) : ℝ)) * f (Φ (d, z))| :=
            Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
        _ ≤ ∑ d : ZMod D, ∑ z : Fy,
              |capHist G n D (n + k) s d z.1 -
                capHistNoD G n n s (y : ZMod (3 ^ n)) / ((q : ℕ) : ℝ)| := by
            apply Finset.sum_le_sum; intro d _
            apply Finset.sum_le_sum; intro z _
            rw [abs_mul]
            exact mul_le_of_le_one_right (abs_nonneg _) (hf1 (Φ (d, z)))
        _ = ∑ d : ZMod D,
              ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ (n + k)))).filter
                (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = (y : ZMod (3 ^ n))),
                |capHist G n D (n + k) s d z -
                  capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| := by
            apply Finset.sum_congr rfl; intro d _
            refine Finset.sum_bij (fun (z : Fy) _ => z.1) ?_ ?_ ?_ ?_
            · intro z _; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩
            · intro z₁ _ z₂ _ h; exact Subtype.ext h
            · intro z hz; exact ⟨⟨z, (Finset.mem_filter.mp hz).2⟩, Finset.mem_univ _, rfl⟩
            · intro z _; rw [z.2]
    have hsum_y := Finset.sum_le_sum (fun y (_ : y ∈ Finset.range (3 ^ n * q)) => hy_bound y)
    rw [← Finset.mul_sum] at hsum_y
    have hswap :
        ∑ y ∈ Finset.range (3 ^ n * q),
          ∑ d : ZMod D,
            ∑ z ∈ (Finset.univ : Finset (ZMod (3 ^ (n + k)))).filter
              (fun z => zmodThreeProjLe (Nat.le_add_right n k) z = (y : ZMod (3 ^ n))),
              |capHist G n D (n + k) s d z -
                capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| =
        (q : ℝ) * ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |capHist G n D (n + k) s d z -
            capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro d _
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro z _
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard := card_range_mul_zmod_eq n q (zmodThreeProjLe (Nat.le_add_right n k) z)
      have hfilt_eq :
          (Finset.range (3 ^ n * q)).filter
            (fun (y : ℕ) => zmodThreeProjLe (Nat.le_add_right n k) z = (y : ZMod (3 ^ n))) =
          (Finset.range (3 ^ n * q)).filter
            (fun (y : ℕ) => (y : ZMod (3 ^ n)) = zmodThreeProjLe (Nat.le_add_right n k) z) := by
        ext y; simp [eq_comm]
      rw [hfilt_eq, hcard]
    rw [hswap] at hsum_y
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hdenom_pos : (0 : ℝ) < ((3 ^ n * q : ℕ) : ℝ) := by push_cast; positivity
    rw [div_le_iff₀ hdenom_pos]
    push_cast at hsum_y ⊢
    linarith
  calc ∑ s ∈ Finset.Icc n (4 * n),
        (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ)
      ≤ ∑ s ∈ Finset.Icc n (4 * n), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |capHist G n D (n + k) s d z -
            capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| :=
        Finset.sum_le_sum hs_bound
    _ ≤ ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |capHist G n D (n + k) s d z -
            capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro s hs
          rw [Finset.mem_Icc] at hs
          rw [Finset.mem_range]
          dsimp only [G]; nlinarith
        · intro s _ _
          exact Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))

/-- Trivial uniform bound `≤ 1` on the transfer operator sum for all `n ≥ 1` (handles small `n`). -/
theorem transferOp_sum_le_one {q : ℕ} [NeZero q] (n : ℕ) (hn : 1 ≤ n)
    (f : ZMod q → ℝ) (hf1 : ∀ r, |f r| ≤ 1) :
    ∑ s ∈ Finset.Icc n (4 * n),
      (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤ 1 := by
  have : NeZero (3 ^ n) := ⟨by positivity⟩
  let G := 4 * n + 1
  have h1 : ∀ s ∈ Finset.Icc n (4 * n),
      (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
        ((wordsOfSum n s).card : ℝ) / ((2 ^ s : ℕ) : ℝ) := by
    intro s _
    have hy : ∀ y ∈ Finset.range (3 ^ n * q),
        |transferOp n s q f y| ≤
          ((3 ^ n : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ) *
            (((wordsOfSum n s).filter (fun w => wordCompat n s w y)).card : ℝ) := by
      intro y _
      unfold transferOp
      rw [abs_mul, abs_of_nonneg (by positivity)]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc |∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y), f (invWordMod n s q w y)|
          ≤ ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y), |f (invWordMod n s q w y)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y), (1 : ℝ) :=
            Finset.sum_le_sum (fun w _ => hf1 _)
        _ = (((wordsOfSum n s).filter (fun w => wordCompat n s w y)).card : ℝ) := by simp
    have hsum_y := Finset.sum_le_sum hy
    rw [← Finset.mul_sum] at hsum_y
    have hcount :
        ∑ y ∈ Finset.range (3 ^ n * q),
          (((wordsOfSum n s).filter (fun w => wordCompat n s w y)).card : ℝ) =
        (q : ℝ) * ((wordsOfSum n s).card : ℝ) := by
      have hnat :
          ∑ y ∈ Finset.range (3 ^ n * q),
            ((wordsOfSum n s).filter (fun w => wordCompat n s w y)).card =
          q * (wordsOfSum n s).card := by
        simp_rw [Finset.card_filter]
        rw [Finset.sum_comm]
        have hperw : ∀ w ∈ wordsOfSum n s,
            ∑ y ∈ Finset.range (3 ^ n * q), (if wordCompat n s w y then 1 else 0) = q := by
          intro w _
          rw [← Finset.card_filter]
          have hfilt : (Finset.range (3 ^ n * q)).filter (fun y => wordCompat n s w y) =
              (Finset.range (3 ^ n * q)).filter
                (fun (y : ℕ) => (y : ZMod (3 ^ n)) = (wordNum w : ZMod (3 ^ n)) * (twoInvMod (3 ^ n)) ^ s) := by
            ext y
            simp only [Finset.mem_filter, and_congr_right_iff]
            intro _
            unfold wordCompat
            constructor
            · intro hc
              have hcast : ((2 ^ s * y : ℕ) : ZMod (3 ^ n)) = ((wordNum w : ℕ) : ZMod (3 ^ n)) := by
                rw [ZMod.natCast_eq_natCast_iff']; exact hc
              push_cast at hcast
              calc (y : ZMod (3 ^ n))
                  = ((twoInvMod (3 ^ n)) ^ s * (2 : ZMod (3 ^ n)) ^ s) * (y : ZMod (3 ^ n)) := by
                      rw [twoInvMod_pow_mul_two_pow (three_pow_odd n), one_mul]
                _ = (twoInvMod (3 ^ n)) ^ s * ((2 : ZMod (3 ^ n)) ^ s * (y : ZMod (3 ^ n))) := by ring
                _ = (twoInvMod (3 ^ n)) ^ s * (wordNum w : ZMod (3 ^ n)) := by rw [hcast]
                _ = (wordNum w : ZMod (3 ^ n)) * (twoInvMod (3 ^ n)) ^ s := by ring
            · intro heq
              have hmul : ((2 ^ s * y : ℕ) : ZMod (3 ^ n)) = ((wordNum w : ℕ) : ZMod (3 ^ n)) := by
                push_cast
                rw [heq]
                calc (2 : ZMod (3 ^ n)) ^ s * ((wordNum w : ZMod (3 ^ n)) * (twoInvMod (3 ^ n)) ^ s)
                    = (wordNum w : ZMod (3 ^ n)) *
                        ((2 : ZMod (3 ^ n)) ^ s * (twoInvMod (3 ^ n)) ^ s) := by ring
                  _ = (wordNum w : ZMod (3 ^ n)) := by
                        rw [two_pow_mul_twoInvMod_pow (three_pow_odd n), mul_one]
              have hv := congrArg ZMod.val hmul
              rw [ZMod.val_natCast, ZMod.val_natCast] at hv
              exact hv
          rw [hfilt]
          exact card_range_mul_zmod_eq n q _
        rw [Finset.sum_congr rfl hperw, Finset.sum_const, smul_eq_mul, mul_comm]
      exact_mod_cast hnat
    rw [hcount] at hsum_y
    have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
    have hdenom_pos : (0 : ℝ) < ((3 ^ n * q : ℕ) : ℝ) := by push_cast; positivity
    rw [div_le_iff₀ hdenom_pos]
    push_cast at hsum_y ⊢
    calc ∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|
        ≤ (3 : ℝ) ^ n / (2 : ℝ) ^ s * ((q : ℝ) * ((wordsOfSum n s).card : ℝ)) := hsum_y
      _ = ((wordsOfSum n s).card : ℝ) / (2 : ℝ) ^ s * ((3 : ℝ) ^ n * (q : ℝ)) := by ring
  calc ∑ s ∈ Finset.Icc n (4 * n),
        (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ)
      ≤ ∑ s ∈ Finset.Icc n (4 * n), ((wordsOfSum n s).card : ℝ) / ((2 ^ s : ℕ) : ℝ) :=
        Finset.sum_le_sum h1
    _ = ∑ s ∈ Finset.Icc n (4 * n),
          ∑ w ∈ (Finset.univ : Finset (Fin n → Fin G)).filter (fun w => gapSum (toWord w) = s),
            capWordProb G n w := by
        apply Finset.sum_congr rfl; intro s hs
        have hs_lt_G : s < G := by have := (Finset.mem_Icc.mp hs).2; dsimp only [G]; omega
        have hprob : ∀ w ∈ (Finset.univ : Finset (Fin n → Fin G)).filter (fun w => gapSum (toWord w) = s),
            capWordProb G n w = 1 / ((2 ^ s : ℕ) : ℝ) := by
          intro w hw
          have hsw := (Finset.mem_filter.mp hw).2
          rw [capWordProb_eq_inv_two_pow w (by omega), hsw, inv_pow, one_div]
          push_cast; rfl
        rw [Finset.sum_congr rfl hprob, Finset.sum_const, nsmul_eq_mul, mul_one_div]
        congr 1
        norm_cast
        symm
        refine Finset.card_bij (fun w hw => toWord w) ?_ ?_ ?_
        · intro w hw
          have hsw := (Finset.mem_filter.mp hw).2
          simp only [wordsOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc]
          refine ⟨fun i => ⟨toWord_pos w i, ?_⟩, hsw⟩
          rw [← hsw]; unfold gapSum
          exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
        · intro w₁ _ w₂ _ h; exact toWord_inj h
        · intro w hw
          simp only [wordsOfSum, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Icc] at hw
          refine ⟨fun i => ⟨w i - 1, by have := hw.1 i; omega⟩, ?_, ?_⟩
          · have hto : toWord (fun i : Fin n => (⟨w i - 1, by have := hw.1 i; omega⟩ : Fin G)) = w := by
              funext i; unfold toWord; dsimp only; have := (hw.1 i).1; omega
            simp [hto, hw.2]
          · funext i; unfold toWord; dsimp only; have := (hw.1 i).1; omega
    _ ≤ ∑ w : Fin n → Fin G, capWordProb G n w := by
        rw [← Finset.sum_biUnion]
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            (fun w _ _ => capWordProb_nonneg G n w)
        · intro s₁ _ s₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]; intro w h1 h2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
          exact hne (h1.symm.trans h2)
    _ = 1 := sum_capWordProb_eq_one (by dsimp [G]; omega) n

/-- Factor any odd positive integer `q` as `q = D * 3 ^ k` with `D % 2 = 1` and `D % 3 ≠ 0`. -/
theorem factor_odd_three_pow (q : ℕ) (hq0 : q ≠ 0) (hqodd : q % 2 = 1) :
    ∃ D k : ℕ, q = D * 3 ^ k ∧ D % 2 = 1 ∧ D % 3 ≠ 0 := by
  induction q using Nat.strong_induction_on with
  | ind q ih =>
    by_cases h3 : q % 3 = 0
    · have hq3_pos : 0 < q / 3 := by omega
      have hq3_lt : q / 3 < q := by omega
      have hq3_odd : (q / 3) % 2 = 1 := by omega
      obtain ⟨D, k, heq, hD2, hD3⟩ := ih (q / 3) hq3_lt (by omega) hq3_odd
      refine ⟨D, k + 1, ?_, hD2, hD3⟩
      calc q = (q / 3) * 3 := by omega
        _ = (D * 3 ^ k) * 3 := by rw [heq]
        _ = D * 3 ^ (k + 1) := by rw [pow_succ]; ring
    · exact ⟨q, 0, by simp, hqodd, h3⟩

/-- Factored version of `TransferDecay` for `q = D * 3 ^ k` with `(D, 6) = 1`. -/
theorem transfer_decay_factored (D k : ℕ) [NeZero D] (hDodd : D % 2 = 1) (hD3 : D % 3 ≠ 0)
    (f : ZMod (D * 3 ^ k) → ℝ) (hf0 : ∑ r : ZMod (D * 3 ^ k), f r = 0)
    (hf1 : ∀ r, |f r| ≤ 1) (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
      ∑ s ∈ Finset.Icc n (4 * n),
        (∑ y ∈ Finset.range (3 ^ n * (D * 3 ^ k)), |transferOp n s (D * 3 ^ k) f y|) /
          ((3 ^ n * (D * 3 ^ k) : ℕ) : ℝ) ≤
      C / ((n + 1 : ℕ) : ℝ) ^ A := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (D * 3 ^ k) := ⟨by have := NeZero.ne D; positivity⟩
  obtain ⟨C_band, hC_band_nn, N₁, hband⟩ := tritTV_band_bound D k A hDodd
  let m := 10 * (A + 2)
  have hex_modD : ∃ C_D : ℝ, 0 ≤ C_D ∧ ∃ N₂ : ℕ, ∀ n ≥ N₂,
      let H := (n / 16 ^ m) / 32
      let G := 4 * n + 1
      H ≤ n ∧
      ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n - H)),
          |capHist G n D (n - H) s d z - capHistNoD G n (n - H) s z / (D : ℝ)| ≤
        C_D / ((n + 1 : ℕ) : ℝ) ^ A := by
    by_cases hD1 : D = 1
    · subst hD1
      refine ⟨0, le_rfl, 1, fun n _ => ⟨?_, ?_⟩⟩
      · have : n / 16 ^ m ≤ n := Nat.div_le_self n _
        omega
      · push_cast; rw [modD_refresh_one]; simp
    · have hD2 : 2 ≤ D := by have := NeZero.one_le (n := D); omega
      let β : ℝ := 1 - (D : ℝ) / (8 : ℝ) ^ (D - 1)
      have hβ0 : 0 < β := by
        dsimp only [β]
        have h1 : (D : ℝ) ≤ (2 : ℝ) ^ (D - 1) := by exact_mod_cast le_two_pow_pred D (by omega)
        have h2 : (2 : ℝ) ^ (D - 1) < (8 : ℝ) ^ (D - 1) := by
          have : 2 ^ (D - 1) < 8 ^ (D - 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
          exact_mod_cast this
        have hdiv : (D : ℝ) / (8 : ℝ) ^ (D - 1) < 1 := by
          rw [div_lt_one (by positivity)]; linarith
        linarith
      have hβ1 : β < 1 := by
        dsimp only [β]
        have : (0 : ℝ) < (D : ℝ) / (8 : ℝ) ^ (D - 1) := by positivity
        linarith
      obtain ⟨C_exp, hC_exp_nn, hexp⟩ := exp_decay_le_inv_poly hβ0 hβ1 A
      let step : ℕ := 16 ^ m * 32 * (2 * (D - 1))
      have hDm1 : 0 < D - 1 := by omega
      have hstep_pos : 0 < step := by dsimp only [step]; positivity
      let C_D : ℝ := 2 * C_exp * (3 * (step : ℝ)) ^ A
      refine ⟨C_D, by positivity, max 4 (2 * step), fun n hn => ?_⟩
      have hn1 : 4 ≤ n := le_trans (le_max_left _ _) hn
      have hn2 : 2 * step ≤ n := le_trans (le_max_right _ _) hn
      let H := (n / 16 ^ m) / 32
      let K := H / (2 * (D - 1))
      have hHn : H ≤ n := by
        have : n / 16 ^ m ≤ n := Nat.div_le_self n _
        omega
      have hK_eq : K = n / step := by
        dsimp only [K, H, step]
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_assoc]
      have hK_ge1 : 1 ≤ K := by
        rw [hK_eq]
        exact (Nat.le_div_iff_mul_le hstep_pos).mpr (by omega)
      have hn1_le_K : ((n + 1 : ℕ) : ℝ) ≤ 3 * (step : ℝ) * (K : ℝ) := by
        have hdiv : n < step * (K + 1) := by
          rw [hK_eq]; exact Nat.lt_mul_div_succ n hstep_pos
        have h3 : n + 1 ≤ 3 * step * K := by
          have : step * (K + 1) = step * K + step := by ring
          have : step ≤ step * K := Nat.le_mul_of_pos_right step (by omega)
          nlinarith
        exact_mod_cast h3
      refine ⟨hHn, ?_⟩
      have href := modD_refresh_bound (G := 4 * n + 1) (n := n) (H := H) (D := D)
        hD2 hDodd hD3 (by omega) hHn
      have hdec := hexp K hK_ge1
      have hK_pos : (0 : ℝ) < (K : ℝ) := by exact_mod_cast (show 0 < K by omega)
      calc ∑ s ∈ Finset.range (n * (4 * n + 1) + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n - H)),
              |capHist (4 * n + 1) n D (n - H) s d z - capHistNoD (4 * n + 1) n (n - H) s z / (D : ℝ)|
          ≤ 2 * β ^ K := href
        _ ≤ 2 * (C_exp / (K : ℝ) ^ A) := mul_le_mul_of_nonneg_left hdec (by norm_num)
        _ ≤ C_D / ((n + 1 : ℕ) : ℝ) ^ A := by
            rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hK_pos A) (by positivity)]
            have hpow : ((n + 1 : ℕ) : ℝ) ^ A ≤ (3 * (step : ℝ)) ^ A * (K : ℝ) ^ A := by
              rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hn1_le_K A
            dsimp only [C_D]
            calc 2 * C_exp * ((n + 1 : ℕ) : ℝ) ^ A
                ≤ 2 * C_exp * ((3 * (step : ℝ)) ^ A * (K : ℝ) ^ A) :=
                  mul_le_mul_of_nonneg_left hpow (by positivity)
              _ = 2 * C_exp * (3 * (step : ℝ)) ^ A * (K : ℝ) ^ A := by ring
  obtain ⟨C_D, hC_D_nn, N₂, hmodD⟩ := hex_modD
  let N₀ : ℕ := max (max N₁ N₂) 1
  let C_big : ℝ := 2 * ((2 * C_band) + C_D)
  let C_final : ℝ := max C_big (((N₀ + 1 : ℕ) : ℝ) ^ A)
  refine ⟨C_final, by positivity, fun n hn => ?_⟩
  by_cases hsmall : n < N₀
  · have h1 := transferOp_sum_le_one n hn f hf1
    have hpow : ((n + 1 : ℕ) : ℝ) ^ A ≤ ((N₀ + 1 : ℕ) : ℝ) ^ A := by
      exact_mod_cast Nat.pow_le_pow_left (by omega : n + 1 ≤ N₀ + 1) A
    have hleC : ((N₀ + 1 : ℕ) : ℝ) ^ A ≤ C_final := by
      dsimp only [C_final]; exact le_max_right _ _
    have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) ^ A := by positivity
    rw [le_div_iff₀ hpos]
    calc (∑ s ∈ Finset.Icc n (4 * n),
            (∑ y ∈ Finset.range (3 ^ n * (D * 3 ^ k)), |transferOp n s (D * 3 ^ k) f y|) /
              ((3 ^ n * (D * 3 ^ k) : ℕ) : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ A
        ≤ 1 * ((n + 1 : ℕ) : ℝ) ^ A := mul_le_mul_of_nonneg_right h1 hpos.le
      _ = ((n + 1 : ℕ) : ℝ) ^ A := one_mul _
      _ ≤ C_final := hpow.trans hleC
  · push Not at hsmall
    have hn1 : N₁ ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hsmall
    have hn2 : N₂ ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hsmall
    let l := n / 16 ^ m
    let H := l / 32
    let G := 4 * n + 1
    let q := D * 3 ^ k
    obtain ⟨hH_lt_n_raw, hk_le_H_raw, htrit_band_raw⟩ := hband n hn1
    obtain ⟨hHn_raw, href_D_raw⟩ := hmodD n hn2
    have hH_lt_n : H < n := hH_lt_n_raw
    have hk_le_H : k ≤ H := hk_le_H_raw
    have hHn : H ≤ n := hHn_raw
    have htrit_band : ∀ r ∈ Finset.Ico (n - H) (n + k),
        tritTV G n D r ≤ C_band / ((n + 1 : ℕ) : ℝ) ^ (A + 1) := htrit_band_raw
    have href_D :
        ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n - H)),
            |capHist G n D (n - H) s d z - capHistNoD G n (n - H) s z / (D : ℝ)| ≤
          C_D / ((n + 1 : ℕ) : ℝ) ^ A := href_D_raw
    have hsub_le : n - H ≤ n + k := Nat.le_add_right_of_le (Nat.sub_le n H)
    have hsub_eq : (n + k) - (n - H) = H + k := by omega
    have : NeZero (3 ^ (n + k)) := ⟨by positivity⟩
    have : NeZero (3 ^ (n - H)) := ⟨by positivity⟩
    have hA :
        ∑ s ∈ Finset.Icc n (4 * n),
          (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
        ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
          |capHist G n D (n + k) s d z -
            capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| :=
      transferOp_avg_le_l1 hDodd hD3 hn f hf0 hf1
    have hB :
        ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
            |capHist G n D (n + k) s d z -
              capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| ≤
          2 * ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
            |capHist G n D (n + k) s d z -
              capHistNoD G n (n - H) s (zmodThreeProjLe hsub_le z) /
                ((D * 3 ^ (H + k) : ℕ) : ℝ)| :=
      projection_triangle_bound (G := G) (n := n) (D := D) (k := k) (H := H) hHn
    have hC :
        ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
            |capHist G n D (n + k) s d z -
              capHistNoD G n (n - H) s (zmodThreeProjLe hsub_le z) /
                ((D * 3 ^ (H + k) : ℕ) : ℝ)| ≤
        (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
            |capHist G n D (n + k) s d z -
              capHist G n D (n - H) s d (zmodThreeProjLe hsub_le z) /
                (3 : ℝ) ^ ((n + k) - (n - H))|) +
        (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ (n - H)),
            |capHist G n D (n - H) s d z₀ - capHistNoD G n (n - H) s z₀ / (D : ℝ)|) := by
      have htri :
          ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
              |capHist G n D (n + k) s d z -
                capHistNoD G n (n - H) s (zmodThreeProjLe hsub_le z) /
                  ((D * 3 ^ (H + k) : ℕ) : ℝ)| ≤
          (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
              |capHist G n D (n + k) s d z -
                capHist G n D (n - H) s d (zmodThreeProjLe hsub_le z) /
                  (3 : ℝ) ^ ((n + k) - (n - H))|) +
          (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
              |capHist G n D (n - H) s d (zmodThreeProjLe hsub_le z) /
                  (3 : ℝ) ^ ((n + k) - (n - H)) -
                capHistNoD G n (n - H) s (zmodThreeProjLe hsub_le z) /
                  ((D * 3 ^ (H + k) : ℕ) : ℝ)|) := by
        simp_rw [← Finset.sum_add_distrib]
        apply Finset.sum_le_sum; intro s _
        apply Finset.sum_le_sum; intro d _
        apply Finset.sum_le_sum; intro z _
        exact abs_sub_le _ _ _
      have hfib :
          ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
              |capHist G n D (n - H) s d (zmodThreeProjLe hsub_le z) /
                  (3 : ℝ) ^ ((n + k) - (n - H)) -
                capHistNoD G n (n - H) s (zmodThreeProjLe hsub_le z) /
                  ((D * 3 ^ (H + k) : ℕ) : ℝ)| =
          ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ (n - H)),
              |capHist G n D (n - H) s d z₀ - capHistNoD G n (n - H) s z₀ / (D : ℝ)| := by
        apply Finset.sum_congr rfl; intro s _
        apply Finset.sum_congr rfl; intro d _
        rw [← Finset.sum_fiberwise_of_maps_to (g := zmodThreeProjLe hsub_le)
          (fun _ _ => Finset.mem_univ _)]
        apply Finset.sum_congr rfl; intro z₀ _
        have hconst :
            ∑ z ∈ Finset.univ.filter (fun z => zmodThreeProjLe hsub_le z = z₀),
              |capHist G n D (n - H) s d (zmodThreeProjLe hsub_le z) /
                  (3 : ℝ) ^ ((n + k) - (n - H)) -
                capHistNoD G n (n - H) s (zmodThreeProjLe hsub_le z) /
                  ((D * 3 ^ (H + k) : ℕ) : ℝ)| =
            ∑ _z ∈ Finset.univ.filter (fun z => zmodThreeProjLe hsub_le z = z₀),
              |capHist G n D (n - H) s d z₀ - capHistNoD G n (n - H) s z₀ / (D : ℝ)| /
                (3 : ℝ) ^ ((n + k) - (n - H)) := by
          apply Finset.sum_congr rfl; intro z hz
          have hzz : zmodThreeProjLe hsub_le z = z₀ := (Finset.mem_filter.mp hz).2
          rw [hzz]
          have h3pos : (0 : ℝ) < (3 : ℝ) ^ (H + k) := by positivity
          have hpowD : ((D * 3 ^ (H + k) : ℕ) : ℝ) = (D : ℝ) * (3 : ℝ) ^ (H + k) := by
            push_cast; rfl
          rw [hsub_eq, hpowD, ← div_div, ← sub_div, abs_div, abs_of_pos h3pos]
        rw [hconst, Finset.sum_const, card_fiber_zmodThreeProjLe hsub_le z₀, nsmul_eq_mul]
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ ((n + k) - (n - H)) := by positivity
        push_cast
        field_simp [h3pos.ne']
      linarith
    have hD_trit :
        ∑ r ∈ Finset.Ico (n - H) (n + k), tritTV G n D r ≤
          2 * C_band / ((n + 1 : ℕ) : ℝ) ^ A := by
      calc ∑ r ∈ Finset.Ico (n - H) (n + k), tritTV G n D r
          ≤ ∑ _r ∈ Finset.Ico (n - H) (n + k), (C_band / ((n + 1 : ℕ) : ℝ) ^ (A + 1)) :=
            Finset.sum_le_sum (fun r hr => htrit_band r hr)
        _ = ((Finset.Ico (n - H) (n + k)).card : ℝ) * (C_band / ((n + 1 : ℕ) : ℝ) ^ (A + 1)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (2 * ((n + 1 : ℕ) : ℝ)) * (C_band / ((n + 1 : ℕ) : ℝ) ^ (A + 1)) := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            rw [Nat.card_Ico]
            have hcard : n + k - (n - H) ≤ 2 * (n + 1) := by omega
            have hR : ((n + k - (n - H) : ℕ) : ℝ) ≤ ((2 * (n + 1) : ℕ) : ℝ) := by
              exact_mod_cast hcard
            push_cast at hR ⊢
            linarith
        _ = 2 * C_band / ((n + 1 : ℕ) : ℝ) ^ A := by
            have hn1pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
            rw [pow_succ]
            field_simp [hn1pos.ne']
    have htele := top_down_trit_telescope (G := G) (n := n) (D := D) hsub_le
    have hcomb :
        ∑ s ∈ Finset.Icc n (4 * n),
          (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
        C_big / ((n + 1 : ℕ) : ℝ) ^ A := by
      calc ∑ s ∈ Finset.Icc n (4 * n),
              (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ)
          ≤ ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
              |capHist G n D (n + k) s d z -
                capHistNoD G n n s (zmodThreeProjLe (Nat.le_add_right n k) z) / ((q : ℕ) : ℝ)| := hA
        _ ≤ 2 * ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
              |capHist G n D (n + k) s d z -
                capHistNoD G n (n - H) s (zmodThreeProjLe hsub_le z) /
                  ((D * 3 ^ (H + k) : ℕ) : ℝ)| := hB
        _ ≤ 2 * ((∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z : ZMod (3 ^ (n + k)),
              |capHist G n D (n + k) s d z -
                capHist G n D (n - H) s d (zmodThreeProjLe hsub_le z) /
                  (3 : ℝ) ^ ((n + k) - (n - H))|) +
            (∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ (n - H)),
              |capHist G n D (n - H) s d z₀ - capHistNoD G n (n - H) s z₀ / (D : ℝ)|)) :=
              mul_le_mul_of_nonneg_left hC (by norm_num)
        _ ≤ 2 * ((∑ r ∈ Finset.Ico (n - H) (n + k), tritTV G n D r) +
              C_D / ((n + 1 : ℕ) : ℝ) ^ A) :=
              mul_le_mul_of_nonneg_left (add_le_add htele href_D) (by norm_num)
        _ ≤ 2 * (2 * C_band / ((n + 1 : ℕ) : ℝ) ^ A + C_D / ((n + 1 : ℕ) : ℝ) ^ A) :=
              mul_le_mul_of_nonneg_left (add_le_add hD_trit le_rfl) (by norm_num)
        _ = C_big / ((n + 1 : ℕ) : ℝ) ^ A := by dsimp only [C_big]; ring
    have hbigC : C_big ≤ C_final := by
      dsimp only [C_final]; exact le_max_left _ _
    exact hcomb.trans (div_le_div_of_nonneg_right hbigC (by positivity))

/-- **Equation `(7)`**: The L1 odd-residue transfer decay theorem (Part II §1 of Hart's
elementary affine criterion). -/
theorem transfer_decay : TransferDecay := by
  intro q hq hqodd f hf0 hf1 A
  obtain ⟨D, k, hq_eq, hDodd, hD3⟩ := factor_odd_three_pow q (NeZero.ne q) hqodd
  subst hq_eq
  have : NeZero D := ⟨by
    intro h0
    have := NeZero.ne (D * 3 ^ k)
    rw [h0, zero_mul] at this
    exact this rfl⟩
  exact transfer_decay_factored D k hDodd hD3 f hf0 hf1 A

end CollatzConjecture.AffineCriterion
