import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.Division
import SelectedResults.Proofs.AffineRank.HartCriterion.SteerCore
import SelectedResults.Proofs.AffineRank.HartCriterion.SteerLoop

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionSteer`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

namespace SteerParams

variable {P Q : AffineForm} (sp : SteerParams P Q)

def A_blk : ℕ := 2 ^ sp.L₁ * (2 * 3 ^ sp.D.j)

def K_fac : ℕ := max (2 * sp.D.M) (2 * (4 * (2 ^ sp.D.l + 1) + 1))

def K_def : ℕ := max (2 ^ (sp.D.red.kP + sp.D.l)) (2 ^ (sp.D.red.kQ + sp.D.l))

def K_const : ℕ :=
  2 * sp.D.b₀.natAbs + 2 * sp.D.r₀.natAbs +
    2 * sp.D.M * (sp.D.q_div * sp.D.red.P₁.b.natAbs + 2) +
    P.b.natAbs + Q.b.natAbs + 10

def C_map_nat : ℕ := sp.A_blk * sp.K_fac * sp.K_def * sp.K_const

noncomputable def C_map : ℝ := (sp.C_map_nat : ℝ)

theorem A_blk_ge : 6 ≤ sp.A_blk := by
  unfold A_blk
  have h1 : 1 ≤ 2 ^ sp.L₁ := Nat.one_le_pow _ _ (by omega)
  have h2 : 3 ≤ 3 ^ sp.D.j := by
    calc 3 = 3 ^ 1 := by norm_num
      _ ≤ 3 ^ sp.D.j := Nat.pow_le_pow_right (by omega) sp.D.hj
  nlinarith

theorem C_map_ge_one : 1 ≤ sp.C_map := by
  unfold C_map C_map_nat
  have hA : 0 < sp.A_blk := by have := sp.A_blk_ge; omega
  have hF : 0 < sp.K_fac := lt_of_lt_of_le (by omega) (le_max_right _ _)
  have hD : 0 < sp.K_def := lt_of_lt_of_le (Nat.pow_pos (by omega)) (le_max_left _ _)
  have hC : 0 < sp.K_const := by unfold K_const; omega
  exact_mod_cast Nat.mul_pos (Nat.mul_pos (Nat.mul_pos hA hF) hD) hC

theorem T_step_bounds {z : ℤ} (hz : 1 ≤ z) :
    (z : ℝ) / 2 ≤ (T z : ℝ) ∧ (T z : ℝ) ≤ 2 * (z : ℝ) := by
  unfold T
  split_ifs with he
  · have h2 : 2 * (z / 2) = z := by omega
    have h2R : 2 * ((z / 2 : ℤ) : ℝ) = (z : ℝ) := by exact_mod_cast h2
    have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    constructor <;> linarith
  · have h2 : 2 * ((3 * z + 1) / 2) = 3 * z + 1 := by omega
    have h2R : 2 * (((3 * z + 1) / 2 : ℤ) : ℝ) = 3 * (z : ℝ) + 1 := by exact_mod_cast h2
    have hzR : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz
    constructor <;> linarith

theorem T_iter_bounds : ∀ (t : ℕ) {z : ℤ}, 1 ≤ z →
    (z : ℝ) / (2 : ℝ) ^ t ≤ (T^[t] z : ℝ) ∧ (T^[t] z : ℝ) ≤ (2 : ℝ) ^ t * (z : ℝ)
  | 0, z, _ => by simp
  | t + 1, z, hz => by
    rw [Function.iterate_succ_apply]
    have h1 := T_step_bounds hz
    have hTpos : 1 ≤ T z := by
      have := T_pos (by omega : 0 < z); omega
    have ih := T_iter_bounds t hTpos
    have h2pos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
    constructor
    · rw [pow_succ', ← div_div]
      exact (div_le_div_of_nonneg_right h1.1 h2pos.le).trans ih.1
    · rw [pow_succ, mul_assoc]
      exact ih.2.trans (mul_le_mul_of_nonneg_left h1.2 h2pos.le)

theorem T_iter_label_eq {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {t : ℕ} {z : ℤ} (hz : ((2 ^ t * D₀ : ℕ) : ℤ) ≤ z) :
    g (T^[t] z).toNat = g z.toNat := by
  have hz0 : 0 ≤ z := le_trans (Nat.cast_nonneg _) hz
  have hznat : 2 ^ t * D₀ ≤ z.toNat := by
    have := Int.toNat_of_nonneg hz0; omega
  have hiter := hdef.iter_eq hznat
  have heq : (shortcutStep^[t] z.toNat : ℤ) = T^[t] z := by
    rw [← T_iter_natCast, Int.toNat_of_nonneg hz0]
  have hto : (T^[t] z).toNat = shortcutStep^[t] z.toNat := by
    rw [← heq, Int.toNat_natCast]
  rw [hto, hiter]

theorem K_prod_ge_const :
    (sp.K_const : ℝ) ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
  have hKfac : (1 : ℝ) ≤ (sp.K_fac : ℝ) := by
    exact_mod_cast (le_trans (by omega : 1 ≤ 2 * (4 * (2 ^ sp.D.l + 1) + 1)) (le_max_right _ _))
  have hKdef : (1 : ℝ) ≤ (sp.K_def : ℝ) := by
    exact_mod_cast (le_trans (Nat.one_le_pow _ _ (by omega)) (le_max_left _ _))
  have hfd : (1 : ℝ) ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) := by nlinarith
  calc (sp.K_const : ℝ) = 1 * (sp.K_const : ℝ) := (one_mul _).symm
    _ ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) :=
        mul_le_mul_of_nonneg_right hfd (Nat.cast_nonneg _)

theorem scale_X_div_A {D₀ J X : ℕ} (hJ : 1 ≤ J)
    (hX : ((D₀ + 1 : ℕ) : ℝ) * sp.C_map ^ (2 * J) ≤ (X : ℝ)) :
    ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) ≤
      (X : ℝ) / (sp.A_blk : ℝ) ^ J := by
  have hApos : (0 : ℝ) < (sp.A_blk : ℝ) := by
    exact_mod_cast (show 0 < sp.A_blk by have := sp.A_blk_ge; omega)
  have hKcon_ge : (10 : ℝ) ≤ (sp.K_const : ℝ) := by
    exact_mod_cast (show 10 ≤ sp.K_const by unfold K_const; omega)
  have hKprod_ge1 : (1 : ℝ) ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
    linarith [sp.K_prod_ge_const]
  rw [le_div_iff₀ (pow_pos hApos J)]
  have h1 : (sp.A_blk : ℝ) * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) = sp.C_map := by
    unfold C_map C_map_nat; push_cast; ring
  have h2 : (sp.A_blk : ℝ) ^ J * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) ^ J =
      sp.C_map ^ J := by rw [← mul_pow, h1]
  have h3 : (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) ≤
      ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) ^ J := by
    calc (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)
        = ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) ^ 1 := (pow_one _).symm
      _ ≤ ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) ^ J :=
          pow_le_pow_right₀ hKprod_ge1 hJ
  have h4 : sp.C_map ^ J ≤ sp.C_map ^ (2 * J) :=
    pow_le_pow_right₀ sp.C_map_ge_one (by omega)
  have hpow_le : ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) * (sp.A_blk : ℝ) ^ J ≤
      sp.C_map ^ (2 * J) := by
    have hmul := mul_le_mul_of_nonneg_left h3 (pow_nonneg hApos.le J)
    linarith
  calc ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) * (sp.A_blk : ℝ) ^ J
      = ((D₀ + 1 : ℕ) : ℝ) * (((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) * (sp.A_blk : ℝ) ^ J) := by
          ring
    _ ≤ ((D₀ + 1 : ℕ) : ℝ) * sp.C_map ^ (2 * J) :=
        mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg _)
    _ ≤ (X : ℝ) := hX

theorem eval_div_exact {J e : ℕ} {c y : ℤ}
    (hJ : 1 ≤ J) (hdj : sp.D.j ≤ e) (hc : (sp.D.M : ℤ) ∣ c - sp.D.r₀) :
    (sp.D.M : ℤ) ∣ (((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) * y + c) - sp.D.r₀ ∧
    (3 : ℤ) ^ sp.D.j ∣ (((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) * y + c) - sp.D.b₀ ∧
    ((sp.D.red.Q₁.a ^ J * 3 ^ (e - sp.D.j) : ℕ) : ℤ) * y + (c - sp.D.b₀) / (3 : ℤ) ^ sp.D.j =
      ((((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) * y + c) - sp.D.b₀) / (3 : ℤ) ^ sp.D.j := by
  have hM_dvd_slope : sp.D.M ∣ sp.D.red.Q₁.a ^ J * 3 ^ e := by
    rw [sp.D.hM_def, mul_comm]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (pow_dvd_pow 3 hdj)
  have hM_dvd_Z : (sp.D.M : ℤ) ∣ (((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) * y + c) - sp.D.r₀ := by
    rw [show (((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) * y + c) - sp.D.r₀ =
        ((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) * y + (c - sp.D.r₀) by ring]
    exact dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hM_dvd_slope) _) hc
  have hdvd3_Z : (3 : ℤ) ^ sp.D.j ∣ (((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) * y + c) - sp.D.b₀ :=
    (sp.D.div_step_identities hM_dvd_Z).1
  have hdvd3_c : (3 : ℤ) ^ sp.D.j ∣ c - sp.D.b₀ := (sp.D.div_step_identities hc).1
  have h3ne : (3 : ℤ) ^ sp.D.j ≠ 0 := pow_ne_zero sp.D.j (by norm_num)
  have hpow : ((sp.D.red.Q₁.a ^ J * 3 ^ e : ℕ) : ℤ) =
      (3 : ℤ) ^ sp.D.j * ((sp.D.red.Q₁.a ^ J * 3 ^ (e - sp.D.j) : ℕ) : ℤ) := by
    have : sp.D.red.Q₁.a ^ J * 3 ^ e =
        3 ^ sp.D.j * (sp.D.red.Q₁.a ^ J * 3 ^ (e - sp.D.j)) := by
      rw [mul_left_comm, ← pow_add, Nat.add_sub_of_le hdj]
    exact_mod_cast this
  refine ⟨hM_dvd_Z, hdvd3_Z, ?_⟩
  apply mul_left_cancel₀ h3ne
  rw [Int.mul_ediv_cancel' hdvd3_Z, mul_add, ← mul_assoc, ← hpow, Int.mul_ediv_cancel' hdvd3_c]
  ring

theorem div_step_size_bounds {D₀ J X m L : ℕ} (hm_le : m + 1 ≤ J) (hL_le : L ≤ sp.L₁)
    (hX_div_A : ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) ≤
      (X : ℝ) / (sp.A_blk : ℝ) ^ J)
    {Z : ℤ}
    (hZlo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤ (Z : ℝ))
    (hZhi : (Z : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L)
    (hdvd3 : (3 : ℤ) ^ sp.D.j ∣ Z - sp.D.b₀) :
    (X : ℝ) / (sp.A_blk : ℝ) ^ (m + 1) ≤ (((Z - sp.D.b₀) / (3 : ℤ) ^ sp.D.j : ℤ) : ℝ) ∧
    (((Z - sp.D.b₀) / (3 : ℤ) ^ sp.D.j : ℤ) : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ (m + 1) := by
  have hApos : (0 : ℝ) < (sp.A_blk : ℝ) := by
    exact_mod_cast (show 0 < sp.A_blk by have := sp.A_blk_ge; omega)
  have hAge1 : (1 : ℝ) ≤ (sp.A_blk : ℝ) := by
    exact_mod_cast (show 1 ≤ sp.A_blk by have := sp.A_blk_ge; omega)
  have h2L_le_A : (2 : ℝ) ^ L ≤ (sp.A_blk : ℝ) := by
    have h1 : 2 ^ L ≤ 2 ^ sp.L₁ := Nat.pow_le_pow_right (by omega) hL_le
    have h2 : 2 ^ sp.L₁ ≤ sp.A_blk := by unfold A_blk; exact Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast (h1.trans h2)
  have h3j_pos : (0 : ℝ) < (3 : ℝ) ^ sp.D.j := by positivity
  have hexact : (((Z - sp.D.b₀) / (3 : ℤ) ^ sp.D.j : ℤ) : ℝ) =
      ((Z : ℝ) - (sp.D.b₀ : ℝ)) / (3 : ℝ) ^ sp.D.j := by
    have h1 := Int.mul_ediv_cancel' hdvd3
    have h1R : (3 : ℝ) ^ sp.D.j * (((Z - sp.D.b₀) / (3 : ℤ) ^ sp.D.j : ℤ) : ℝ) =
        (Z : ℝ) - (sp.D.b₀ : ℝ) := by exact_mod_cast h1
    rw [eq_div_iff h3j_pos.ne', mul_comm]; exact h1R
  have hZ_ge_b0 : 2 * (sp.D.b₀.natAbs : ℝ) ≤ (Z : ℝ) := by
    have h1 : (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L ≤ (sp.A_blk : ℝ) ^ J := by
      calc (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L
          ≤ (sp.A_blk : ℝ) ^ m * (sp.A_blk : ℝ) :=
            mul_le_mul_of_nonneg_left h2L_le_A (pow_nonneg hApos.le m)
        _ = (sp.A_blk : ℝ) ^ (m + 1) := (pow_succ _ m).symm
        _ ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 hm_le
    have hb_le : 2 * (sp.D.b₀.natAbs : ℝ) ≤ (sp.K_const : ℝ) := by
      exact_mod_cast (show 2 * sp.D.b₀.natAbs ≤ sp.K_const by unfold K_const; omega)
    have hD1 : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₀ + 1)
    have h2 : 2 * (sp.D.b₀.natAbs : ℝ) ≤
        ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
      calc 2 * (sp.D.b₀.natAbs : ℝ)
          ≤ (sp.K_const : ℝ) := hb_le
        _ ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := sp.K_prod_ge_const
        _ = 1 * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) := (one_mul _).symm
        _ ≤ ((D₀ + 1 : ℕ) : ℝ) * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) :=
            mul_le_mul_of_nonneg_right hD1 (by positivity)
        _ = ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by ring
    exact h2.trans (hX_div_A.trans ((div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (by positivity) h1).trans hZlo))
  have hb0_bounds : -(sp.D.b₀.natAbs : ℝ) ≤ (sp.D.b₀ : ℝ) ∧
      (sp.D.b₀ : ℝ) ≤ (sp.D.b₀.natAbs : ℝ) := by
    rw [natAbs_cast_real]; exact ⟨neg_abs_le _, le_abs_self _⟩
  have h2L3j : (2 : ℝ) ^ L * (2 * (3 : ℝ) ^ sp.D.j) ≤ (sp.A_blk : ℝ) := by
    have h1 : 2 ^ L * (2 * 3 ^ sp.D.j) ≤ 2 ^ sp.L₁ * (2 * 3 ^ sp.D.j) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hL_le)
    exact_mod_cast h1
  rw [hexact]
  constructor
  · have hhalf : (Z : ℝ) / (2 * (3 : ℝ) ^ sp.D.j) ≤ ((Z : ℝ) - (sp.D.b₀ : ℝ)) / (3 : ℝ) ^ sp.D.j := by
      rw [div_le_div_iff₀ (by positivity) h3j_pos]; nlinarith
    have hden : (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L * (2 * (3 : ℝ) ^ sp.D.j) ≤
        (sp.A_blk : ℝ) ^ (m + 1) := by
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left h2L3j (pow_nonneg hApos.le m)
    calc (X : ℝ) / (sp.A_blk : ℝ) ^ (m + 1)
        ≤ (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L * (2 * (3 : ℝ) ^ sp.D.j)) :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hden
      _ = ((X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L)) / (2 * (3 : ℝ) ^ sp.D.j) := by
          rw [div_div]
      _ ≤ (Z : ℝ) / (2 * (3 : ℝ) ^ sp.D.j) :=
          div_le_div_of_nonneg_right hZlo (by positivity)
      _ ≤ ((Z : ℝ) - (sp.D.b₀ : ℝ)) / (3 : ℝ) ^ sp.D.j := hhalf
  · have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ sp.D.j := one_le_pow₀ (by norm_num)
    have hZnn : (0 : ℝ) ≤ (Z : ℝ) := by
      have hb0nn : (0 : ℝ) ≤ (sp.D.b₀.natAbs : ℝ) := Nat.cast_nonneg _
      linarith
    have h2Z : ((Z : ℝ) - (sp.D.b₀ : ℝ)) / (3 : ℝ) ^ sp.D.j ≤ 2 * (Z : ℝ) := by
      rw [div_le_iff₀ h3j_pos]; nlinarith
    have h2_2L : 2 * (2 : ℝ) ^ L ≤ (sp.A_blk : ℝ) := by
      have h2nn : (0 : ℝ) ≤ (2 : ℝ) ^ L := by positivity
      nlinarith
    rw [pow_succ]
    calc ((Z : ℝ) - (sp.D.b₀ : ℝ)) / (3 : ℝ) ^ sp.D.j
        ≤ 2 * (Z : ℝ) := h2Z
      _ ≤ 2 * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) := by linarith
      _ = 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 * (2 : ℝ) ^ L) := by ring
      _ ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (sp.A_blk : ℝ) :=
          mul_le_mul_of_nonneg_left h2_2L (by positivity)
      _ = 2 * (X : ℝ) * ((sp.A_blk : ℝ) ^ m * (sp.A_blk : ℝ)) := by ring

theorem nodiv_step_size_bounds {X m L : ℕ} (hL_le : L ≤ sp.L₁) {Z : ℤ}
    (hZlo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤ (Z : ℝ))
    (hZhi : (Z : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) :
    (X : ℝ) / (sp.A_blk : ℝ) ^ (m + 1) ≤ (Z : ℝ) ∧
    (Z : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ (m + 1) := by
  have hApos : (0 : ℝ) < (sp.A_blk : ℝ) := by
    exact_mod_cast (show 0 < sp.A_blk by have := sp.A_blk_ge; omega)
  have h2L_le_A : (2 : ℝ) ^ L ≤ (sp.A_blk : ℝ) := by
    have h1 : 2 ^ L ≤ 2 ^ sp.L₁ := Nat.pow_le_pow_right (by omega) hL_le
    have h2 : 2 ^ sp.L₁ ≤ sp.A_blk := by unfold A_blk; exact Nat.le_mul_of_pos_right _ (by positivity)
    exact_mod_cast (h1.trans h2)
  rw [pow_succ]
  constructor
  · exact (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left h2L_le_A (pow_nonneg hApos.le m))).trans hZlo
  · rw [← mul_assoc]
    exact hZhi.trans (mul_le_mul_of_nonneg_left h2L_le_A (by positivity))

theorem charged_params_discrep {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {J X : ℕ} (hJ : 1 ≤ J)
    (hX_div_A : ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) ≤
      (X : ℝ) / (sp.A_blk : ℝ) ^ J)
    {Z : ℤ}
    (hZ_lo : (X : ℝ) / (sp.A_blk : ℝ) ^ J ≤ (Z : ℝ))
    (hZ_hi : (Z : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J)
    (hM_dvd_Z : (sp.D.M : ℤ) ∣ Z - sp.D.r₀)
    (hdiv_chg : g Z.toNat ≠ g (((Z - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat)) :
    let lo := Nat.floor ((X : ℝ) / sp.C_map ^ J)
    let hi := Nat.ceil ((X : ℝ) * sp.C_map ^ J)
    (0 ≤ sp.D.origParam (sp.D.nParam Z) ∧
      (sp.D.origParam (sp.D.nParam Z)).toNat ∈
        (Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))) ∨
    (0 ≤ sp.D.origParam (sp.D.nPrime Z) ∧
      (sp.D.origParam (sp.D.nPrime Z)).toNat ∈
        (Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))) := by
  dsimp only
  set n1 : ℤ := sp.D.origParam (sp.D.nParam Z)
  set n2 : ℤ := sp.D.origParam (sp.D.nPrime Z)
  have hApos : (0 : ℝ) < (sp.A_blk : ℝ) := by
    exact_mod_cast (show 0 < sp.A_blk by have := sp.A_blk_ge; omega)
  have hKfac_ge : (1 : ℝ) ≤ (sp.K_fac : ℝ) := by
    exact_mod_cast (le_trans (by omega : 1 ≤ 2 * (4 * (2 ^ sp.D.l + 1) + 1)) (le_max_right _ _))
  have hKdef_ge : (1 : ℝ) ≤ (sp.K_def : ℝ) := by
    exact_mod_cast (le_trans (Nat.one_le_pow _ _ (by omega)) (le_max_left _ _))
  have hKcon_ge : (10 : ℝ) ≤ (sp.K_const : ℝ) := by
    exact_mod_cast (show 10 ≤ sp.K_const by unfold K_const; omega)
  have hMposR : (0 : ℝ) < (sp.D.M : ℝ) := by exact_mod_cast sp.D.hM_pos
  have hMge1R : (1 : ℝ) ≤ (sp.D.M : ℝ) := by exact_mod_cast sp.D.hM_pos
  have hZ_large : ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) ≤ (Z : ℝ) :=
    hX_div_A.trans hZ_lo
  have hD1R : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₀ + 1)
  have hZ_ge_Kconst : (sp.K_const : ℝ) ≤ (Z : ℝ) := by
    have h1 : (sp.K_const : ℝ) ≤
        ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
      calc (sp.K_const : ℝ)
          ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := sp.K_prod_ge_const
        _ = 1 * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) := (one_mul _).symm
        _ ≤ ((D₀ + 1 : ℕ) : ℝ) * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) :=
            mul_le_mul_of_nonneg_right hD1R (by positivity)
        _ = ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by ring
    exact h1.trans hZ_large
  have hZ1 : (1 : ℝ) ≤ (Z : ℝ) := by linarith
  have hr0_abs : |(sp.D.r₀ : ℝ)| = (sp.D.r₀.natAbs : ℝ) := (natAbs_cast_real sp.D.r₀).symm
  have hr0_le : 2 * (sp.D.r₀.natAbs : ℝ) ≤ (Z : ℝ) := by
    have h1 : 2 * (sp.D.r₀.natAbs : ℝ) ≤ (sp.K_const : ℝ) := by
      exact_mod_cast (show 2 * sp.D.r₀.natAbs ≤ sp.K_const by unfold K_const; omega)
    exact h1.trans hZ_ge_Kconst
  have hn_exact : (sp.D.nParam Z : ℝ) = ((Z : ℝ) - (sp.D.r₀ : ℝ)) / (sp.D.M : ℝ) := by
    unfold DivisionData.nParam
    have h1 := Int.mul_ediv_cancel' hM_dvd_Z
    have h1R : (sp.D.M : ℝ) * (((Z - sp.D.r₀) / (sp.D.M : ℤ) : ℤ) : ℝ) = (Z : ℝ) - (sp.D.r₀ : ℝ) := by
      exact_mod_cast h1
    rw [eq_div_iff hMposR.ne', mul_comm]; exact h1R
  have hn_lo : (Z : ℝ) / (2 * (sp.D.M : ℝ)) ≤ (sp.D.nParam Z : ℝ) := by
    rw [hn_exact, div_le_div_iff₀ (by positivity) hMposR]
    have hrb : (sp.D.r₀ : ℝ) ≤ (sp.D.r₀.natAbs : ℝ) := by rw [← hr0_abs]; exact le_abs_self _
    nlinarith
  have hn_hi : (sp.D.nParam Z : ℝ) ≤ 2 * (Z : ℝ) := by
    rw [hn_exact, div_le_iff₀ hMposR]
    have hrb : -(sp.D.r₀.natAbs : ℝ) ≤ (sp.D.r₀ : ℝ) := by rw [← hr0_abs]; exact neg_abs_le _
    nlinarith
  have hqv_le : ((sp.D.q_div * sp.D.red.P₁.b.natAbs : ℕ) : ℝ) ≤ (sp.D.nParam Z : ℝ) := by
    have h1 : 2 * (sp.D.M : ℝ) * ((sp.D.q_div * sp.D.red.P₁.b.natAbs : ℕ) : ℝ) ≤ (sp.K_const : ℝ) := by
      have hnat : 2 * sp.D.M * (sp.D.q_div * sp.D.red.P₁.b.natAbs) ≤ sp.K_const := by
        have hmul : 2 * sp.D.M * (sp.D.q_div * sp.D.red.P₁.b.natAbs) ≤
            2 * sp.D.M * (sp.D.q_div * sp.D.red.P₁.b.natAbs + 2) :=
          Nat.mul_le_mul_left _ (by omega)
        unfold K_const; omega
      exact_mod_cast hnat
    have h2 : 2 * (sp.D.M : ℝ) * ((sp.D.q_div * sp.D.red.P₁.b.natAbs : ℕ) : ℝ) ≤ (Z : ℝ) :=
      h1.trans hZ_ge_Kconst
    have h3 : ((sp.D.q_div * sp.D.red.P₁.b.natAbs : ℕ) : ℝ) ≤ (Z : ℝ) / (2 * (sp.D.M : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    exact h3.trans hn_lo
  have hqv_abs : |((sp.D.q_div : ℤ) * sp.D.red.P₁.b : ℝ)| = ((sp.D.q_div * sp.D.red.P₁.b.natAbs : ℕ) : ℝ) := by
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), ← natAbs_cast_real]
    push_cast; rfl
  have hn'_lo : (Z : ℝ) / (2 * (sp.D.M : ℝ)) ≤ (sp.D.nPrime Z : ℝ) := by
    unfold DivisionData.nPrime
    push_cast
    have h2l : (2 : ℝ) ≤ (2 : ℝ) ^ sp.D.l := by
      calc (2 : ℝ) = (2 : ℝ) ^ 1 := by norm_num
        _ ≤ (2 : ℝ) ^ sp.D.l := pow_le_pow_right₀ (by norm_num) sp.D.hl
    have hqb : -((sp.D.q_div * sp.D.red.P₁.b.natAbs : ℕ) : ℝ) ≤
        (sp.D.q_div : ℝ) * (sp.D.red.P₁.b : ℝ) := by
      have := neg_abs_le ((sp.D.q_div : ℝ) * (sp.D.red.P₁.b : ℝ))
      simpa [hqv_abs] using this
    have hnn_n : (0 : ℝ) ≤ (sp.D.nParam Z : ℝ) :=
      (div_nonneg (by linarith) (by positivity)).trans hn_lo
    nlinarith only [h2l, hqb, hqv_le, hn_lo, hnn_n]
  have hn'_hi : (sp.D.nPrime Z : ℝ) ≤ (2 * ((2 : ℝ) ^ sp.D.l + 1)) * (Z : ℝ) := by
    unfold DivisionData.nPrime
    push_cast
    have hqb : (sp.D.q_div : ℝ) * (sp.D.red.P₁.b : ℝ) ≤
        ((sp.D.q_div * sp.D.red.P₁.b.natAbs : ℕ) : ℝ) := by
      have := le_abs_self ((sp.D.q_div : ℝ) * (sp.D.red.P₁.b : ℝ))
      simpa [hqv_abs] using this
    have h2l_nn : (0 : ℝ) ≤ (2 : ℝ) ^ sp.D.l := by positivity
    nlinarith only [hqb, hqv_le, hn_hi, h2l_nn]
  have hboth_lo : ∀ m_int ∈ ({n1, n2} : Set ℤ),
      (Z : ℝ) / (2 * (sp.D.M : ℝ)) ≤ (m_int : ℝ) := by
    intro m_int hm_int
    have hs1 : (1 : ℝ) ≤ (sp.D.red.s_mul : ℝ) := by exact_mod_cast sp.D.red.hs_mul_pos
    have ha0 : (0 : ℝ) ≤ (sp.D.red.s_add : ℝ) := Nat.cast_nonneg _
    have hZnn : (0 : ℝ) ≤ (Z : ℝ) / (2 * (sp.D.M : ℝ)) := by positivity
    rcases hm_int with rfl | rfl
    · dsimp only [n1, DivisionData.origParam]; push_cast
      nlinarith only [hs1, ha0, hZnn, hn_lo]
    · dsimp only [n2, DivisionData.origParam]; push_cast
      nlinarith only [hs1, ha0, hZnn, hn'_lo]
  have hboth_hi : ∀ m_int ∈ ({n1, n2} : Set ℤ),
      (m_int : ℝ) ≤ (4 * ((2 : ℝ) ^ sp.D.l + 1) + 1) * (Z : ℝ) := by
    intro m_int hm_int
    have hs2 : (sp.D.red.s_mul : ℝ) ≤ 2 := by exact_mod_cast sp.D.red.hs_mul_le
    have ha1 : (sp.D.red.s_add : ℝ) ≤ 1 := by exact_mod_cast sp.D.red.hs_add_le
    have h2l_nn : (0 : ℝ) ≤ (2 : ℝ) ^ sp.D.l := by positivity
    have hZdiv_nn : (0 : ℝ) ≤ (Z : ℝ) / (2 * (sp.D.M : ℝ)) := by positivity
    rcases hm_int with rfl | rfl
    · have hnn1 : (0 : ℝ) ≤ (sp.D.nParam Z : ℝ) := hZdiv_nn.trans hn_lo
      have hm1 : (sp.D.red.s_mul : ℝ) * (sp.D.nParam Z : ℝ) ≤ 2 * (2 * (Z : ℝ)) :=
        mul_le_mul hs2 hn_hi hnn1 (by norm_num)
      dsimp only [n1, DivisionData.origParam]; push_cast
      nlinarith only [hm1, ha1, hZ1, h2l_nn]
    · have hnn2 : (0 : ℝ) ≤ (sp.D.nPrime Z : ℝ) := hZdiv_nn.trans hn'_lo
      have hm2 : (sp.D.red.s_mul : ℝ) * (sp.D.nPrime Z : ℝ) ≤
          2 * ((2 * ((2 : ℝ) ^ sp.D.l + 1)) * (Z : ℝ)) :=
        mul_le_mul hs2 hn'_hi hnn2 (by norm_num)
      dsimp only [n2, DivisionData.origParam]; push_cast
      nlinarith only [hm2, ha1, hZ1, h2l_nn]
  have hAK_le_C : (sp.A_blk : ℝ) ^ J * (sp.K_fac : ℝ) ≤ sp.C_map ^ J := by
    have h1 : (sp.A_blk : ℝ) * (sp.K_fac : ℝ) ≤ sp.C_map := by
      have hdc : (1 : ℝ) ≤ (sp.K_def : ℝ) * (sp.K_const : ℝ) := by nlinarith
      have hCeq : sp.C_map = ((sp.A_blk : ℝ) * (sp.K_fac : ℝ)) * ((sp.K_def : ℝ) * (sp.K_const : ℝ)) := by
        unfold C_map C_map_nat; push_cast; ring
      rw [hCeq]
      exact le_mul_of_one_le_right (by positivity) hdc
    calc (sp.A_blk : ℝ) ^ J * (sp.K_fac : ℝ)
        ≤ (sp.A_blk : ℝ) ^ J * (sp.K_fac : ℝ) ^ J := by
          apply mul_le_mul_of_nonneg_left _ (pow_nonneg hApos.le J)
          calc (sp.K_fac : ℝ) = (sp.K_fac : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (sp.K_fac : ℝ) ^ J := pow_le_pow_right₀ hKfac_ge hJ
      _ = ((sp.A_blk : ℝ) * (sp.K_fac : ℝ)) ^ J := (mul_pow _ _ _).symm
      _ ≤ sp.C_map ^ J := pow_le_pow_left₀ (by positivity) h1 J
  have h2M_le_Kfac : 2 * (sp.D.M : ℝ) ≤ (sp.K_fac : ℝ) := by
    exact_mod_cast (le_max_left (2 * sp.D.M) _)
  have h4_le_Kfac : 2 * (4 * ((2 : ℝ) ^ sp.D.l + 1) + 1) ≤ (sp.K_fac : ℝ) := by
    have : 2 * (4 * (2 ^ sp.D.l + 1) + 1) ≤ sp.K_fac := le_max_right _ _
    exact_mod_cast this
  have hZ2M_def : ((D₀ + 1 : ℕ) : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) ≤
      (Z : ℝ) / (2 * (sp.D.M : ℝ)) := by
    rw [le_div_iff₀ (by positivity)]
    calc ((D₀ + 1 : ℕ) : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) * (2 * (sp.D.M : ℝ))
        = (2 * (sp.D.M : ℝ)) * (((D₀ + 1 : ℕ) : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) := by ring
      _ ≤ (sp.K_fac : ℝ) * (((D₀ + 1 : ℕ) : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) :=
          mul_le_mul_of_nonneg_right h2M_le_Kfac (by positivity)
      _ = ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by ring
      _ ≤ (Z : ℝ) := hZ_large
  have hmem_Icc_and_def : ∀ m_int ∈ ({n1, n2} : Set ℤ),
      0 ≤ m_int ∧
      Nat.floor ((X : ℝ) / sp.C_map ^ J) ≤ m_int.toNat ∧
      m_int.toNat ≤ Nat.ceil ((X : ℝ) * sp.C_map ^ J) ∧
      ((2 ^ (sp.D.red.kP + sp.D.l) * D₀ : ℕ) : ℤ) ≤ P.eval m_int ∧
      ((2 ^ (sp.D.red.kQ + sp.D.l) * D₀ : ℕ) : ℤ) ≤ Q.eval m_int := by
    intro m_int hm_int
    have hmlo := hboth_lo m_int hm_int
    have hmhi := hboth_hi m_int hm_int
    have hm_nn_R : (0 : ℝ) ≤ (m_int : ℝ) := by
      have : (0 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by positivity
      linarith [hZ2M_def, hmlo]
    have hm_nn : 0 ≤ m_int := by exact_mod_cast hm_nn_R
    have htoNat : (m_int.toNat : ℝ) = (m_int : ℝ) := by
      have : (m_int.toNat : ℤ) = m_int := Int.toNat_of_nonneg hm_nn
      exact_mod_cast this
    have hlo : Nat.floor ((X : ℝ) / sp.C_map ^ J) ≤ m_int.toNat := by
      have h1 : (Nat.floor ((X : ℝ) / sp.C_map ^ J) : ℝ) ≤ (X : ℝ) / sp.C_map ^ J :=
        Nat.floor_le (div_nonneg (Nat.cast_nonneg _) (pow_nonneg (by linarith [sp.C_map_ge_one]) J))
      have h2 : (X : ℝ) / sp.C_map ^ J ≤ (Z : ℝ) / (2 * (sp.D.M : ℝ)) := by
        calc (X : ℝ) / sp.C_map ^ J
            ≤ (X : ℝ) / ((sp.A_blk : ℝ) ^ J * (sp.K_fac : ℝ)) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hAK_le_C
          _ ≤ (X : ℝ) / ((sp.A_blk : ℝ) ^ J * (2 * (sp.D.M : ℝ))) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
                (mul_le_mul_of_nonneg_left h2M_le_Kfac (pow_nonneg hApos.le J))
          _ = ((X : ℝ) / (sp.A_blk : ℝ) ^ J) / (2 * (sp.D.M : ℝ)) := by rw [div_div]
          _ ≤ (Z : ℝ) / (2 * (sp.D.M : ℝ)) := div_le_div_of_nonneg_right hZ_lo (by positivity)
      have h3 : (Nat.floor ((X : ℝ) / sp.C_map ^ J) : ℝ) ≤ (m_int.toNat : ℝ) := by
        rw [htoNat]; linarith
      exact_mod_cast h3
    have hhi : m_int.toNat ≤ Nat.ceil ((X : ℝ) * sp.C_map ^ J) := by
      have h1 : (m_int : ℝ) ≤ (X : ℝ) * sp.C_map ^ J := by
        calc (m_int : ℝ)
            ≤ (4 * ((2 : ℝ) ^ sp.D.l + 1) + 1) * (Z : ℝ) := hmhi
          _ ≤ (4 * ((2 : ℝ) ^ sp.D.l + 1) + 1) * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J) :=
              mul_le_mul_of_nonneg_left hZ_hi (by positivity)
          _ = (2 * (4 * ((2 : ℝ) ^ sp.D.l + 1) + 1)) * ((X : ℝ) * (sp.A_blk : ℝ) ^ J) := by ring
          _ ≤ (sp.K_fac : ℝ) * ((X : ℝ) * (sp.A_blk : ℝ) ^ J) :=
              mul_le_mul_of_nonneg_right h4_le_Kfac (by positivity)
          _ = (X : ℝ) * ((sp.A_blk : ℝ) ^ J * (sp.K_fac : ℝ)) := by ring
          _ ≤ (X : ℝ) * sp.C_map ^ J := mul_le_mul_of_nonneg_left hAK_le_C (Nat.cast_nonneg _)
      have h2 : (m_int.toNat : ℝ) ≤ (Nat.ceil ((X : ℝ) * sp.C_map ^ J) : ℝ) := by
        rw [htoNat]; exact h1.trans (Nat.le_ceil _)
      exact_mod_cast h2
    have hdef_of_le : ∀ (F : AffineForm) (kF : ℕ),
        2 ^ (kF + sp.D.l) ≤ sp.K_def → F.b.natAbs ≤ sp.K_const →
        ((2 ^ (kF + sp.D.l) * D₀ : ℕ) : ℤ) ≤ F.eval m_int := by
      intro F kF hkF hFb_le
      have hFa : (1 : ℤ) ≤ (F.a : ℤ) := by exact_mod_cast F.ha
      have hFb : -|F.b| ≤ F.b := neg_abs_le F.b
      have h1 : (2 : ℝ) ^ (kF + sp.D.l) ≤ (sp.K_def : ℝ) := by exact_mod_cast hkF
      have h2 : (F.b.natAbs : ℝ) ≤ (sp.K_const : ℝ) := by exact_mod_cast hFb_le
      have hterm1 : (2 : ℝ) ^ (kF + sp.D.l) * (D₀ : ℝ) ≤
          (D₀ : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
        calc (2 : ℝ) ^ (kF + sp.D.l) * (D₀ : ℝ)
            ≤ (sp.K_def : ℝ) * (D₀ : ℝ) := mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          _ = ((D₀ : ℝ) * (sp.K_def : ℝ)) * 1 := by ring
          _ ≤ ((D₀ : ℝ) * (sp.K_def : ℝ)) * (sp.K_const : ℝ) :=
              mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have hterm2 : (F.b.natAbs : ℝ) ≤ (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
        calc (F.b.natAbs : ℝ) ≤ (sp.K_const : ℝ) := h2
          _ = 1 * (sp.K_const : ℝ) := (one_mul _).symm
          _ ≤ (sp.K_def : ℝ) * (sp.K_const : ℝ) := mul_le_mul_of_nonneg_right hKdef_ge (Nat.cast_nonneg _)
      have hexp : ((D₀ + 1 : ℕ) : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) =
          (D₀ : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) + (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
        push_cast; ring
      have hm_ge : ((2 ^ (kF + sp.D.l) * D₀ + F.b.natAbs : ℕ) : ℝ) ≤ (m_int : ℝ) := by
        push_cast; linarith
      have hm_ge_Z : ((2 ^ (kF + sp.D.l) * D₀ + F.b.natAbs : ℕ) : ℤ) ≤ m_int := by
        have h' : ((((2 ^ (kF + sp.D.l) * D₀ + F.b.natAbs : ℕ) : ℤ) : ℝ)) ≤ (m_int : ℝ) := by
          simpa using hm_ge
        exact_mod_cast h'
      unfold AffineForm.eval
      have : m_int ≤ (F.a : ℤ) * m_int := le_mul_of_one_le_left hm_nn hFa
      push_cast at hm_ge_Z ⊢
      linarith
    have hPdef := hdef_of_le P sp.D.red.kP (le_max_left _ _) (by unfold K_const; omega)
    have hQdef := hdef_of_le Q sp.D.red.kQ (le_max_right _ _) (by unfold K_const; omega)
    exact ⟨hm_nn, hlo, hhi, hPdef, hQdef⟩
  obtain ⟨hn1_nn, hn1_lo, hn1_hi, hn1_P, hn1_Q⟩ := hmem_Icc_and_def n1 (Set.mem_insert _ _)
  obtain ⟨hn2_nn, hn2_lo, hn2_hi, hn2_P, hn2_Q⟩ := hmem_Icc_and_def n2 (Set.mem_insert_of_mem _ rfl)
  have hP1_def : ((2 ^ sp.D.red.kP * D₀ : ℕ) : ℤ) ≤ P.eval n1 := by
    have : 2 ^ sp.D.red.kP * D₀ ≤ 2 ^ (sp.D.red.kP + sp.D.l) * D₀ :=
      Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans (by exact_mod_cast this) hn1_P
  have hQ1_def : ((2 ^ sp.D.red.kQ * D₀ : ℕ) : ℤ) ≤ Q.eval n1 := by
    have : 2 ^ sp.D.red.kQ * D₀ ≤ 2 ^ (sp.D.red.kQ + sp.D.l) * D₀ :=
      Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by omega) (by omega))
    exact le_trans (by exact_mod_cast this) hn1_Q
  have hcharged := sp.D.charging hdef hM_dvd_Z hn1_nn hn2_nn hP1_def hQ1_def hn2_P hn2_Q hdiv_chg
  rcases hcharged with hleft | hright
  · left
    exact ⟨hn1_nn, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn1_lo, hn1_hi⟩, hleft⟩⟩
  · right
    exact ⟨hn2_nn, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hn2_lo, hn2_hi⟩, hright⟩⟩

/-- For a merged leaf `x ∈ [X, 2X)` with `g x ≠ g (x + 1)` above the cutoff, some block `m < J`
performs a division whose charged parameter (`side ∈ Bool`) hits a `(P, Q)`-discrepancy in `[lo, hi]`. -/
theorem merged_change_implies_charged_discrep {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    {J : ℕ} (hJ : 1 ≤ J) {X : ℕ}
    (hX : ((D₀ + 1 : ℕ) : ℝ) * sp.C_map ^ (2 * J) ≤ (X : ℝ))
    {x : ℕ} (hx_lo : X ≤ x) (hx_hi : x < 2 * X) (hchg : g x ≠ g (x + 1))
    (hmerged : (sp.runBlocks J J (sp.initState J (x % sp.D.M ^ J))
        ((x / sp.D.M ^ J) % 2 ^ (sp.L₁ * J))).merged = true) :
    let H := sp.D.M ^ J * 2 ^ (sp.L₁ * J)
    let lo := Nat.floor ((X : ℝ) / sp.C_map ^ J)
    let hi := Nat.ceil ((X : ℝ) * sp.C_map ^ J)
    ∃ m ∈ Finset.range J, ∃ side : Bool,
      sp.divHappens J (x % H) m = true ∧
      0 ≤ sp.chargeInt J (x % H) m side (x / H) ∧
      sp.chargeArg J (x % H) m side (x / H) ∈
        (Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n)) := by
  dsimp only
  set MJ := sp.D.M ^ J
  set N := sp.L₁ * J
  set H := MJ * 2 ^ N
  set h_res := x % H
  set q := x / H
  set r := h_res % MJ
  set a := h_res / MJ
  have hr_eq : r = x % MJ := Nat.mod_mod_of_dvd x (dvd_mul_right MJ (2 ^ N))
  have ha_eq : a = (x / MJ) % 2 ^ N := by
    dsimp [a, h_res, H]
    exact Nat.mod_mul_right_div_self x MJ (2 ^ N)
  have hApos : (0 : ℝ) < (sp.A_blk : ℝ) := by
    exact_mod_cast (show 0 < sp.A_blk by have := sp.A_blk_ge; omega)
  have hAge1 : (1 : ℝ) ≤ (sp.A_blk : ℝ) := by
    exact_mod_cast (show 1 ≤ sp.A_blk by have := sp.A_blk_ge; omega)
  have hKcon_ge : (10 : ℝ) ≤ (sp.K_const : ℝ) := by
    exact_mod_cast (show 10 ≤ sp.K_const by unfold K_const; omega)
  have hKprod_ge1 : (1 : ℝ) ≤ (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
    linarith [sp.K_prod_ge_const]
  have hX_div_A := sp.scale_X_div_A hJ hX
  have hD1_prod_ge : ((D₀ + 1 : ℕ) : ℝ) ≤
      ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by
    calc ((D₀ + 1 : ℕ) : ℝ)
        = ((D₀ + 1 : ℕ) : ℝ) * 1 := (mul_one _).symm
      _ ≤ ((D₀ + 1 : ℕ) : ℝ) * ((sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ)) :=
          mul_le_mul_of_nonneg_left hKprod_ge1 (Nat.cast_nonneg _)
      _ = ((D₀ + 1 : ℕ) : ℝ) * (sp.K_fac : ℝ) * (sp.K_def : ℝ) * (sp.K_const : ℝ) := by ring
  let yAt (m : ℕ) : ℤ :=
    let res := sp.trackBlocks J m (sp.initState J r) a 0
    ((res.2.1 : ℕ) : ℤ) + ((2 ^ (N - res.2.2) : ℕ) : ℤ) * (q : ℤ)
  have hy0_eval : (sp.initState J r).eval₀ sp.D.red.Q₁.a J (yAt 0) = (x : ℤ) ∧
      (sp.initState J r).eval₁ sp.D.red.Q₁.a J (yAt 0) = (x + 1 : ℤ) := by
    have hMJ_eq : sp.D.red.Q₁.a ^ J * 3 ^ (sp.D.j * J) = MJ := by
      dsimp [MJ]; rw [sp.D.hM_def, mul_pow, pow_mul, mul_comm]
    have hy0_eq : yAt 0 = ((x / MJ : ℕ) : ℤ) := by
      change ((a : ℕ) : ℤ) + ((2 ^ (N - 0) : ℕ) : ℤ) * (q : ℤ) = ((x / MJ : ℕ) : ℤ)
      rw [Nat.sub_zero, ha_eq]
      have hdiv : x / MJ = (x / MJ) % 2 ^ N + 2 ^ N * q := by
        dsimp [q, H]
        rw [← Nat.div_div_eq_div_mul, add_comm]
        exact (Nat.div_add_mod (x / MJ) (2 ^ N)).symm
      exact_mod_cast hdiv.symm
    have hmod_add : (MJ : ℤ) * ((x / MJ : ℕ) : ℤ) + (r : ℤ) = (x : ℤ) := by
      rw [hr_eq]; exact_mod_cast Nat.div_add_mod x MJ
    unfold initState ArmState.eval₀ ArmState.eval₁
    dsimp only
    rw [hMJ_eq, hy0_eq]
    constructor <;> linarith
  have htrack_inv : ∀ m ≤ J,
      let st_m := (sp.trackBlocks J m (sp.initState J r) a 0).1
      ((X : ℝ) / (sp.A_blk : ℝ) ^ m ≤ (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) ∧
       (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) ∧
      ((X : ℝ) / (sp.A_blk : ℝ) ^ m ≤ (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) ∧
       (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) ∧
      ((∀ m' < m, sp.divHappens J h_res m' = true →
          g (sp.divInputZ J h_res m' q).toNat =
            g (((sp.divInputZ J h_res m' q - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat)) →
        g x = g (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)).toNat ∧
        g (x + 1) = g (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)).toNat) := by
    intro m
    induction m with
    | zero =>
      intro _
      dsimp only [trackBlocks]
      rw [hy0_eval.1, hy0_eval.2]
      have hxR_lo : (X : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_lo
      have hxR_hi : (x : ℝ) + 1 ≤ 2 * (X : ℝ) := by exact_mod_cast (show x + 1 ≤ 2 * X by omega)
      refine ⟨⟨by simpa using hxR_lo, by simpa using (by linarith : (x : ℝ) ≤ 2 * (X : ℝ))⟩,
        ⟨by simpa using (by linarith : (X : ℝ) ≤ (x : ℝ) + 1), by simpa using hxR_hi⟩,
        fun _ => by simp⟩
    | succ m ih =>
      intro hm_le
      dsimp only
      obtain ⟨hz0_b, hz1_b, hlab_m⟩ := ih (by omega)
      set res := sp.trackBlocks J m (sp.initState J r) a 0
      set st_m := res.1
      set a_m := res.2.1
      set t_m := res.2.2
      set L := sp.oneBlockLen st_m
      have hstep := sp.trackBlocks_step J m (sp.initState J r) a 0
      have hbits_m : t_m ≤ sp.L₁ * m := by
        simpa [t_m, res, Nat.zero_add] using sp.trackBlocks_bits_le J m (sp.initState J r) a 0
      have hL_le : L ≤ sp.L₁ := sp.oneBlockLen_le st_m
      have hbits_next : t_m + L ≤ N := by
        have h1 : sp.L₁ * m + sp.L₁ = sp.L₁ * (m + 1) := (Nat.mul_succ _ _).symm
        have h2 : sp.L₁ * (m + 1) ≤ sp.L₁ * J := Nat.mul_le_mul_left sp.L₁ hm_le
        omega
      have hy_m : yAt m = (a_m : ℤ) + ((2 ^ (N - t_m) : ℕ) : ℤ) * (q : ℤ) := rfl
      have hy_m1 : yAt (m + 1) =
          ((a_m / 2 ^ L : ℕ) : ℤ) + ((2 ^ (N - (t_m + L)) : ℕ) : ℤ) * (q : ℤ) := by
        dsimp only [yAt]; rw [hstep]
      have hy_rel : yAt m = (2 : ℤ) ^ L * yAt (m + 1) + ((a_m % 2 ^ L : ℕ) : ℤ) := by
        rw [hy_m, hy_m1]
        have h2pow : 2 ^ (N - t_m) = 2 ^ L * 2 ^ (N - (t_m + L)) := by
          rw [← pow_add, show L + (N - (t_m + L)) = N - t_m by omega]
        have ham : a_m = 2 ^ L * (a_m / 2 ^ L) + a_m % 2 ^ L := (Nat.div_add_mod a_m (2 ^ L)).symm
        have hcast1 : (a_m : ℤ) = (2 : ℤ) ^ L * ((a_m / 2 ^ L : ℕ) : ℤ) + ((a_m % 2 ^ L : ℕ) : ℤ) := by
          exact_mod_cast ham
        have hcast2 : ((2 ^ (N - t_m) : ℕ) : ℤ) =
            (2 : ℤ) ^ L * ((2 ^ (N - (t_m + L)) : ℕ) : ℤ) := by exact_mod_cast h2pow
        rw [hcast1, hcast2]
        ring
      have h2L_le_A : (2 : ℝ) ^ L ≤ (sp.A_blk : ℝ) := by
        have h1 : 2 ^ L ≤ 2 ^ sp.L₁ := Nat.pow_le_pow_right (by omega) hL_le
        have h2 : 2 ^ sp.L₁ ≤ sp.A_blk := by unfold A_blk; exact Nat.le_mul_of_pos_right _ (by positivity)
        exact_mod_cast (h1.trans h2)
      have hD1_le_m : ((D₀ + 1 : ℕ) : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
        have hAm : (sp.A_blk : ℝ) ^ m ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 (by omega)
        exact hD1_prod_ge.trans (hX_div_A.trans
          (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hApos m) hAm))
      have h1_le_m : (1 : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
        have h1 : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₀ + 1)
        exact h1.trans hD1_le_m
      have hz0_ge1 : 1 ≤ st_m.eval₀ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (h1_le_m.trans hz0_b.1)
      have hz1_ge1 : 1 ≤ st_m.eval₁ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (h1_le_m.trans hz1_b.1)
      have h2LD0_le : ((2 ^ L * D₀ : ℕ) : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
        have hAm1 : (sp.A_blk : ℝ) ^ (m + 1) ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 hm_le
        have hD0_le : (D₀ : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : D₀ ≤ D₀ + 1)
        have h3 : (D₀ : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ (m + 1) :=
          (hD0_le.trans hD1_prod_ge).trans (hX_div_A.trans
            (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hApos _) hAm1))
        have h5 : (sp.A_blk : ℝ) * (D₀ : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
          rw [le_div_iff₀ (pow_pos hApos m)]
          rw [le_div_iff₀ (pow_pos hApos (m + 1)), pow_succ] at h3
          linarith
        push_cast
        have h6 : (2 : ℝ) ^ L * (D₀ : ℝ) ≤ (sp.A_blk : ℝ) * (D₀ : ℝ) :=
          mul_le_mul_of_nonneg_right h2L_le_A (Nat.cast_nonneg _)
        exact h6.trans h5
      have hz0_def : ((2 ^ L * D₀ : ℕ) : ℤ) ≤ st_m.eval₀ sp.D.red.Q₁.a J (yAt m) := by
        exact_mod_cast (h2LD0_le.trans hz0_b.1)
      have hz1_def : ((2 ^ L * D₀ : ℕ) : ℤ) ≤ st_m.eval₁ sp.D.red.Q₁.a J (yAt m) := by
        exact_mod_cast (h2LD0_le.trans hz1_b.1)
      have hst_next : (sp.trackBlocks J (m + 1) (sp.initState J r) a 0).1 = sp.oneBlock J st_m a_m := by
        rw [hstep]
      rw [hst_next]
      have hb0 := T_iter_bounds L hz0_ge1
      have hb1 := T_iter_bounds L hz1_ge1
      have hT0_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
          (T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ) := by
        rw [← div_div]; exact (div_le_div_of_nonneg_right hz0_b.1 (by positivity)).trans hb0.1
      have hT1_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
          (T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ) := by
        rw [← div_div]; exact (div_le_div_of_nonneg_right hz1_b.1 (by positivity)).trans hb1.1
      have hT0_hi : (T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ) ≤
          2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by
        calc (T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ L * (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb0.2
          _ ≤ (2 : ℝ) ^ L * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz0_b.2 (by positivity)
          _ = 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by ring
      have hT1_hi : (T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ) ≤
          2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by
        calc (T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ L * (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb1.2
          _ ≤ (2 : ℝ) ^ L * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz1_b.2 (by positivity)
          _ = 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := by ring
      by_cases hm_or_s : st_m.merged = true ∨ sp.inSmallSet st_m = true
      · have hblk_ord : sp.oneBlock J st_m a_m = runOrd sp.D.red.Q₁.a J L st_m a_m := by
          by_cases hmg : st_m.merged = true
          · have hL0 : L = 0 := by
              show (if st_m.merged then 0 else _) = 0; rw [ite_eq_left hmg]
            show (if st_m.merged then st_m else _) = runOrd sp.D.red.Q₁.a J L st_m a_m
            rw [ite_eq_left hmg, hL0]; rfl
          · have hsm : sp.inSmallSet st_m = true := hm_or_s.resolve_left hmg
            have hLs : L = sp.L_small := by
              show (if st_m.merged then 0 else if sp.inSmallSet st_m then sp.L_small else sp.L₀) = sp.L_small
              rw [ite_eq_right hmg, ite_eq_left hsm]
            show (if st_m.merged then st_m else if sp.inSmallSet st_m then
                runOrd sp.D.red.Q₁.a J sp.L_small st_m a_m else _) = runOrd sp.D.red.Q₁.a J L st_m a_m
            rw [ite_eq_right hmg, ite_eq_left hsm, hLs]
        rw [hblk_ord, runOrd_eval₀, runOrd_eval₁, ← hy_rel]
        refine ⟨sp.nodiv_step_size_bounds hL_le hT0_lo hT0_hi,
          sp.nodiv_step_size_bounds hL_le hT1_lo hT1_hi, ?_⟩
        intro hall
        obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
        rw [T_iter_label_eq hdef hz0_def, T_iter_label_eq hdef hz1_def]
        exact ⟨hl0, hl1⟩
      · push Not at hm_or_s
        have hmg_f : st_m.merged = false := Bool.eq_false_iff.mpr hm_or_s.1
        have hsm_f : sp.inSmallSet st_m = false := Bool.eq_false_iff.mpr hm_or_s.2
        have hL_eq : L = sp.L₀ := by
          show (if st_m.merged then 0 else if sp.inSmallSet st_m then sp.L_small else sp.L₀) = sp.L₀
          rw [ite_eq_right hm_or_s.1, ite_eq_right hm_or_s.2]
        have hblk_u : sp.oneBlock J st_m a_m =
            applyDiv sp.D sp.L₀ st_m (runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m) := by
          unfold oneBlock usualBlock
          rw [ite_eq_right hm_or_s.1, ite_eq_right hm_or_s.2]
        rw [hblk_u]
        set st_pre := runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m
        have hev0_pre : st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) =
            T^[L] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) := by
          change (runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m).eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) = _
          rw [← hL_eq, runOrd_eval₀, ← hy_rel]
        have hev1_pre : st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) =
            T^[L] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) := by
          change (runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m).eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) = _
          rw [← hL_eq, runOrd_eval₁, ← hy_rel]
        have hpre0_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
            (st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) := hev0_pre ▸ hT0_lo
        have hpre1_lo : (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L) ≤
            (st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) := hev1_pre ▸ hT1_lo
        have hpre0_hi : (st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) ≤
            2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := hev0_pre ▸ hT0_hi
        have hpre1_hi : (st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) : ℝ) ≤
            2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ L := hev1_pre ▸ hT1_hi
        have hy_post_eq : yAt (m + 1) = ((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) +
            ((2 ^ (sp.L₁ * J - (t_m + sp.L₀)) : ℕ) : ℤ) * (q : ℤ) := by
          rw [hy_m1, hL_eq]
        have he_m := sp.trackBlocks_e_ge J m (J - m) (sp.initState J r) a 0
          (by dsimp [initState]; rw [Nat.add_sub_of_le (by omega)])
          (by dsimp [initState]; rw [Nat.add_sub_of_le (by omega)])
        have he_pre := runOrd_e_bounds sp.D.red.Q₁.a J sp.L₀ st_m a_m
        have hdj0 : sp.D.j ≤ st_pre.e₀ :=
          (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.1.trans he_pre.1)
        have hdj1 : sp.D.j ≤ st_pre.e₁ :=
          (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.2.trans he_pre.2.2.1)
        unfold applyDiv
        by_cases hcan1 : canDivArm1 sp.D sp.L₀ st_m st_pre = true
        · rw [ite_eq_left hcan1]
          have hdvd_c1 : (sp.D.M : ℤ) ∣ st_pre.c₁ - sp.D.r₀ := by
            unfold canDivArm1 at hcan1; simp only [decide_eq_true_eq] at hcan1; exact hcan1.2
          obtain ⟨_, hdvd3_Z1, hev1_div⟩ :=
            sp.eval_div_exact hJ hdj1 (y := yAt (m + 1)) hdvd_c1
          have hdiv_true : sp.divHappens J h_res m = true := by
            change (if (st_m.merged || sp.inSmallSet st_m) then false
              else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true
            rw [hmg_f, hsm_f, hcan1]; rfl
          have hZ_eq : sp.divInputZ J h_res m q = st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) := by
            change (if canDivArm1 sp.D sp.L₀ st_m st_pre then
              st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) = _
            rw [ite_eq_left hcan1, ← hy_post_eq]
          refine ⟨sp.nodiv_step_size_bounds hL_le hpre0_lo hpre0_hi, ?_, ?_⟩
          · unfold ArmState.eval₁; dsimp only; rw [hev1_div]
            exact sp.div_step_size_bounds hm_le hL_le hX_div_A hpre1_lo hpre1_hi hdvd3_Z1
          · intro hall
            obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
            have hdiv_pres := hall m (by omega) hdiv_true
            rw [hZ_eq] at hdiv_pres
            constructor
            · change g x = g (st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1))).toNat
              rw [hev0_pre, T_iter_label_eq hdef hz0_def, hl0]
            · change g (x + 1) = g (((sp.D.red.Q₁.a ^ J * 3 ^ (st_pre.e₁ - sp.D.j) : ℕ) : ℤ) *
                yAt (m + 1) + (st_pre.c₁ - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat
              rw [hev1_div]
              change g (x + 1) = g (((st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) - sp.D.b₀) /
                (3 : ℤ) ^ sp.D.j).toNat)
              rw [← hdiv_pres, hev1_pre, T_iter_label_eq hdef hz1_def, hl1]
        · rw [ite_eq_right hcan1]
          by_cases hcan0 : canDivArm0 sp.D sp.L₀ st_m st_pre = true
          · rw [ite_eq_left hcan0]
            have hdvd_c0 : (sp.D.M : ℤ) ∣ st_pre.c₀ - sp.D.r₀ := by
              unfold canDivArm0 at hcan0; simp only [decide_eq_true_eq] at hcan0; exact hcan0.2
            obtain ⟨_, hdvd3_Z0, hev0_div⟩ :=
              sp.eval_div_exact hJ hdj0 (y := yAt (m + 1)) hdvd_c0
            have hdiv_true : sp.divHappens J h_res m = true := by
              change (if (st_m.merged || sp.inSmallSet st_m) then false
                else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true
              rw [hmg_f, hsm_f, hcan0, Bool.or_true]; rfl
            have hZ_eq : sp.divInputZ J h_res m q = st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) := by
              change (if canDivArm1 sp.D sp.L₀ st_m st_pre then
                st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) = _
              rw [ite_eq_right hcan1, ← hy_post_eq]
            refine ⟨?_, sp.nodiv_step_size_bounds hL_le hpre1_lo hpre1_hi, ?_⟩
            · unfold ArmState.eval₀; dsimp only; rw [hev0_div]
              exact sp.div_step_size_bounds hm_le hL_le hX_div_A hpre0_lo hpre0_hi hdvd3_Z0
            · intro hall
              obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
              have hdiv_pres := hall m (by omega) hdiv_true
              rw [hZ_eq] at hdiv_pres
              constructor
              · change g x = g (((sp.D.red.Q₁.a ^ J * 3 ^ (st_pre.e₀ - sp.D.j) : ℕ) : ℤ) *
                  yAt (m + 1) + (st_pre.c₀ - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat
                rw [hev0_div]
                change g x = g (((st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) - sp.D.b₀) /
                  (3 : ℤ) ^ sp.D.j).toNat)
                rw [← hdiv_pres, hev0_pre, T_iter_label_eq hdef hz0_def, hl0]
              · change g (x + 1) = g (st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1))).toNat
                rw [hev1_pre, T_iter_label_eq hdef hz1_def, hl1]
          · rw [ite_eq_right hcan0]
            refine ⟨sp.nodiv_step_size_bounds hL_le hpre0_lo hpre0_hi,
              sp.nodiv_step_size_bounds hL_le hpre1_lo hpre1_hi, ?_⟩
            intro hall
            obtain ⟨hl0, hl1⟩ := hlab_m (fun m' hm' => hall m' (by omega))
            rw [hev0_pre, hev1_pre, T_iter_label_eq hdef hz0_def, T_iter_label_eq hdef hz1_def]
            exact ⟨hl0, hl1⟩
  obtain ⟨_, _, hlab_J⟩ := htrack_inv J (le_refl J)
  have hex_fail : ∃ m < J, sp.divHappens J h_res m = true ∧
      g (sp.divInputZ J h_res m q).toNat ≠
        g (((sp.divInputZ J h_res m q - sp.D.b₀) / (3 : ℤ) ^ sp.D.j).toNat) := by
    by_contra hno
    push Not at hno
    obtain ⟨h0, h1⟩ := hlab_J hno
    have hmerged' : (sp.trackBlocks J J (sp.initState J r) a 0).1.merged = true := by
      rw [sp.trackBlocks_fst, hr_eq, ha_eq]; exact hmerged
    have hev_eq := ArmState.eval_eq_of_merged sp.D.red.Q₁.a J hmerged' (yAt J)
    rw [hev_eq] at h0
    exact hchg (h0.trans h1.symm)
  obtain ⟨m, hm_lt, hdiv_m, hdiv_chg⟩ := hex_fail
  set Z := sp.divInputZ J h_res m q
  obtain ⟨hz0_m, hz1_m, _⟩ := htrack_inv m hm_lt.le
  set res := sp.trackBlocks J m (sp.initState J r) a 0
  set st_m := res.1
  set a_m := res.2.1
  set t_m := res.2.2
  set st_pre := runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m
  have hnot_skip : st_m.merged = false ∧ sp.inSmallSet st_m = false := by
    have hdiv_m' : (if (st_m.merged || sp.inSmallSet st_m) then false
        else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true := hdiv_m
    cases h1 : st_m.merged <;> cases h2 : sp.inSmallSet st_m <;> simp_all
  have hL_eq : sp.oneBlockLen st_m = sp.L₀ := by
    show (if st_m.merged then 0 else if sp.inSmallSet st_m then sp.L_small else sp.L₀) = sp.L₀
    rw [hnot_skip.1, hnot_skip.2]; rfl
  have hbits_m : t_m ≤ sp.L₁ * m := by
    simpa [t_m, res, Nat.zero_add] using sp.trackBlocks_bits_le J m (sp.initState J r) a 0
  have hL0_le : sp.L₀ ≤ sp.L₁ := le_max_left _ _
  have hbits_next : t_m + sp.L₀ ≤ N := by
    have h1 : sp.L₁ * m + sp.L₁ = sp.L₁ * (m + 1) := (Nat.mul_succ _ _).symm
    have h2 : sp.L₁ * (m + 1) ≤ sp.L₁ * J := Nat.mul_le_mul_left sp.L₁ hm_lt
    omega
  have hy_m : yAt m = (a_m : ℤ) + ((2 ^ (N - t_m) : ℕ) : ℤ) * (q : ℤ) := rfl
  have hy_post_eq : yAt (m + 1) = ((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) +
      ((2 ^ (sp.L₁ * J - (t_m + sp.L₀)) : ℕ) : ℤ) * (q : ℤ) := by
    dsimp only [yAt]; rw [sp.trackBlocks_step]
    change ((a_m / 2 ^ sp.oneBlockLen st_m : ℕ) : ℤ) +
      ((2 ^ (N - (t_m + sp.oneBlockLen st_m)) : ℕ) : ℤ) * (q : ℤ) = _
    rw [hL_eq]
  have hy_rel : yAt m = (2 : ℤ) ^ sp.L₀ * yAt (m + 1) + ((a_m % 2 ^ sp.L₀ : ℕ) : ℤ) := by
    rw [hy_m, hy_post_eq]
    have h2pow : 2 ^ (N - t_m) = 2 ^ sp.L₀ * 2 ^ (N - (t_m + sp.L₀)) := by
      rw [← pow_add, show sp.L₀ + (N - (t_m + sp.L₀)) = N - t_m by omega]
    have ham : a_m = 2 ^ sp.L₀ * (a_m / 2 ^ sp.L₀) + a_m % 2 ^ sp.L₀ :=
      (Nat.div_add_mod a_m (2 ^ sp.L₀)).symm
    have hcast1 : (a_m : ℤ) = (2 : ℤ) ^ sp.L₀ * ((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) +
        ((a_m % 2 ^ sp.L₀ : ℕ) : ℤ) := by exact_mod_cast ham
    have hcast2 : ((2 ^ (N - t_m) : ℕ) : ℤ) =
        (2 : ℤ) ^ sp.L₀ * ((2 ^ (N - (t_m + sp.L₀)) : ℕ) : ℤ) := by exact_mod_cast h2pow
    change (a_m : ℤ) + ((2 ^ (N - t_m) : ℕ) : ℤ) * (q : ℤ) =
        (2 : ℤ) ^ sp.L₀ * (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + ((2 ^ (N - (t_m + sp.L₀)) : ℕ) : ℤ) * (q : ℤ)) +
        ((a_m % 2 ^ sp.L₀ : ℕ) : ℤ)
    rw [hcast1, hcast2]; ring
  have hZ_bounds : (X : ℝ) / (sp.A_blk : ℝ) ^ J ≤ (Z : ℝ) ∧
      (Z : ℝ) ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J := by
    have h2L0_le_A : (2 : ℝ) ^ sp.L₀ ≤ (sp.A_blk : ℝ) := by
      have h1 : 2 ^ sp.L₀ ≤ 2 ^ sp.L₁ := Nat.pow_le_pow_right (by omega) hL0_le
      have h2 : 2 ^ sp.L₁ ≤ sp.A_blk := by unfold A_blk; exact Nat.le_mul_of_pos_right _ (by positivity)
      exact_mod_cast (h1.trans h2)
    have hAm1_le : (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀ ≤ (sp.A_blk : ℝ) ^ J := by
      calc (sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀
          ≤ (sp.A_blk : ℝ) ^ m * (sp.A_blk : ℝ) := mul_le_mul_of_nonneg_left h2L0_le_A (pow_nonneg hApos.le m)
        _ = (sp.A_blk : ℝ) ^ (m + 1) := (pow_succ _ m).symm
        _ ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 hm_lt
    have hAm_le : (sp.A_blk : ℝ) ^ m ≤ (sp.A_blk : ℝ) ^ J := pow_le_pow_right₀ hAge1 hm_lt.le
    have hfloor_m : (1 : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ m := by
      have hD1 : (1 : ℝ) ≤ ((D₀ + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ D₀ + 1)
      have h1 : (1 : ℝ) ≤ (X : ℝ) / (sp.A_blk : ℝ) ^ J := (hD1.trans hD1_prod_ge).trans hX_div_A
      exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg _) (pow_pos hApos m) hAm_le)
    have hz0_ge1 : 1 ≤ st_m.eval₀ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (hfloor_m.trans hz0_m.1)
    have hz1_ge1 : 1 ≤ st_m.eval₁ sp.D.red.Q₁.a J (yAt m) := by exact_mod_cast (hfloor_m.trans hz1_m.1)
    have hZ_def : Z = if canDivArm1 sp.D sp.L₀ st_m st_pre then
        st_pre.eval₁ sp.D.red.Q₁.a J (yAt (m + 1)) else st_pre.eval₀ sp.D.red.Q₁.a J (yAt (m + 1)) := by
      change (if canDivArm1 sp.D sp.L₀ st_m st_pre then
        st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) = _
      rw [← hy_post_eq]
    rw [hZ_def]
    split_ifs
    · rw [runOrd_eval₁, ← hy_rel]
      have hb := T_iter_bounds sp.L₀ hz1_ge1
      constructor
      · calc (X : ℝ) / (sp.A_blk : ℝ) ^ J
            ≤ (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hAm1_le
          _ = ((X : ℝ) / (sp.A_blk : ℝ) ^ m) / (2 : ℝ) ^ sp.L₀ := by rw [div_div]
          _ ≤ (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) / (2 : ℝ) ^ sp.L₀ :=
              div_le_div_of_nonneg_right hz1_m.1 (by positivity)
          _ ≤ _ := hb.1
      · calc (T^[sp.L₀] (st_m.eval₁ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ sp.L₀ * (st_m.eval₁ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb.2
          _ ≤ (2 : ℝ) ^ sp.L₀ * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz1_m.2 (by positivity)
          _ = 2 * (X : ℝ) * ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) := by ring
          _ ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J :=
              mul_le_mul_of_nonneg_left hAm1_le (by positivity)
    · rw [runOrd_eval₀, ← hy_rel]
      have hb := T_iter_bounds sp.L₀ hz0_ge1
      constructor
      · calc (X : ℝ) / (sp.A_blk : ℝ) ^ J
            ≤ (X : ℝ) / ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) :=
              div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) hAm1_le
          _ = ((X : ℝ) / (sp.A_blk : ℝ) ^ m) / (2 : ℝ) ^ sp.L₀ := by rw [div_div]
          _ ≤ (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) / (2 : ℝ) ^ sp.L₀ :=
              div_le_div_of_nonneg_right hz0_m.1 (by positivity)
          _ ≤ _ := hb.1
      · calc (T^[sp.L₀] (st_m.eval₀ sp.D.red.Q₁.a J (yAt m)) : ℝ)
            ≤ (2 : ℝ) ^ sp.L₀ * (st_m.eval₀ sp.D.red.Q₁.a J (yAt m) : ℝ) := hb.2
          _ ≤ (2 : ℝ) ^ sp.L₀ * (2 * (X : ℝ) * (sp.A_blk : ℝ) ^ m) :=
              mul_le_mul_of_nonneg_left hz0_m.2 (by positivity)
          _ = 2 * (X : ℝ) * ((sp.A_blk : ℝ) ^ m * (2 : ℝ) ^ sp.L₀) := by ring
          _ ≤ 2 * (X : ℝ) * (sp.A_blk : ℝ) ^ J :=
              mul_le_mul_of_nonneg_left hAm1_le (by positivity)
  have hM_dvd_Z : (sp.D.M : ℤ) ∣ Z - sp.D.r₀ := by
    have he_m := sp.trackBlocks_e_ge J m (J - m) (sp.initState J r) a 0
      (by dsimp [initState]; rw [Nat.add_sub_of_le hm_lt.le])
      (by dsimp [initState]; rw [Nat.add_sub_of_le hm_lt.le])
    have he_pre := runOrd_e_bounds sp.D.red.Q₁.a J sp.L₀ st_m a_m
    have hdj0 : sp.D.j ≤ st_pre.e₀ :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.1.trans he_pre.1)
    have hdj1 : sp.D.j ≤ st_pre.e₁ :=
      (Nat.le_mul_of_pos_right _ (by omega)).trans (he_m.2.trans he_pre.2.2.1)
    have hdiv_or : canDivArm1 sp.D sp.L₀ st_m st_pre = true ∨ canDivArm0 sp.D sp.L₀ st_m st_pre = true := by
      have hdiv_m' : (if (st_m.merged || sp.inSmallSet st_m) then false
        else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true := hdiv_m
      rw [hnot_skip.1, hnot_skip.2] at hdiv_m'
      simpa using hdiv_m'
    change (sp.D.M : ℤ) ∣ (if canDivArm1 sp.D sp.L₀ st_m st_pre then
        st_pre.eval₁ sp.D.red.Q₁.a J _ else st_pre.eval₀ sp.D.red.Q₁.a J _) - sp.D.r₀
    by_cases hcan1 : canDivArm1 sp.D sp.L₀ st_m st_pre = true
    · rw [ite_eq_left hcan1]
      have hc1 : (sp.D.M : ℤ) ∣ st_pre.c₁ - sp.D.r₀ := by
        unfold canDivArm1 at hcan1; simp only [decide_eq_true_eq] at hcan1; exact hcan1.2
      exact (sp.eval_div_exact hJ hdj1 hc1).1
    · rw [ite_eq_right hcan1]
      have hcan0 : canDivArm0 sp.D sp.L₀ st_m st_pre = true := hdiv_or.resolve_left hcan1
      have hc0 : (sp.D.M : ℤ) ∣ st_pre.c₀ - sp.D.r₀ := by
        unfold canDivArm0 at hcan0; simp only [decide_eq_true_eq] at hcan0; exact hcan0.2
      exact (sp.eval_div_exact hJ hdj0 hc0).1
  rcases sp.charged_params_discrep hdef hJ hX_div_A hZ_bounds.1 hZ_bounds.2 hM_dvd_Z hdiv_chg with
      ⟨hn1_nn, hn1_mem⟩ | ⟨hn2_nn, hn2_mem⟩
  · refine ⟨m, Finset.mem_range.mpr hm_lt, false, hdiv_m, ?_, ?_⟩
    · simpa [chargeInt] using hn1_nn
    · simpa [chargeArg, chargeInt] using hn1_mem
  · refine ⟨m, Finset.mem_range.mpr hm_lt, true, hdiv_m, ?_, ?_⟩
    · simpa [chargeInt] using hn2_nn
    · simpa [chargeArg, chargeInt] using hn2_mem

/-- Fiber cardinality of a single residue class mod `H ≥ 1` on `[X, 2X)`. -/
theorem card_Ico_mod_le (X H h_res : ℕ) (hH : 1 ≤ H) :
    (((Finset.Ico X (2 * X)).filter (fun x => x % H = h_res)).card : ℝ) ≤
      ((X : ℝ) + (H : ℝ)) / (H : ℝ) := by
  have hcard : ((Finset.Ico X (2 * X)).filter (fun x => x % H = h_res)).card ≤
      (X + H - 1) / H := by
    rw [← Finset.card_range ((X + H - 1) / H)]
    apply Finset.card_le_card_of_injOn (fun x => (x - X) / H)
    · intro x hx
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx
      simp only [Finset.mem_coe, Finset.mem_range]
      have h1 : x - X < X := by omega
      have h2 : (x - X) / H * H ≤ x - X := Nat.div_mul_le_self _ _
      have h3 : ((x - X) / H + 1) * H ≤ X + H - 1 := by
        rw [Nat.add_mul, one_mul]; omega
      exact (Nat.le_div_iff_mul_le hH).mpr h3
    · intro x₁ hx₁ x₂ hx₂ heq
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hx₁ hx₂
      dsimp only at heq
      have hd1 : (x₁ - X) / H * H + (x₁ - X) % H = x₁ - X := Nat.div_add_mod' _ _
      have hd2 : (x₂ - X) / H * H + (x₂ - X) % H = x₂ - X := Nat.div_add_mod' _ _
      rw [heq] at hd1
      have hlt1 : (x₁ - X) % H < H := Nat.mod_lt _ hH
      have hlt2 : (x₂ - X) % H < H := Nat.mod_lt _ hH
      have hmod_eq : x₁ % H = x₂ % H := hx₁.2.trans hx₂.2.symm
      have hdiffZ : -(H : ℤ) < (x₁ : ℤ) - (x₂ : ℤ) ∧ (x₁ : ℤ) - (x₂ : ℤ) < (H : ℤ) := by omega
      have hsub_dvd : (H : ℤ) ∣ (x₁ : ℤ) - (x₂ : ℤ) := by
        have h1 : ((x₁ : ℤ) - (x₂ : ℤ)) % (H : ℤ) = 0 := by
          rw [Int.sub_emod]
          have : (x₁ : ℤ) % (H : ℤ) = (x₂ : ℤ) % (H : ℤ) := by exact_mod_cast hmod_eq
          rw [this, sub_self, Int.zero_emod]
        exact Int.dvd_of_emod_eq_zero h1
      obtain ⟨k, hk⟩ := hsub_dvd
      have hk0 : k = 0 := by nlinarith
      rw [hk0, mul_zero] at hk
      omega
  have hHpos : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH
  calc (((Finset.Ico X (2 * X)).filter (fun x => x % H = h_res)).card : ℝ)
      ≤ (((X + H - 1) / H : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ((X : ℝ) + (H : ℝ)) / (H : ℝ) := by
        rw [le_div_iff₀ hHpos]
        have h1 : (X + H - 1) / H * H ≤ X + H := by
          have := Nat.div_mul_le_self (X + H - 1) H; omega
        exact_mod_cast h1

/-- Assemble the complete `SteeringGuarantee P Q` from `sp : SteerParams P Q`. -/
noncomputable def toSteeringGuarantee
    (hK_box : ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st) :
    SteeringGuarantee P Q where
  M₀ := sp.D.M
  L₁ := sp.L₁
  hM₀ := sp.D.hM_pos
  hL₁ := le_trans sp.hL₀ (le_max_left _ _)
  η := sp.η
  hη_pos := sp.η_pos
  hη_lt := sp.η_lt_one
  C_surv := sp.C_surv
  C_map := sp.C_map
  hC_surv := by unfold C_surv; linarith [sp.A_gt_one]
  hC_map := sp.C_map_ge_one
  adj_bound := by
    intro g D₀ hdef J hJ X hX
    dsimp only
    set MJ := sp.D.M ^ J
    set N := sp.L₁ * J
    set H := MJ * 2 ^ N
    set lo := Nat.floor ((X : ℝ) / sp.C_map ^ J)
    set hi := Nat.ceil ((X : ℝ) * sp.C_map ^ J)
    have hH_pos : 1 ≤ H := Nat.mul_pos (Nat.pow_pos sp.D.hM_pos) (Nat.pow_pos (by omega))
    let isMerged (h_res : ℕ) : Bool :=
      (sp.runBlocks J J (sp.initState J (h_res % MJ)) (h_res / MJ)).merged
    let S_all := (Finset.Ico X (2 * X)).filter (fun x => g x ≠ g (x + 1))
    let S_alive := S_all.filter (fun x => isMerged (x % H) = false)
    let S_merged := S_all.filter (fun x => isMerged (x % H) = true)
    have hsplit : S_all.card ≤ S_alive.card + S_merged.card := by
      have hsub : S_all ⊆ S_alive ∪ S_merged := by
        intro x hx
        simp only [S_alive, S_merged, Finset.mem_union, Finset.mem_filter]
        cases h : isMerged (x % H)
        · left; exact ⟨hx, rfl⟩
        · right; exact ⟨hx, rfl⟩
      exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have halive_bound : (S_alive.card : ℝ) ≤ sp.C_surv * sp.η ^ J * ((X : ℝ) + (H : ℝ)) := by
      let A_cls := (Finset.range H).filter (fun h_res => isMerged h_res = false)
      have hsub_a : S_alive ⊆ A_cls.biUnion (fun h_res =>
          (Finset.Ico X (2 * X)).filter (fun x => x % H = h_res)) := by
        intro x hx
        simp only [S_alive, S_all, A_cls, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range] at hx ⊢
        exact ⟨x % H, ⟨Nat.mod_lt x hH_pos, hx.2⟩, hx.1.1, rfl⟩
      have hcard_a : (S_alive.card : ℝ) ≤
          ∑ h_res ∈ A_cls, (((Finset.Ico X (2 * X)).filter (fun x => x % H = h_res)).card : ℝ) := by
        have h1 : S_alive.card ≤
            ∑ h_res ∈ A_cls, ((Finset.Ico X (2 * X)).filter (fun x => x % H = h_res)).card :=
          (Finset.card_le_card hsub_a).trans Finset.card_biUnion_le
        exact_mod_cast h1
      have hHposR : (0 : ℝ) < (H : ℝ) := by exact_mod_cast hH_pos
      have hA_card : (A_cls.card : ℝ) ≤ sp.C_surv * sp.η ^ J * (H : ℝ) :=
        sp.alive_classes_bound hJ hK_box
      calc (S_alive.card : ℝ)
          ≤ ∑ h_res ∈ A_cls, (((Finset.Ico X (2 * X)).filter (fun x => x % H = h_res)).card : ℝ) :=
            hcard_a
        _ ≤ ∑ _h_res ∈ A_cls, (((X : ℝ) + (H : ℝ)) / (H : ℝ)) :=
            Finset.sum_le_sum (fun h_res _ => card_Ico_mod_le X H h_res hH_pos)
        _ = (A_cls.card : ℝ) * (((X : ℝ) + (H : ℝ)) / (H : ℝ)) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (sp.C_surv * sp.η ^ J * (H : ℝ)) * (((X : ℝ) + (H : ℝ)) / (H : ℝ)) :=
            mul_le_mul_of_nonneg_right hA_card (by positivity)
        _ = sp.C_surv * sp.η ^ J * ((X : ℝ) + (H : ℝ)) := by
            field_simp [hHposR.ne']
    let BadSet := (Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))
    have hmerged_bound : (S_merged.card : ℝ) ≤ (2 * J * H : ℝ) * (BadSet.card : ℝ) := by
      let Idx := Finset.range H ×ˢ (Finset.range J ×ˢ (Finset.univ : Finset Bool))
      let piece (idx : ℕ × ℕ × Bool) : Finset ℕ :=
        S_merged.filter (fun x =>
          x % H = idx.1 ∧
          sp.divHappens J idx.1 idx.2.1 = true ∧
          0 ≤ sp.chargeInt J idx.1 idx.2.1 idx.2.2 (x / H) ∧
          sp.chargeArg J idx.1 idx.2.1 idx.2.2 (x / H) ∈ BadSet)
      have hsub_m : S_merged ⊆ Idx.biUnion piece := by
        intro x hx
        simp only [S_merged, S_all, Finset.mem_filter, Finset.mem_Ico] at hx
        obtain ⟨⟨⟨hx_lo, hx_hi⟩, hchg⟩, hm_true⟩ := hx
        have hr_eq : (x % H) % MJ = x % MJ := Nat.mod_mod_of_dvd x (dvd_mul_right MJ (2 ^ N))
        have ha_eq : (x % H) / MJ = (x / MJ) % 2 ^ N := Nat.mod_mul_right_div_self x MJ (2 ^ N)
        have hmerged' : (sp.runBlocks J J (sp.initState J (x % MJ)) ((x / MJ) % 2 ^ N)).merged = true := by
          dsimp [isMerged] at hm_true
          rwa [hr_eq, ha_eq] at hm_true
        obtain ⟨m, hm_mem, side, hdiv, hnn, hbad⟩ :=
          sp.merged_change_implies_charged_discrep hdef hJ hX hx_lo hx_hi hchg hmerged'
        rw [Finset.mem_biUnion]
        refine ⟨(x % H, m, side), ?_, ?_⟩
        · simp only [Idx, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true]
          exact ⟨Nat.mod_lt x hH_pos, Finset.mem_range.mp hm_mem⟩
        · dsimp only [piece]
          rw [Finset.mem_filter]
          refine ⟨(by
            simp only [S_merged, S_all, Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨⟨hx_lo, hx_hi⟩, hchg⟩, hm_true⟩), rfl, hdiv, hnn, hbad⟩
      have hpiece_le : ∀ idx ∈ Idx, (piece idx).card ≤ BadSet.card := by
        intro ⟨h_res, m, side⟩ hidx
        simp only [Idx, Finset.mem_product, Finset.mem_range, Finset.mem_univ, and_true] at hidx
        apply Finset.card_le_card_of_injOn (fun x => sp.chargeArg J h_res m side (x / H))
        · intro x hx
          simp only [piece, Finset.mem_coe, Finset.mem_filter] at hx
          exact hx.2.2.2.2
        · intro x₁ hx₁ x₂ hx₂ heq
          simp only [piece, Finset.mem_coe, Finset.mem_filter] at hx₁ hx₂
          have hsm := sp.chargeInt_strictMono hJ hidx.2 side hx₁.2.2.1
          have hq_eq : x₁ / H = x₂ / H := by
            apply hsm.injective
            dsimp only at heq ⊢
            have h1 : (sp.chargeArg J h_res m side (x₁ / H) : ℤ) =
                sp.chargeInt J h_res m side (x₁ / H) := Int.toNat_of_nonneg hx₁.2.2.2.1
            have h2 : (sp.chargeArg J h_res m side (x₂ / H) : ℤ) =
                sp.chargeInt J h_res m side (x₂ / H) := Int.toNat_of_nonneg hx₂.2.2.2.1
            rw [← h1, ← h2, heq]
          calc x₁ = H * (x₁ / H) + x₁ % H := (Nat.div_add_mod x₁ H).symm
            _ = H * (x₂ / H) + x₂ % H := by rw [hq_eq, hx₁.2.1, hx₂.2.1]
            _ = x₂ := Nat.div_add_mod x₂ H
      have hcard_m : S_merged.card ≤ (2 * J * H) * BadSet.card := by
        calc S_merged.card
            ≤ (Idx.biUnion piece).card := Finset.card_le_card hsub_m
          _ ≤ ∑ idx ∈ Idx, (piece idx).card := Finset.card_biUnion_le
          _ ≤ ∑ _idx ∈ Idx, BadSet.card := Finset.sum_le_sum hpiece_le
          _ = Idx.card * BadSet.card := by rw [Finset.sum_const, smul_eq_mul]
          _ = (2 * J * H) * BadSet.card := by
              have hIdx_card : Idx.card = 2 * J * H := by
                simp only [Idx, Finset.card_product, Finset.card_range, Finset.card_univ,
                  Fintype.card_bool]
                ring
              rw [hIdx_card]
      have hcast : (S_merged.card : ℝ) ≤ (((2 * J * H) * BadSet.card : ℕ) : ℝ) := by
        exact_mod_cast hcard_m
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using hcast
    have hsplitR : (S_all.card : ℝ) ≤ (S_alive.card : ℝ) + (S_merged.card : ℝ) := by
      exact_mod_cast hsplit
    change (S_all.card : ℝ) ≤ sp.C_surv * sp.η ^ J * ((X : ℝ) + (H : ℝ)) + (2 * J * H : ℝ) * (BadSet.card : ℝ)
    linarith

end SteerParams

/-- Part I §§2–3 main theorem: every pair of affine forms `P, Q` with `P.norm ≠ Q.norm`
admits a `SteeringGuarantee P Q`. -/
theorem exists_steering_guarantee
    (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    Nonempty (SteeringGuarantee P Q) := by
  obtain ⟨D⟩ := exists_divisionData P Q hne
  obtain ⟨L₀, hL₀, hreach⟩ := reach_class_common_len D.hM_pos D.hM_odd D.r₀ D.hr₀_not_dvd
  let D_bound : ℕ := L₀ + D.j
  let δ : ℝ := (D.j : ℝ) / (4 * ((2 ^ L₀ : ℕ) : ℝ) * ((D_bound : ℝ) ^ 2))
  let lam_h : ℝ := 1 - (1 / 2) * δ * ((D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ))
  let lam_v : ℝ := max lam_h rhoConst
  let C₀ : ℝ := Real.exp (δ * ((2 * L₀ + D.j : ℕ) : ℝ)) + (L₀ : ℝ) + Real.sqrt (D.b₀.natAbs : ℝ)
  let lam' : ℝ := (1 + lam_v) / 2
  let K : ℝ := max 1 (C₀ / (lam' - lam_v))
  let H_max : ℕ := Nat.floor (K / δ)
  let B_max : ℕ := Nat.ceil ((3 : ℝ) ^ H_max * K ^ 2)
  choose mergeTime hmergeTime using relMergeStep_terminates
  let SmallBox : Finset (ℕ × ℤ) :=
    Finset.Icc 0 H_max ×ˢ Finset.Icc (-(B_max : ℤ)) (B_max : ℤ)
  let L_small : ℕ := max 1 (SmallBox.sup mergeTime)
  have hmerge_box : ∀ p : ℕ × ℤ, p.1 ≤ H_max → p.2.natAbs ≤ B_max →
      relMergeStep^[L_small] p = (0, 0) := by
    intro p hp1 hp2
    have hmem : p ∈ SmallBox := by
      simp only [SmallBox, Finset.mem_product, Finset.mem_Icc]
      exact ⟨⟨Nat.zero_le _, hp1⟩, by omega, by omega⟩
    have hle : mergeTime p ≤ L_small :=
      le_trans (Finset.le_sup (f := mergeTime) hmem) (le_max_right _ _)
    rw [show L_small = (L_small - mergeTime p) + mergeTime p by omega,
      Function.iterate_add_apply, hmergeTime p, relMergeStep_iter_zero_zero]
  let sp : SteerParams P Q := {
    D := D
    L₀ := L₀
    hL₀ := hL₀
    hreach := hreach
    H_max := H_max
    B_max := B_max
    L_small := L_small
    hL_small := le_max_left _ _
    hmerge_box := hmerge_box
  }
  have hK_box : ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st := by
    intro st hfalse
    have hnot : ¬ (st.grade ≤ H_max ∧ st.offset.natAbs ≤ B_max) := by
      unfold SteerParams.inSmallSet at hfalse
      simpa using hfalse
    have hδ_pos : 0 < sp.δ := sp.δ_pos
    have hK_pos : 0 < sp.K := by linarith [sp.K_ge_one]
    by_cases hg : st.grade ≤ H_max
    · have hb : B_max < st.offset.natAbs := by omega
      have hU_gt : sp.K ^ 2 < st.U := by
        unfold ArmState.U
        have h3le : (3 : ℝ) ^ st.grade ≤ (3 : ℝ) ^ H_max :=
          pow_le_pow_right₀ (by norm_num) hg
        have h3pos : (0 : ℝ) < (3 : ℝ) ^ st.grade := by positivity
        rw [lt_div_iff₀ h3pos]
        have hB : (3 : ℝ) ^ H_max * sp.K ^ 2 ≤ (B_max : ℝ) := Nat.le_ceil _
        have hbR : (B_max : ℝ) < (st.offset.natAbs : ℝ) := by exact_mod_cast hb
        nlinarith [sq_nonneg sp.K]
      have hsqrt_gt : sp.K < Real.sqrt st.U := by
        rw [← Real.sqrt_sq hK_pos.le]
        exact Real.sqrt_lt_sqrt (sq_nonneg sp.K) hU_gt
      unfold SteerParams.V
      linarith [Real.exp_pos (sp.δ * (st.grade : ℝ))]
    · have hgt : H_max < st.grade := by omega
      have hfloor : K / δ < (st.grade : ℝ) := by
        have h1 : (H_max : ℝ) + 1 ≤ (st.grade : ℝ) := by exact_mod_cast hgt
        have h2 : K / δ < (H_max : ℝ) + 1 := Nat.lt_floor_add_one (K / δ)
        linarith
      have hmul : sp.K < sp.δ * (st.grade : ℝ) := by
        have h1 : sp.K / sp.δ < (st.grade : ℝ) := hfloor
        linarith [(div_lt_iff₀ hδ_pos).mp h1]
      have hexp : sp.K < Real.exp (sp.δ * (st.grade : ℝ)) := by
        have := Real.add_one_le_exp (sp.δ * (st.grade : ℝ))
        linarith
      unfold SteerParams.V
      linarith [Real.sqrt_nonneg st.U]
  exact ⟨sp.toSteeringGuarantee hK_box⟩

end CollatzConjecture.AffineCriterion
