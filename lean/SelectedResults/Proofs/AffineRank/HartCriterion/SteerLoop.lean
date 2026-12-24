import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.Division
import SelectedResults.Proofs.AffineRank.HartCriterion.SteerCore

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionSteerLoop`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- All constants and block rules for steering `(x, x + 1)` using `D : DivisionData P Q`. -/
structure SteerParams (P Q : AffineForm) where
  D : DivisionData P Q
  L₀ : ℕ
  hL₀ : 1 ≤ L₀
  hreach : ∀ x : ZMod D.M, ∃ w : List Bool, w.length = L₀ ∧ applyModWord D.M w x = (D.r₀ : ZMod D.M)
  H_max : ℕ
  B_max : ℕ
  L_small : ℕ
  hL_small : 1 ≤ L_small
  hmerge_box : ∀ p : ℕ × ℤ, p.1 ≤ H_max → p.2.natAbs ≤ B_max →
      relMergeStep^[L_small] p = (0, 0)

namespace SteerParams

variable {P Q : AffineForm} (sp : SteerParams P Q)

def D_bound : ℕ := sp.L₀ + sp.D.j

noncomputable def δ : ℝ :=
  (sp.D.j : ℝ) / (4 * ((2 ^ sp.L₀ : ℕ) : ℝ) * ((sp.D_bound : ℝ) ^ 2))

noncomputable def lam_h : ℝ :=
  1 - (1 / 2) * sp.δ * ((sp.D.j : ℝ) / ((2 ^ sp.L₀ : ℕ) : ℝ))

noncomputable def lam_v : ℝ := max sp.lam_h rhoConst

noncomputable def C₀ : ℝ :=
  Real.exp (sp.δ * ((2 * sp.L₀ + sp.D.j : ℕ) : ℝ)) + (sp.L₀ : ℝ) +
    Real.sqrt (sp.D.b₀.natAbs : ℝ)

noncomputable def lam' : ℝ := (1 + sp.lam_v) / 2

noncomputable def K : ℝ := max 1 (sp.C₀ / (sp.lam' - sp.lam_v))

def L₁ : ℕ := max sp.L₀ sp.L_small

def inSmallSet (st : ArmState) : Bool :=
  decide (st.grade ≤ sp.H_max ∧ st.offset.natAbs ≤ sp.B_max)

noncomputable def K' : ℝ :=
  Real.exp (sp.δ * ((sp.H_max + sp.L_small : ℕ) : ℝ)) +
    Real.sqrt (((2 ^ sp.L_small * (sp.B_max + 1) : ℕ) : ℝ))

noncomputable def δ' : ℝ := 1 / ((2 ^ sp.L_small : ℕ) : ℝ)

noncomputable def A : ℝ := (sp.K' + 1) / sp.δ' + 1

noncomputable def η_in : ℝ := (sp.A - 1) / sp.A

noncomputable def η_out : ℝ := 1 - (1 - sp.lam') * sp.K / (sp.K + sp.A)

noncomputable def η : ℝ := max sp.η_in sp.η_out

noncomputable def C_surv : ℝ := 2 + sp.A

noncomputable def V (st : ArmState) : ℝ :=
  Real.exp (sp.δ * (st.grade : ℝ)) + Real.sqrt st.U

noncomputable def W (st : ArmState) : ℝ :=
  if st.merged then 0 else sp.V st + sp.A

def oneBlockLen (st : ArmState) : ℕ :=
  if st.merged then 0 else if sp.inSmallSet st then sp.L_small else sp.L₀

def oneBlock (J : ℕ) (st : ArmState) (u : ℕ) : ArmState :=
  if st.merged then st
  else if sp.inSmallSet st then runOrd sp.D.red.Q₁.a J sp.L_small st u
  else usualBlock sp.D sp.L₀ J st u

def runBlocks (J : ℕ) : ℕ → ArmState → ℕ → ArmState
  | 0, st, _ => st
  | k + 1, st, a =>
    let L := sp.oneBlockLen st
    let st' := sp.oneBlock J st a
    runBlocks J k st' (a / 2 ^ L)

theorem δ_pos : 0 < sp.δ := by
  unfold δ D_bound
  have hj : (0 : ℝ) < (sp.D.j : ℝ) := by exact_mod_cast sp.D.hj
  have hD : (0 : ℝ) < ((sp.L₀ + sp.D.j : ℕ) : ℝ) := by
    have : 1 ≤ sp.L₀ + sp.D.j := by have := sp.hL₀; omega
    exact_mod_cast this
  positivity

theorem lam_h_lt_one : sp.lam_h < 1 := by
  unfold lam_h
  have hδ := sp.δ_pos
  have hj : (0 : ℝ) < (sp.D.j : ℝ) := by exact_mod_cast sp.D.hj
  have hpos : 0 < (1 / 2) * sp.δ * ((sp.D.j : ℝ) / ((2 ^ sp.L₀ : ℕ) : ℝ)) := by positivity
  linarith

theorem lam_v_lt_one : sp.lam_v < 1 := max_lt sp.lam_h_lt_one rhoConst_lt_one

theorem lam'_lt_one : sp.lam' < 1 := by unfold lam'; linarith [sp.lam_v_lt_one]

theorem lam_v_lt_lam' : sp.lam_v < sp.lam' := by unfold lam'; linarith [sp.lam_v_lt_one]

theorem K_ge_one : 1 ≤ sp.K := le_max_left _ _

theorem K'_ge_one : 1 ≤ sp.K' := by
  unfold K'
  have h1 : 1 ≤ Real.exp (sp.δ * ((sp.H_max + sp.L_small : ℕ) : ℝ)) :=
    Real.one_le_exp (mul_nonneg sp.δ_pos.le (Nat.cast_nonneg _))
  have h2 : 0 ≤ Real.sqrt (((2 ^ sp.L_small * (sp.B_max + 1) : ℕ) : ℝ)) := Real.sqrt_nonneg _
  linarith

theorem δ'_pos : 0 < sp.δ' := by unfold δ'; positivity

theorem δ'_le_one : sp.δ' ≤ 1 := by
  unfold δ'
  have h1 : (1 : ℝ) ≤ ((2 ^ sp.L_small : ℕ) : ℝ) := by
    exact_mod_cast Nat.one_le_pow sp.L_small 2 (by omega)
  exact div_le_one_of_le₀ h1 (by positivity)

theorem A_gt_one : 1 < sp.A := by
  unfold A
  have h1 : 0 < (sp.K' + 1) / sp.δ' := div_pos (by linarith [sp.K'_ge_one]) sp.δ'_pos
  linarith

theorem η_pos : 0 < sp.η := by
  unfold η η_in
  have hA := sp.A_gt_one
  have hin : 0 < (sp.A - 1) / sp.A := div_pos (by linarith) (by linarith)
  exact lt_of_lt_of_le hin (le_max_left _ _)

theorem η_lt_one : sp.η < 1 := by
  unfold η η_in η_out
  apply max_lt
  · rw [div_lt_one (by linarith [sp.A_gt_one])]; linarith
  · have h1 : 0 < (1 - sp.lam') * sp.K / (sp.K + sp.A) := by
      have := sp.lam'_lt_one; have := sp.K_ge_one; have := sp.A_gt_one
      positivity
    linarith

theorem V_nonneg (st : ArmState) : 0 ≤ sp.V st := by
  unfold V; linarith [Real.exp_pos (sp.δ * (st.grade : ℝ)), Real.sqrt_nonneg st.U]

theorem oneBlockLen_le (st : ArmState) : sp.oneBlockLen st ≤ sp.L₁ := by
  unfold oneBlockLen L₁
  split_ifs <;> omega

theorem oneBlock_add_mul (J : ℕ) (st : ArmState) (u a' : ℕ) :
    sp.oneBlock J st (u + 2 ^ sp.oneBlockLen st * a') = sp.oneBlock J st u := by
  unfold oneBlock oneBlockLen
  by_cases hm : st.merged = true
  · simp [hm]
  · simp only [hm, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : sp.inSmallSet st = true
    · simp only [hs, ↓reduceIte]
      exact runOrd_add_mul _ _ _ _ _ _
    · simp only [hs, Bool.false_eq_true, ↓reduceIte]
      unfold usualBlock
      rw [runOrd_add_mul]

/-- Usual-block Lyapunov bound `(5)`: `𝔼[V_next] ≤ lam_v * V + C₀`. -/
theorem usualBlock_lyapunov {J : ℕ} (hJ : 1 ≤ J) (st : ArmState)
    (he0 : sp.D.j ≤ st.e₀) (he1 : sp.D.j ≤ st.e₁) :
    avgPow sp.L₀ (fun u => sp.V (usualBlock sp.D sp.L₀ J st u)) ≤
      sp.lam_v * sp.V st + sp.C₀ := by
  have hU_avg : avgPow sp.L₀ (fun u => Real.sqrt (usualBlock sp.D sp.L₀ J st u).U) ≤
      rhoConst * Real.sqrt st.U + ((sp.L₀ : ℝ) + Real.sqrt (sp.D.b₀.natAbs : ℝ)) := by
    have h1 := avgPow_mono (N := sp.L₀) (fun u _ => applyDiv_sqrtU_le sp.D sp.L₀ J st u)
    rw [avgPow_add, avgPow_const] at h1
    have h2 := avgPow_runOrd_sqrtU sp.D.red.hQ₁_odd J sp.L₀ st
    have hr_le : rhoConst ^ sp.L₀ ≤ rhoConst := by
      calc rhoConst ^ sp.L₀ ≤ rhoConst ^ 1 :=
            pow_le_pow_of_le_one rhoConst_pos.le rhoConst_lt_one.le sp.hL₀
        _ = rhoConst := pow_one _
    have hsq0 : 0 ≤ Real.sqrt st.U := Real.sqrt_nonneg _
    nlinarith
  have hexp_avg : avgPow sp.L₀ (fun u => Real.exp (sp.δ * ((usualBlock sp.D sp.L₀ J st u).grade : ℝ))) ≤
      sp.lam_h * Real.exp (sp.δ * (st.grade : ℝ)) +
        Real.exp (sp.δ * ((2 * sp.L₀ + sp.D.j : ℕ) : ℝ)) := by
    by_cases hhi : sp.L₀ + sp.D.j < st.grade
    · have h := usualBlock_avg_exp_high sp.D sp.hL₀ sp.hreach hJ st he0 he1 hhi
      dsimp only at h
      change avgPow sp.L₀ (fun u => Real.exp (sp.δ * ((usualBlock sp.D sp.L₀ J st u).grade : ℝ))) ≤
        sp.lam_h * Real.exp (sp.δ * (st.grade : ℝ)) at h
      linarith [Real.exp_pos (sp.δ * ((2 * sp.L₀ + sp.D.j : ℕ) : ℝ))]
    · have hle_g : st.grade ≤ sp.L₀ + sp.D.j := by omega
      have hpt : ∀ u < 2 ^ sp.L₀,
          Real.exp (sp.δ * ((usualBlock sp.D sp.L₀ J st u).grade : ℝ)) ≤
            Real.exp (sp.δ * ((2 * sp.L₀ + sp.D.j : ℕ) : ℝ)) := by
        intro u _
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_left _ sp.δ_pos.le
        have hno : usualBlock sp.D sp.L₀ J st u = runOrd sp.D.red.Q₁.a J sp.L₀ st u := by
          unfold usualBlock applyDiv canDivArm1 canDivArm0
          have h1 : ¬ (st.e₀ + sp.L₀ + sp.D.j < st.e₁) := by
            unfold ArmState.grade at hle_g; split_ifs at hle_g <;> omega
          have h2 : ¬ (st.e₁ + sp.L₀ + sp.D.j < st.e₀) := by
            unfold ArmState.grade at hle_g; split_ifs at hle_g <;> omega
          simp [h1, h2]
        rw [hno]
        have hg := runOrd_grade_le sp.D.red.Q₁.a J sp.L₀ st u
        exact_mod_cast (show (runOrd sp.D.red.Q₁.a J sp.L₀ st u).grade ≤ 2 * sp.L₀ + sp.D.j by omega)
      have havg := avgPow_mono hpt
      rw [avgPow_const] at havg
      have hlam_nn : 0 ≤ sp.lam_h := by
        unfold lam_h δ D_bound
        have hD : (1 : ℝ) ≤ ((sp.L₀ + sp.D.j : ℕ) : ℝ) := by
          exact_mod_cast (show 1 ≤ sp.L₀ + sp.D.j by have := sp.hL₀; omega)
        have hj_le : (sp.D.j : ℝ) ≤ ((sp.L₀ + sp.D.j : ℕ) : ℝ) := by
          exact_mod_cast (show sp.D.j ≤ sp.L₀ + sp.D.j by omega)
        have h2L : (1 : ℝ) ≤ ((2 ^ sp.L₀ : ℕ) : ℝ) := by
          exact_mod_cast Nat.one_le_pow sp.L₀ 2 (by omega)
        have hterm : (1 / 2) * ((sp.D.j : ℝ) / (4 * ((2 ^ sp.L₀ : ℕ) : ℝ) * ((sp.L₀ + sp.D.j : ℕ) : ℝ) ^ 2)) *
            ((sp.D.j : ℝ) / ((2 ^ sp.L₀ : ℕ) : ℝ)) ≤ 1 := by
          rw [show (1 / 2) * ((sp.D.j : ℝ) / (4 * ((2 ^ sp.L₀ : ℕ) : ℝ) * ((sp.L₀ + sp.D.j : ℕ) : ℝ) ^ 2)) *
              ((sp.D.j : ℝ) / ((2 ^ sp.L₀ : ℕ) : ℝ)) =
              (sp.D.j : ℝ) ^ 2 / (8 * ((2 ^ sp.L₀ : ℕ) : ℝ) ^ 2 * ((sp.L₀ + sp.D.j : ℕ) : ℝ) ^ 2) by ring]
          rw [div_le_one (by positivity)]
          have hsq : (sp.D.j : ℝ) ^ 2 ≤ ((sp.L₀ + sp.D.j : ℕ) : ℝ) ^ 2 := by nlinarith
          have h2sq : (1 : ℝ) ≤ ((2 ^ sp.L₀ : ℕ) : ℝ) ^ 2 := by nlinarith
          nlinarith
        linarith
      linarith [mul_nonneg hlam_nn (Real.exp_pos (sp.δ * (st.grade : ℝ))).le]
  unfold V C₀
  rw [avgPow_add]
  have h1 : sp.lam_h ≤ sp.lam_v := le_max_left _ _
  have h2 : rhoConst ≤ sp.lam_v := le_max_right _ _
  have he_pos := (Real.exp_pos (sp.δ * (st.grade : ℝ))).le
  have hu_nn := Real.sqrt_nonneg st.U
  nlinarith

/-- One-block contraction of shifted Lyapunov function `W(st) = (V(st) + A) * 1_alive`. -/
theorem oneBlock_contraction {J : ℕ} (hJ : 1 ≤ J) (st : ArmState)
    (he0 : sp.D.j ≤ st.e₀) (he1 : sp.D.j ≤ st.e₁)
    (hK_box : sp.inSmallSet st = false → sp.K < sp.V st) :
    avgPow (sp.oneBlockLen st) (fun u => sp.W (sp.oneBlock J st u)) ≤ sp.η * sp.W st := by
  by_cases hm : st.merged = true
  · simp [oneBlockLen, oneBlock, W, hm, avgPow_zero]
  · by_cases hs : sp.inSmallSet st = true
    · have hlen : sp.oneBlockLen st = sp.L_small := by unfold oneBlockLen; simp [hm, hs]
      have hblk : ∀ u, sp.oneBlock J st u = runOrd sp.D.red.Q₁.a J sp.L_small st u := fun u => by
        unfold oneBlock; simp [hm, hs]
      rw [hlen]; simp only [hblk]
      have hbox : st.grade ≤ sp.H_max ∧ st.offset.natAbs ≤ sp.B_max := by
        unfold inSmallSet at hs; simpa using hs
      have hV_le_K' : ∀ u : ℕ, sp.V (runOrd sp.D.red.Q₁.a J sp.L_small st u) ≤ sp.K' := by
        intro u
        unfold V K'
        apply add_le_add
        · apply Real.exp_le_exp.mpr
          apply mul_le_mul_of_nonneg_left _ sp.δ_pos.le
          have hg := runOrd_grade_le sp.D.red.Q₁.a J sp.L_small st u
          exact_mod_cast (show (runOrd sp.D.red.Q₁.a J sp.L_small st u).grade ≤ sp.H_max + sp.L_small by omega)
        · apply Real.sqrt_le_sqrt
          have hU := runOrd_U_worst sp.D.red.Q₁.a J sp.L_small st u
          have hU0 : st.U ≤ (sp.B_max : ℝ) := by
            unfold ArmState.U
            calc (st.offset.natAbs : ℝ) / (3 : ℝ) ^ st.grade
                ≤ (st.offset.natAbs : ℝ) := div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
              _ ≤ (sp.B_max : ℝ) := by exact_mod_cast hbox.2
          have hpow : (0 : ℝ) ≤ (2 : ℝ) ^ sp.L_small := by positivity
          have hcast : ((2 ^ sp.L_small * (sp.B_max + 1) : ℕ) : ℝ) =
              (2 : ℝ) ^ sp.L_small * ((sp.B_max : ℝ) + 1) := by push_cast; ring
          rw [hcast]
          nlinarith
      let u_star := mergeWord sp.D.red.Q₁.a J sp.L_small st
      have hu_lt : u_star < 2 ^ sp.L_small := mergeWord_lt _ _ _ _
      have hu_merged : (runOrd sp.D.red.Q₁.a J sp.L_small st u_star).merged = true := by
        rw [runOrd_mergeWord]
        rw [ArmState.merged_iff_grade_offset]
        have hsim := mergeStep_iter_simulates sp.D.red.hQ₁_odd J sp.L_small st
        have hterm := sp.hmerge_box (st.grade, st.offset) hbox.1 hbox.2
        rw [hterm] at hsim
        exact ⟨hsim.1, by simpa [hsim.1] using hsim.2⟩
      have hW_star : sp.W (runOrd sp.D.red.Q₁.a J sp.L_small st u_star) = 0 := by
        unfold W; simp [hu_merged]
      have hW_bound : ∀ u : ℕ, sp.W (runOrd sp.D.red.Q₁.a J sp.L_small st u) ≤ sp.K' + sp.A := by
        intro u
        unfold W
        split_ifs
        · linarith [sp.K'_ge_one, sp.A_gt_one]
        · linarith [hV_le_K' u]
      have hsum_le : ∑ u ∈ Finset.range (2 ^ sp.L_small),
          sp.W (runOrd sp.D.red.Q₁.a J sp.L_small st u) ≤
          (((2 ^ sp.L_small : ℕ) : ℝ) - 1) * (sp.K' + sp.A) := by
        have h1 : ∑ u ∈ Finset.range (2 ^ sp.L_small),
            sp.W (runOrd sp.D.red.Q₁.a J sp.L_small st u) =
            ∑ u ∈ (Finset.range (2 ^ sp.L_small)).erase u_star,
              sp.W (runOrd sp.D.red.Q₁.a J sp.L_small st u) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_range.mpr hu_lt), hW_star, zero_add]
        rw [h1]
        calc ∑ u ∈ (Finset.range (2 ^ sp.L_small)).erase u_star,
              sp.W (runOrd sp.D.red.Q₁.a J sp.L_small st u)
            ≤ ∑ _u ∈ (Finset.range (2 ^ sp.L_small)).erase u_star, (sp.K' + sp.A) :=
              Finset.sum_le_sum (fun u _ => hW_bound u)
          _ = (((Finset.range (2 ^ sp.L_small)).erase u_star).card : ℝ) * (sp.K' + sp.A) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = (((2 ^ sp.L_small : ℕ) : ℝ) - 1) * (sp.K' + sp.A) := by
              rw [Finset.card_erase_of_mem (Finset.mem_range.mpr hu_lt), Finset.card_range,
                Nat.cast_sub (Nat.one_le_pow _ _ (by omega)), Nat.cast_one]
      have havg_le : avgPow sp.L_small (fun u => sp.W (runOrd sp.D.red.Q₁.a J sp.L_small st u)) ≤
          (1 - sp.δ') * (sp.K' + sp.A) := by
        unfold avgPow δ'
        have hpos : (0 : ℝ) < ((2 ^ sp.L_small : ℕ) : ℝ) := by positivity
        rw [div_le_iff₀ hpos]
        have : (1 - 1 / ((2 ^ sp.L_small : ℕ) : ℝ)) * (sp.K' + sp.A) * ((2 ^ sp.L_small : ℕ) : ℝ) =
            (((2 ^ sp.L_small : ℕ) : ℝ) - 1) * (sp.K' + sp.A) := by
          field_simp [hpos.ne']
        linarith
      have hA_calc : (1 - sp.δ') * (sp.K' + sp.A) ≤ sp.A - 1 := by
        have hδ'pos := sp.δ'_pos
        have hδ'le := sp.δ'_le_one
        have hK'0 : 0 ≤ sp.K' := by linarith [sp.K'_ge_one]
        have hAeq : sp.δ' * sp.A = sp.K' + 1 + sp.δ' := by
          unfold A; field_simp [hδ'pos.ne']
        nlinarith
      have hW_st : sp.W st = sp.V st + sp.A := by unfold W; simp [hm]
      rw [hW_st]
      have hin_le : sp.η_in ≤ sp.η := le_max_left _ _
      have hA0 : 0 < sp.A := by linarith [sp.A_gt_one]
      have hV0 := sp.V_nonneg st
      have hstep : sp.A - 1 ≤ sp.η_in * (sp.V st + sp.A) := by
        unfold η_in
        have h1 : (sp.A - 1) / sp.A * sp.A = sp.A - 1 := div_mul_cancel₀ _ hA0.ne'
        have h2 : 0 ≤ (sp.A - 1) / sp.A := div_nonneg (by linarith [sp.A_gt_one]) hA0.le
        nlinarith
      nlinarith
    · have hs_false : sp.inSmallSet st = false := by cases h : sp.inSmallSet st <;> simp_all
      have hVK : sp.K < sp.V st := hK_box hs_false
      have hlen : sp.oneBlockLen st = sp.L₀ := by unfold oneBlockLen; simp [hm, hs_false]
      have hblk : ∀ u, sp.oneBlock J st u = usualBlock sp.D sp.L₀ J st u := fun u => by
        unfold oneBlock; simp [hm, hs_false]
      rw [hlen]; simp only [hblk]
      have hW_le : ∀ u < 2 ^ sp.L₀,
          sp.W (usualBlock sp.D sp.L₀ J st u) ≤ sp.V (usualBlock sp.D sp.L₀ J st u) + sp.A := by
        intro u _
        unfold W
        split_ifs
        · linarith [sp.V_nonneg (usualBlock sp.D sp.L₀ J st u), sp.A_gt_one]
        · exact le_refl _
      have havg1 : avgPow sp.L₀ (fun u => sp.W (usualBlock sp.D sp.L₀ J st u)) ≤
          avgPow sp.L₀ (fun u => sp.V (usualBlock sp.D sp.L₀ J st u)) + sp.A := by
        calc avgPow sp.L₀ (fun u => sp.W (usualBlock sp.D sp.L₀ J st u))
            ≤ avgPow sp.L₀ (fun u => sp.V (usualBlock sp.D sp.L₀ J st u) + sp.A) :=
              avgPow_mono hW_le
          _ = avgPow sp.L₀ (fun u => sp.V (usualBlock sp.D sp.L₀ J st u)) + sp.A := by
              rw [avgPow_add, avgPow_const]
      have hlyap := sp.usualBlock_lyapunov hJ st he0 he1
      have hC0_le : sp.C₀ ≤ (sp.lam' - sp.lam_v) * sp.V st := by
        have hdiff : 0 < sp.lam' - sp.lam_v := sub_pos.mpr sp.lam_v_lt_lam'
        have hK_ge : sp.C₀ / (sp.lam' - sp.lam_v) ≤ sp.K := le_max_right _ _
        have h1 : sp.C₀ ≤ (sp.lam' - sp.lam_v) * sp.K := (div_le_iff₀' hdiff).mp hK_ge
        nlinarith
      have hV_contract : sp.lam_v * sp.V st + sp.C₀ ≤ sp.lam' * sp.V st := by linarith
      have hW_st : sp.W st = sp.V st + sp.A := by unfold W; simp [hm]
      rw [hW_st]
      have hout_le : sp.η_out ≤ sp.η := le_max_right _ _
      have hVA_pos : 0 ≤ sp.V st + sp.A := by linarith [sp.V_nonneg st, sp.A_gt_one]
      have hout_step : sp.lam' * sp.V st + sp.A ≤ sp.η_out * (sp.V st + sp.A) := by
        unfold η_out
        have hKA_pos : 0 < sp.K + sp.A := by linarith [sp.K_ge_one, sp.A_gt_one]
        have h1m : 0 < 1 - sp.lam' := sub_pos.mpr sp.lam'_lt_one
        have hA0 : 0 < sp.A := by linarith [sp.A_gt_one]
        have hkey : sp.K * (sp.V st + sp.A) ≤ sp.V st * (sp.K + sp.A) := by nlinarith
        have hdiv : sp.K * (sp.V st + sp.A) / (sp.K + sp.A) ≤ sp.V st :=
          (div_le_iff₀ hKA_pos).mpr hkey
        have hmul : (1 - sp.lam') * (sp.K * (sp.V st + sp.A) / (sp.K + sp.A)) ≤
            (1 - sp.lam') * sp.V st := mul_le_mul_of_nonneg_left hdiv h1m.le
        have hrew : (1 - (1 - sp.lam') * sp.K / (sp.K + sp.A)) * (sp.V st + sp.A) =
            (sp.V st + sp.A) - (1 - sp.lam') * (sp.K * (sp.V st + sp.A) / (sp.K + sp.A)) := by ring
        linarith
      nlinarith

theorem oneBlock_e_ge (J k : ℕ) (st : ArmState) (u : ℕ)
    (he0 : sp.D.j * (k + 1) ≤ st.e₀) (he1 : sp.D.j * (k + 1) ≤ st.e₁) :
    sp.D.j * k ≤ (sp.oneBlock J st u).e₀ ∧ sp.D.j * k ≤ (sp.oneBlock J st u).e₁ := by
  have hj_add : sp.D.j * (k + 1) = sp.D.j * k + sp.D.j := Nat.mul_succ _ _
  unfold oneBlock
  split_ifs
  · exact ⟨by omega, by omega⟩
  · have hb := runOrd_e_bounds sp.D.red.Q₁.a J sp.L_small st u
    exact ⟨by omega, by omega⟩
  · unfold usualBlock applyDiv
    have hb := runOrd_e_bounds sp.D.red.Q₁.a J sp.L₀ st u
    split_ifs <;> (try dsimp only) <;> exact ⟨by omega, by omega⟩

/-- Multi-block induction: `𝔼[W(runBlocks k st a)] ≤ η^k * W(st)` for any `N ≥ L₁ * k`. -/
theorem runBlocks_contraction {J : ℕ} (hJ : 1 ≤ J)
    (hK_box : ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st) :
    ∀ (k N : ℕ) (st : ArmState), sp.L₁ * k ≤ N →
      sp.D.j * k ≤ st.e₀ → sp.D.j * k ≤ st.e₁ →
      avgPow N (fun a => sp.W (sp.runBlocks J k st a)) ≤ sp.η ^ k * sp.W st
  | 0, N, st, _, _, _ => by simp [runBlocks, avgPow_const]
  | k + 1, N, st, hN, he0, he1 => by
    let L := sp.oneBlockLen st
    have hL_le : L ≤ sp.L₁ := sp.oneBlockLen_le st
    have hLN : L ≤ N := by
      have : sp.L₁ * (k + 1) = sp.L₁ * k + sp.L₁ := Nat.mul_succ _ _
      omega
    have hrem : sp.L₁ * k ≤ N - L := by
      have : sp.L₁ * (k + 1) = sp.L₁ * k + sp.L₁ := Nat.mul_succ _ _
      omega
    have hj_add : sp.D.j * (k + 1) = sp.D.j * k + sp.D.j := Nat.mul_succ _ _
    rw [show N = L + (N - L) by omega, avgPow_split]
    have hstep_eq : ∀ u < 2 ^ L, ∀ a' : ℕ,
        sp.runBlocks J (k + 1) st (u + 2 ^ L * a') =
          sp.runBlocks J k (sp.oneBlock J st u) a' := by
      intro u hu a'
      conv_lhs => unfold runBlocks
      dsimp only
      have hdiv : (u + 2 ^ L * a') / 2 ^ L = a' := by
        rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by omega)), Nat.div_eq_of_lt hu, zero_add]
      rw [sp.oneBlock_add_mul J st u a', hdiv]
    have hinner : ∀ u < 2 ^ L,
        avgPow (N - L) (fun a' => sp.W (sp.runBlocks J (k + 1) st (u + 2 ^ L * a'))) ≤
          sp.η ^ k * sp.W (sp.oneBlock J st u) := by
      intro u hu
      simp only [hstep_eq u hu]
      obtain ⟨he0', he1'⟩ := sp.oneBlock_e_ge J k st u he0 he1
      exact runBlocks_contraction hJ hK_box k (N - L) (sp.oneBlock J st u) hrem he0' he1'
    have h1 := avgPow_mono hinner
    rw [avgPow_const_mul] at h1
    have h2 := sp.oneBlock_contraction hJ st (by omega) (by omega) (hK_box st)
    have hηk : 0 ≤ sp.η ^ k := pow_nonneg sp.η_pos.le k
    calc avgPow L (fun u => avgPow (N - L) (fun a' =>
            sp.W (sp.runBlocks J (k + 1) st (u + 2 ^ L * a'))))
        ≤ sp.η ^ k * avgPow L (fun u => sp.W (sp.oneBlock J st u)) := h1
      _ ≤ sp.η ^ k * (sp.η * sp.W st) := mul_le_mul_of_nonneg_left h2 hηk
      _ = sp.η ^ (k + 1) * sp.W st := by rw [pow_succ]; ring

/-- Initial symbolic state for `(x, x + 1)` with `x ≡ r (mod M^J)`. -/
def initState (J r : ℕ) : ArmState :=
  ⟨sp.D.j * J, sp.D.j * J, (r : ℤ), (r : ℤ) + 1⟩

theorem W_initState (J r : ℕ) : sp.W (sp.initState J r) = sp.C_surv := by
  have hm : (sp.initState J r).merged = false := by
    unfold initState ArmState.merged; simp
  have hg : (sp.initState J r).grade = 0 := by
    unfold initState ArmState.grade; simp
  have ho : (sp.initState J r).offset = 1 := by
    unfold initState ArmState.offset; simp
  have hU : (sp.initState J r).U = 1 := by
    unfold ArmState.U; rw [hg, ho]; simp
  unfold W V C_surv
  rw [hm, hg, hU]
  simp; ring

/-- Uniform survival count across all `H = M^J * 2^(L₁ * J)` residue classes. -/
theorem alive_classes_bound {J : ℕ} (hJ : 1 ≤ J)
    (hK_box : ∀ st : ArmState, sp.inSmallSet st = false → sp.K < sp.V st) :
    let H := sp.D.M ^ J * 2 ^ (sp.L₁ * J)
    let isMerged (h_res : ℕ) : Bool :=
      (sp.runBlocks J J (sp.initState J (h_res % sp.D.M ^ J)) (h_res / sp.D.M ^ J)).merged
    (((Finset.range H).filter (fun h_res => isMerged h_res = false)).card : ℝ) ≤
      sp.C_surv * sp.η ^ J * (H : ℝ) := by
  dsimp only
  set MJ := sp.D.M ^ J
  set N := sp.L₁ * J
  set H := MJ * 2 ^ N
  let isMerged (h_res : ℕ) : Bool :=
    (sp.runBlocks J J (sp.initState J (h_res % MJ)) (h_res / MJ)).merged
  have hper_r : ∀ r : ℕ,
      (((Finset.range (2 ^ N)).filter (fun a => (sp.runBlocks J J (sp.initState J r) a).merged = false)).card : ℝ) ≤
        sp.C_surv * sp.η ^ J * ((2 ^ N : ℕ) : ℝ) := by
    intro r
    have hcon := sp.runBlocks_contraction hJ hK_box J N (sp.initState J r) (le_refl N)
      (le_refl _) (le_refl _)
    rw [sp.W_initState J r] at hcon
    have hind : ∀ a < 2 ^ N,
        (if (sp.runBlocks J J (sp.initState J r) a).merged = false then (1 : ℝ) else 0) ≤
          sp.W (sp.runBlocks J J (sp.initState J r) a) := by
      intro a _
      unfold W
      cases h : (sp.runBlocks J J (sp.initState J r) a).merged
      · simp only [Bool.false_eq_true, ↓reduceIte]
        linarith [sp.V_nonneg (sp.runBlocks J J (sp.initState J r) a), sp.A_gt_one]
      · simp
    have havg_ind := (avgPow_mono hind).trans hcon
    unfold avgPow at havg_ind
    rw [Finset.sum_boole] at havg_ind
    have h2pos : (0 : ℝ) < ((2 ^ N : ℕ) : ℝ) := by positivity
    rw [div_le_iff₀ h2pos] at havg_ind
    linarith
  have hcard_eq :
      ((Finset.range H).filter (fun h_res => isMerged h_res = false)).card =
      ∑ r ∈ Finset.range MJ,
        ((Finset.range (2 ^ N)).filter (fun a => (sp.runBlocks J J (sp.initState J r) a).merged = false)).card := by
    rw [← Finset.card_sigma]
    apply Finset.card_bij (fun h_res _ => (⟨h_res % MJ, h_res / MJ⟩ : Σ _ : ℕ, ℕ))
    · intro h_res hh
      simp only [Finset.mem_filter, Finset.mem_range] at hh
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter]
      have hMJpos : 0 < MJ := Nat.pow_pos sp.D.hM_pos
      refine ⟨Nat.mod_lt _ hMJpos, ?_, hh.2⟩
      exact (Nat.div_lt_iff_lt_mul hMJpos).mpr (by rw [mul_comm]; exact hh.1)
    · intro h₁ _ h₂ _ heq
      have hmod : h₁ % MJ = h₂ % MJ := congrArg Sigma.fst heq
      have hdiv : h₁ / MJ = h₂ / MJ := congrArg Sigma.snd heq
      calc h₁ = MJ * (h₁ / MJ) + h₁ % MJ := (Nat.div_add_mod h₁ MJ).symm
        _ = MJ * (h₂ / MJ) + h₂ % MJ := by rw [hdiv, hmod]
        _ = h₂ := Nat.div_add_mod h₂ MJ
    · intro ⟨r, a⟩ hmem
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter] at hmem
      obtain ⟨hr, ha, hfalse⟩ := hmem
      have hMJpos : 0 < MJ := Nat.pow_pos sp.D.hM_pos
      refine ⟨r + MJ * a, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_range]
        have hlt : r + MJ * a < H := by
          have : MJ * a + MJ ≤ MJ * 2 ^ N := by
            rw [← Nat.mul_succ]
            exact Nat.mul_le_mul_left MJ ha
          omega
        have hmod : (r + MJ * a) % MJ = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hdiv : (r + MJ * a) / MJ = a := by
          rw [Nat.add_mul_div_left _ _ hMJpos, Nat.div_eq_of_lt hr, zero_add]
        exact ⟨hlt, by dsimp [isMerged]; rw [hmod, hdiv]; exact hfalse⟩
      · have hmod : (r + MJ * a) % MJ = r := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
        have hdiv : (r + MJ * a) / MJ = a := by
          rw [Nat.add_mul_div_left _ _ hMJpos, Nat.div_eq_of_lt hr, zero_add]
        exact Sigma.ext hmod (heq_of_eq hdiv)
  rw [hcard_eq, Nat.cast_sum]
  calc ∑ r ∈ Finset.range MJ,
        (((Finset.range (2 ^ N)).filter (fun a =>
          (sp.runBlocks J J (sp.initState J r) a).merged = false)).card : ℝ)
      ≤ ∑ _r ∈ Finset.range MJ, (sp.C_surv * sp.η ^ J * ((2 ^ N : ℕ) : ℝ)) :=
        Finset.sum_le_sum (fun r _ => hper_r r)
    _ = (MJ : ℝ) * (sp.C_surv * sp.η ^ J * ((2 ^ N : ℕ) : ℝ)) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = sp.C_surv * sp.η ^ J * (H : ℝ) := by
        dsimp [H]; push_cast; ring

/-- Run `m` blocks while tracking `(state, remaining_a, bits_consumed)`. -/
def trackBlocks (J : ℕ) : ℕ → ArmState → ℕ → ℕ → ArmState × ℕ × ℕ
  | 0, st, a, t => (st, a, t)
  | m + 1, st, a, t =>
    let L := sp.oneBlockLen st
    let st' := sp.oneBlock J st a
    trackBlocks J m st' (a / 2 ^ L) (t + L)

theorem trackBlocks_fst (J : ℕ) : ∀ (m : ℕ) (st : ArmState) (a t : ℕ),
    (sp.trackBlocks J m st a t).1 = sp.runBlocks J m st a
  | 0, _, _, _ => rfl
  | m + 1, _, _, _ => trackBlocks_fst J m _ _ _

theorem trackBlocks_step (J : ℕ) : ∀ (m : ℕ) (st : ArmState) (a t : ℕ),
    let res := sp.trackBlocks J m st a t
    let L := sp.oneBlockLen res.1
    sp.trackBlocks J (m + 1) st a t = (sp.oneBlock J res.1 res.2.1, res.2.1 / 2 ^ L, res.2.2 + L)
  | 0, _, _, _ => rfl
  | m + 1, _, _, _ => trackBlocks_step J m _ _ _

theorem trackBlocks_bits_le (J : ℕ) : ∀ (m : ℕ) (st : ArmState) (a t : ℕ),
    (sp.trackBlocks J m st a t).2.2 ≤ t + sp.L₁ * m
  | 0, _, _, t => by simp [trackBlocks]
  | m + 1, st, a, t => by
    conv_lhs => unfold trackBlocks
    dsimp only
    have ih := trackBlocks_bits_le J m (sp.oneBlock J st a) (a / 2 ^ sp.oneBlockLen st)
      (t + sp.oneBlockLen st)
    have hL := sp.oneBlockLen_le st
    have : sp.L₁ * (m + 1) = sp.L₁ * m + sp.L₁ := Nat.mul_succ _ _
    omega

theorem trackBlocks_e_ge (J : ℕ) : ∀ (m k : ℕ) (st : ArmState) (a t : ℕ),
    sp.D.j * (m + k) ≤ st.e₀ → sp.D.j * (m + k) ≤ st.e₁ →
    sp.D.j * k ≤ (sp.trackBlocks J m st a t).1.e₀ ∧
    sp.D.j * k ≤ (sp.trackBlocks J m st a t).1.e₁
  | 0, k, st, _, _, h0, h1 => by
    rw [Nat.zero_add] at h0 h1
    exact ⟨h0, h1⟩
  | m + 1, k, st, a, t, h0, h1 => by
    conv_lhs => unfold trackBlocks
    have h0' : sp.D.j * ((m + k) + 1) ≤ st.e₀ := by
      rwa [show (m + k) + 1 = m + 1 + k by omega]
    have h1' : sp.D.j * ((m + k) + 1) ≤ st.e₁ := by
      rwa [show (m + k) + 1 = m + 1 + k by omega]
    obtain ⟨he0', he1'⟩ := sp.oneBlock_e_ge J (m + k) st a h0' h1'
    exact trackBlocks_e_ge J m k _ _ _ he0' he1'

/-- Whether a division happens at block `m` along residue class `h_res`. -/
def divHappens (J h_res m : ℕ) : Bool :=
  let r := h_res % sp.D.M ^ J
  let a := h_res / sp.D.M ^ J
  let res := sp.trackBlocks J m (sp.initState J r) a 0
  let st_m := res.1
  let a_m := res.2.1
  if st_m.merged || sp.inSmallSet st_m then false
  else
    let st_pre := runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m
    canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre

/-- Pre-division arm value `Z` at block `m` for residue class `h_res` and quotient `q = x / H`. -/
def divInputZ (J h_res m q : ℕ) : ℤ :=
  let r := h_res % sp.D.M ^ J
  let a := h_res / sp.D.M ^ J
  let res := sp.trackBlocks J m (sp.initState J r) a 0
  let st_m := res.1
  let a_m := res.2.1
  let t_m := res.2.2
  let st_pre := runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m
  let y_post : ℤ := ((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) +
    ((2 ^ (sp.L₁ * J - (t_m + sp.L₀)) : ℕ) : ℤ) * (q : ℤ)
  if canDivArm1 sp.D sp.L₀ st_m st_pre then st_pre.eval₁ sp.D.red.Q₁.a J y_post
  else st_pre.eval₀ sp.D.red.Q₁.a J y_post

/-- Charged integer parameter before `.toNat` at block `m` and `side ∈ {false, true}`. -/
def chargeInt (J h_res m : ℕ) (side : Bool) (q : ℕ) : ℤ :=
  let Z := sp.divInputZ J h_res m q
  if side then sp.D.origParam (sp.D.nPrime Z) else sp.D.origParam (sp.D.nParam Z)

/-- Charged natural parameter at block `m` and `side ∈ {false, true}`. -/
def chargeArg (J h_res m : ℕ) (side : Bool) (q : ℕ) : ℕ :=
  (sp.chargeInt J h_res m side q).toNat

/-- Strict monotonicity of `chargeInt` in `q` whenever `divHappens J h_res m = true` and `m < J`. -/
theorem chargeInt_strictMono {J h_res m : ℕ} (hJ : 1 ≤ J) (hm : m < J) (side : Bool)
    (hdiv : sp.divHappens J h_res m = true) :
    StrictMono (fun q : ℕ => sp.chargeInt J h_res m side q) := by
  intro q₁ q₂ hq
  set r := h_res % sp.D.M ^ J
  set a := h_res / sp.D.M ^ J
  set res := sp.trackBlocks J m (sp.initState J r) a 0
  set st_m := res.1
  set a_m := res.2.1
  set t_m := res.2.2
  set st_pre := runOrd sp.D.red.Q₁.a J sp.L₀ st_m a_m
  set step_y : ℕ := 2 ^ (sp.L₁ * J - (t_m + sp.L₀))
  have he_m : sp.D.j * (J - m) ≤ st_m.e₀ ∧ sp.D.j * (J - m) ≤ st_m.e₁ :=
    sp.trackBlocks_e_ge J m (J - m) (sp.initState J r) a 0
      (by dsimp [initState]; rw [Nat.add_sub_of_le hm.le])
      (by dsimp [initState]; rw [Nat.add_sub_of_le hm.le])
  have he_pre : st_m.e₀ ≤ st_pre.e₀ ∧ st_pre.e₀ ≤ st_m.e₀ + sp.L₀ ∧
      st_m.e₁ ≤ st_pre.e₁ ∧ st_pre.e₁ ≤ st_m.e₁ + sp.L₀ :=
    runOrd_e_bounds sp.D.red.Q₁.a J sp.L₀ st_m a_m
  have hdj0 : sp.D.j ≤ st_pre.e₀ := by
    have : sp.D.j ≤ sp.D.j * (J - m) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hdj1 : sp.D.j ≤ st_pre.e₁ := by
    have : sp.D.j ≤ sp.D.j * (J - m) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hM_dvd_slope : ∀ e : ℕ, sp.D.j ≤ e → sp.D.M ∣ sp.D.red.Q₁.a ^ J * 3 ^ e := by
    intro e he
    rw [sp.D.hM_def, mul_comm]
    exact Nat.mul_dvd_mul (dvd_pow_self _ (by omega)) (pow_dvd_pow 3 he)
  have hdivZ_eq : ∀ q : ℕ, sp.divInputZ J h_res m q =
      if canDivArm1 sp.D sp.L₀ st_m st_pre then
        st_pre.eval₁ sp.D.red.Q₁.a J (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + (step_y : ℤ) * (q : ℤ))
      else
        st_pre.eval₀ sp.D.red.Q₁.a J (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + (step_y : ℤ) * (q : ℤ)) :=
    fun _ => rfl
  have hM_dvd_diff : (sp.D.M : ℤ) ∣ sp.divInputZ J h_res m q₂ - sp.divInputZ J h_res m q₁ ∧
      sp.divInputZ J h_res m q₁ < sp.divInputZ J h_res m q₂ := by
    rw [hdivZ_eq q₂, hdivZ_eq q₁]
    have hstep_pos : 0 < step_y := Nat.pow_pos (by omega)
    have hq_diff : (0 : ℤ) < (q₂ : ℤ) - (q₁ : ℤ) := by omega
    split_ifs with hcan1
    · unfold ArmState.eval₁
      have hdiff : ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₁ : ℕ) : ℤ) *
          (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + (step_y : ℤ) * (q₂ : ℤ)) + st_pre.c₁ -
          (((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₁ : ℕ) : ℤ) *
          (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + (step_y : ℤ) * (q₁ : ℤ)) + st_pre.c₁) =
          ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₁ : ℕ) : ℤ) * ((step_y : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ))) := by
        ring
      have hSpos : (0 : ℤ) < ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₁ : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_pos (Nat.pow_pos sp.D.red.Q₁.ha) (Nat.pow_pos (by omega))
      refine ⟨hdiff ▸ dvd_mul_of_dvd_left (by exact_mod_cast hM_dvd_slope st_pre.e₁ hdj1) _, ?_⟩
      have : (0 : ℤ) < ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₁ : ℕ) : ℤ) *
          ((step_y : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ))) := by positivity
      linarith
    · unfold ArmState.eval₀
      have hdiff : ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₀ : ℕ) : ℤ) *
          (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + (step_y : ℤ) * (q₂ : ℤ)) + st_pre.c₀ -
          (((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₀ : ℕ) : ℤ) *
          (((a_m / 2 ^ sp.L₀ : ℕ) : ℤ) + (step_y : ℤ) * (q₁ : ℤ)) + st_pre.c₀) =
          ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₀ : ℕ) : ℤ) * ((step_y : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ))) := by
        ring
      have hSpos : (0 : ℤ) < ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₀ : ℕ) : ℤ) := by
        exact_mod_cast Nat.mul_pos (Nat.pow_pos sp.D.red.Q₁.ha) (Nat.pow_pos (by omega))
      refine ⟨hdiff ▸ dvd_mul_of_dvd_left (by exact_mod_cast hM_dvd_slope st_pre.e₀ hdj0) _, ?_⟩
      have : (0 : ℤ) < ((sp.D.red.Q₁.a ^ J * 3 ^ st_pre.e₀ : ℕ) : ℤ) *
          ((step_y : ℤ) * ((q₂ : ℤ) - (q₁ : ℤ))) := by positivity
      linarith
  have hM_dvd_Z1 : (sp.D.M : ℤ) ∣ sp.divInputZ J h_res m q₁ - sp.D.r₀ := by
    have hdiv' : canDivArm1 sp.D sp.L₀ st_m st_pre = true ∨ canDivArm0 sp.D sp.L₀ st_m st_pre = true := by
      change (if (st_m.merged || sp.inSmallSet st_m) then false
        else canDivArm1 sp.D sp.L₀ st_m st_pre || canDivArm0 sp.D sp.L₀ st_m st_pre) = true at hdiv
      by_cases hskip : (st_m.merged || sp.inSmallSet st_m) = true
      · rw [ite_eq_left hskip] at hdiv; simp at hdiv
      · rw [ite_eq_right hskip] at hdiv; simpa using hdiv
    rw [hdivZ_eq q₁]
    by_cases hcan1 : canDivArm1 sp.D sp.L₀ st_m st_pre = true
    · rw [ite_eq_left hcan1]
      unfold ArmState.eval₁
      have hc1 : (sp.D.M : ℤ) ∣ st_pre.c₁ - sp.D.r₀ := by
        unfold canDivArm1 at hcan1; simp only [decide_eq_true_eq] at hcan1; exact hcan1.2
      rw [add_sub_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hM_dvd_slope st_pre.e₁ hdj1) _) hc1
    · rw [ite_eq_right hcan1]
      have hcan0 : canDivArm0 sp.D sp.L₀ st_m st_pre = true := hdiv'.resolve_left hcan1
      unfold ArmState.eval₀
      have hc0 : (sp.D.M : ℤ) ∣ st_pre.c₀ - sp.D.r₀ := by
        unfold canDivArm0 at hcan0; simp only [decide_eq_true_eq] at hcan0; exact hcan0.2
      rw [add_sub_assoc]
      exact dvd_add (dvd_mul_of_dvd_left (by exact_mod_cast hM_dvd_slope st_pre.e₀ hdj0) _) hc0
  have hM_dvd_Z2 : (sp.D.M : ℤ) ∣ sp.divInputZ J h_res m q₂ - sp.D.r₀ := by
    have hrew : sp.divInputZ J h_res m q₂ - sp.D.r₀ =
        (sp.divInputZ J h_res m q₂ - sp.divInputZ J h_res m q₁) +
        (sp.divInputZ J h_res m q₁ - sp.D.r₀) := by ring
    rw [hrew]; exact dvd_add hM_dvd_diff.1 hM_dvd_Z1
  have hn_lt : sp.D.nParam (sp.divInputZ J h_res m q₁) < sp.D.nParam (sp.divInputZ J h_res m q₂) := by
    unfold DivisionData.nParam
    have h1 := Int.mul_ediv_cancel' hM_dvd_Z1
    have h2 := Int.mul_ediv_cancel' hM_dvd_Z2
    have hMpos : (0 : ℤ) < (sp.D.M : ℤ) := by exact_mod_cast sp.D.hM_pos
    nlinarith [hM_dvd_diff.2]
  dsimp only [chargeInt, DivisionData.origParam, DivisionData.nPrime]
  have hs_pos : (0 : ℤ) < (sp.D.red.s_mul : ℤ) := by exact_mod_cast sp.D.red.hs_mul_pos
  have h2l_pos : (0 : ℤ) < (2 : ℤ) ^ sp.D.l := by positivity
  split_ifs
  · have hstep : (2 : ℤ) ^ sp.D.l * sp.D.nParam (sp.divInputZ J h_res m q₁) +
        (sp.D.q_div : ℤ) * sp.D.red.P₁.b <
        (2 : ℤ) ^ sp.D.l * sp.D.nParam (sp.divInputZ J h_res m q₂) +
        (sp.D.q_div : ℤ) * sp.D.red.P₁.b := by nlinarith
    nlinarith
  · nlinarith

end SteerParams

end CollatzConjecture.AffineCriterion
