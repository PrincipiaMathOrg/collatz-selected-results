import SelectedResults.Proofs.SignedMergers.Density

/-! Paper 10, Section 5. Take H = floor(log₂ X / 2). All terms vanish
uniformly in the offset and odd stride when d = o(√(log X)). -/
namespace CollatzConjecture.PurePreparedDensityFiniteNow
open PreparedActualTailNow Real Filter
open scoped Topology
set_option maxRecDepth 8000

private theorem horizon (X : ℕ) (hx : 4 ≤ X) :
    let H := Nat.log 2 X / 2
    let t := √(log X)
    0 < H ∧ 0 < t ∧ t ≤ X ∧ t ≤ 2 * √H ∧ (2:ℝ)^H * t ≤ X := by
  intro H t
  have px : (1:ℝ) < X := by exact_mod_cast (by omega : 1 < X)
  have p : (0:ℝ)<X := by linarith
  have hH : 0 < H := by
    have := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega : 2^2 ≤ X)
    unfold H; omega
  have logle : log X ≤ X := by linarith [log_le_sub_one_of_pos p]
  have t2 : t^2 ≤ X := by unfold t; rw [sq_sqrt (log_pos px).le]; exact logle
  refine ⟨hH,sqrt_pos_of_pos (log_pos px),?_,?_,?_⟩
  · nlinarith [sq_nonneg (t-1)]
  · have up : (X:ℝ) ≤ 2^((Nat.log 2 X).succ) := by
      exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le
    have h := log_le_log p up
    rw [log_pow] at h
    have le : ((Nat.log 2 X).succ:ℝ) ≤ 4*H := by
      exact_mod_cast (by unfold H at *; omega : (Nat.log 2 X).succ ≤ 4*H)
    apply sqrt_le_iff.mpr
    refine ⟨by positivity, h.trans ?_⟩
    rw [mul_pow,sq_sqrt (by positivity)]
    have l : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
    nlinarith [mul_le_of_le_one_right (Nat.cast_nonneg (α:=ℝ) (Nat.log 2 X).succ) l]
  · have le : ((2:ℝ)^H)^2 ≤ X := by
      rw [← pow_mul]
      have hh : H*2 ≤ Nat.log 2 X := by unfold H;omega
      exact_mod_cast (Nat.pow_le_pow_right (by decide : 0 < 2) hh).trans
        (Nat.pow_log_le_self 2 (by omega : X ≠ 0))
    nlinarith [sq_nonneg ((2:ℝ)^H-t)]

private theorem loss (d m X : ℕ) (hx : 4 ≤ X)
    (small : (40*d+657+4*|budget m 0|) / √(log X) < (1:ℝ)/2) :
    let H := Nat.log 2 X / 2
    0 < H ∧ cutoff d < X ∧
    (cutoff d:ℝ)/X + jointBudget m d / √H + 2*(2:ℝ)^H/((X-cutoff d:ℕ):ℝ) ≤
      (40*d+657+4*|budget m 0|) / √(log X) := by
  intro H
  let t := √(log X)
  obtain ⟨ph,pt,tx,th,hx2⟩ := horizon X hx
  have px := pt.trans_le tx
  have cle : (cutoff d:ℝ) ≤ 2*d + 83 := by
    exact_mod_cast (by unfold cutoff nDepth; omega : cutoff d ≤ 2*d+83)
  have cx : 2*(cutoff d:ℝ) < X := by
    rw [div_lt_iff₀ pt] at small
    linarith [abs_nonneg (budget m 0)]
  have lt : cutoff d < X := by exact_mod_cast (show (cutoff d:ℝ) < X by linarith)
  refine ⟨ph,lt,?_⟩
  have a : (cutoff d:ℝ) / X ≤ (2*d+83)/t :=
    (div_le_div_of_nonneg_left (by positivity) pt tx).trans
      (div_le_div_of_nonneg_right cle pt.le)
  have b : jointBudget m d / √H ≤ (2*(19*d+2*|budget m 0|+285))/t := by
    have pos : 0 < H := ph
    rw [div_le_div_iff₀ (by positivity) pt]
    have hj : jointBudget m d ≤ 19*d+2*|budget m 0|+285 := by
      unfold jointBudget; linarith [le_abs_self (budget m 0)]
    have h := mul_le_mul hj th pt.le (by positivity)
    convert h using 1
    ring
  have c : 2*(2:ℝ)^H/((X-cutoff d:ℕ):ℝ) ≤ 4/t := by
    have pos : 0 < X-cutoff d := by omega
    rw [div_le_div_iff₀ (by positivity) pt,Nat.cast_sub lt.le]
    linarith
  refine (add_le_add (add_le_add a b) c).trans ?_
  unfold t
  rw [← add_div,← add_div]
  exact le_of_eq (by ring)

/-- The cutoff and the entire finite upper bound for a varying d. -/
theorem growing_bound (d : ℕ → ℕ) (m : ℕ)
    (slow : Tendsto (fun X => (d X:ℝ)/√(log X)) atTop (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, let H := Nat.log 2 X / 2
      0 < H ∧ cutoff (d X) < X ∧
      (cutoff (d X):ℝ)/X + jointBudget m (d X) / √H + 2*(2:ℝ)^H/((X-cutoff (d X):ℕ):ℝ) < ε := by
  have grow : Tendsto (fun X : ℕ => √(log X)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have bound : Tendsto (fun X => (40*d X+657+4*|budget m 0|) / √(log X)) atTop (𝓝 0) := by
    convert (slow.const_mul 40).add (grow.const_div_atTop (657+4*|budget m 0|)) using 1
    · ext;ring
    · norm_num
  filter_upwards [eventually_ge_atTop 4,bound.eventually (gt_mem_nhds he),
    bound.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))] with X hx hε hsmall
  obtain ⟨a,b,c⟩ := loss (d X) m X hx hsmall
  exact ⟨a,b,c.trans_lt hε⟩

end CollatzConjecture.PurePreparedDensityFiniteNow
