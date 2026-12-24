import SelectedResults.Proofs.AffineMergers.UniformMerger
import SelectedResults.Proofs.AffineMergers.EqualSlopes

/-! Paper 06, Section 4. The integer potential is 3^k times U_k. -/
namespace AffineMergerLength
set_option maxHeartbeats 1800000

/-- The sum of the available charges through level k, in bits. -/
private def cost (k : ℕ) := 5*k + k%2 - pc k

private theorem pc_le (k : ℕ) : pc k ≤ k := by
  induction k with
  | zero => simp [pc_zero]
  | succ k ih => have := pc_succ k; omega

private theorem cost_le (k : ℕ) : cost k ≤ 5*k := by
  unfold cost
  rcases Nat.even_or_odd k with ⟨j,h⟩|⟨j,h⟩
  · omega
  · rw [h,pc_two_mul_add_one]
    omega

private theorem weight_pos (k : ℕ) (c : ℤ) : 0 < weight k c :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

private theorem fifth_compare {x y a b d : ℤ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hb : 0 < b) (r : b*x ≤ a*y) (p : a^5 ≤ d*b^5) : x^5 ≤ d*y^5 := by
  apply le_of_mul_le_mul_left _ (pow_pos hb 5)
  calc
    _ = (b*x)^5 := by rw [mul_pow]
    _ ≤ (a*y)^5 := pow_le_pow_left₀ (by positivity) r 5
    _ = a^5*y^5 := mul_pow _ _ _
    _ ≤ d*b^5*y^5 := mul_le_mul_of_nonneg_right p (by positivity)
    _ = _ := by ring

private theorem charge (k : ℕ) (c : ℤ) :
    ∃ s : ℕ, ∃ z : ℤ, Steps s (k+1,c) (k,z) ∧
      2^(2*s)*(3*weight k z)^5 ≤ (2:ℤ)^(2*(cost (k+1)-cost k))*weight (k+1) c ^ 5 ∧
      cost k ≤ cost (k+1) := by
  obtain ⟨s,z,st,hs,hq,hcase⟩ := grade_step_refined (k:=k+1) (Nat.succ_pos k) c
  simp only [Nat.add_sub_cancel] at st hq hcase
  have pc0 := pc_le k
  have pc1 := pc_le (k+1)
  have pc2 := pc_succ k
  have base : 0 < (3:ℤ)^k := by positivity
  have low := weight_pos k z
  have high := weight_pos (k+1) c
  have left : 3*3^(k+1) ≤ weight (k+1) c := le_max_left _ _
  have right : Q (k+1) c ≤ weight (k+1) c := le_max_right _ _
  rw [pow_succ] at left
  refine ⟨s,z,st,?_⟩
  rcases Nat.even_or_odd (k+1) with he|ho
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr he)] at hs
    have eq : cost (k+1) = cost k + (3 + multiplicity 2 (k+1)) := by
      obtain ⟨w,hw⟩ := he
      unfold cost
      omega
    refine ⟨?_,by omega⟩
    rcases hcase he with ⟨short,q⟩|q
    · have r : 2*(3*weight k z) ≤ 3*weight (k+1) c := by
        unfold weight at low
        change 2*(3*max _ _) ≤ _
        omega
      have h := fifth_compare (d:=16) (by positivity) high.le (by decide) r (by norm_num)
      rw [short]
      calc
        _ ≤ (2:ℤ)^(2*1) * (16 * weight (k+1) c ^ 5) :=
          mul_le_mul_of_nonneg_left h (by positivity)
        _ = (2:ℤ)^6*weight (k+1) c ^ 5 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by decide) (by omega)) (by positivity)
    · have r : 3*weight k z ≤ weight (k+1) c := by
        change 3*max _ _ ≤ _
        omega
      exact mul_le_mul (pow_le_pow_right₀ (by decide) (by omega))
        (pow_le_pow_left₀ (by positivity) r 5) (by positivity) (by positivity)
  · rw [ite_eq_left ho] at hs
    have eq : cost (k+1) = cost k + 5 := by
      have := mult_odd ho
      obtain ⟨w,hw⟩ := ho
      unfold cost
      omega
    have r : 4*(3*weight k z) ≤ 9*weight (k+1) c := by
      change 4*(3*max _ _) ≤ _
      omega
    have h := fifth_compare (d:=64) (by positivity) high.le (by decide) r (by norm_num)
    refine ⟨?_,by omega⟩
    calc
      _ ≤ (2:ℤ)^4 * (64 * weight (k+1) c ^ 5) := mul_le_mul
        (pow_le_pow_right₀ (by decide) (by omega)) h (by positivity) (by positivity)
      _ = _ := by rw [eq,Nat.add_sub_cancel_left];ring

private theorem total (k : ℕ) (c : ℤ) :
    ∃ s : ℕ, Steps s (k,c) (0,0) ∧
      (2:ℤ)^(2*s)*(3^k)^5 ≤ 2^(2*cost k+6)*weight k c ^ 5 := by
  induction k generalizing c with
  | zero =>
    obtain ⟨s,st,h⟩ := equal_slopes_fifth c
    refine ⟨s,st,?_⟩
    have w : 1+|c| ≤ weight 0 c := by simpa [Q] using (show Q 0 c ≤ weight 0 c from le_max_right _ _)
    simpa [cost,pc_zero] using h.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) w 5) (by decide : (0:ℤ)≤64))
  | succ k ih =>
    obtain ⟨a,z,st,h,hm⟩ := charge k c
    obtain ⟨b,fin,hb⟩ := ih z
    refine ⟨a+b,st.trans fin,?_⟩
    calc
      _ = 2^(2*a)*(3:ℤ)^5 * (2^(2*b)*(3^k)^5) := by rw [mul_add,pow_add,pow_succ (3:ℤ)]; ring
      _ ≤ 2^(2*a)*3^5 * (2^(2*cost k+6)*weight k z ^ 5) := mul_le_mul_of_nonneg_left hb (by positivity)
      _ = 2^(2*cost k+6)*(2^(2*a)*(3*weight k z)^5) := by ring
      _ ≤ 2^(2*cost k+6)*(2^(2*(cost (k+1)-cost k))*weight (k+1) c ^ 5) :=
        mul_le_mul_of_nonneg_left h (by positivity)
      _ = _ := by rw [← mul_assoc,← pow_add,show 2*cost k+6+2*(cost (k+1)-cost k)=2*cost (k+1)+6 by omega]

theorem sharp_steps (g : ℕ) (c : ℤ) :
    ∃ s : ℕ, Steps s (g,c) (0,0) ∧
      (s:ℝ) ≤ 5*g + (5/2:ℝ)*Real.logb 2 (max 3 (1+|(c:ℝ)|/3^g)) + 3 := by
  obtain ⟨s,st,h⟩ := total g c
  refine ⟨s,st,?_⟩
  have pos := weight_pos g c
  have h' : (2:ℝ)^(2*s)*(3^g)^5 ≤ 2^(2*cost g+6)*(weight g c:ℝ)^5 := by exact_mod_cast h
  have hl := Real.logb_le_logb_of_le (show (1:ℝ)<2 by norm_num) (by positivity) h'
  rw [Real.logb_mul (by positivity) (by positivity),Real.logb_mul (by positivity) (by positivity),
      Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_pow,Real.logb_pow,
      Real.logb_self_eq_one (by norm_num)] at hl
  have e : max 3 (1+|(c:ℝ)|/3^g) = (weight g c:ℝ)/3^g := by
    unfold weight Q
    push_cast
    rw [← max_div_div_right (show (0:ℝ) ≤ 3^g by positivity)]
    congr 1 <;> field_simp
  rw [e,Real.logb_div (by positivity) (by positivity), Real.logb_pow]
  have hcost : (cost g:ℝ) ≤ 5*g := by exact_mod_cast cost_le g
  push_cast at hl
  linarith

end AffineMergerLength
