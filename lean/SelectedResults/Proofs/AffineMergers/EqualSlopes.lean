import SelectedResults.Proofs.AffineMergers.MergerLength

/-! Paper 06, Section 3. All estimates are in integer form. -/

namespace AffineMergerLength
set_option maxHeartbeats 2000000

/-- The deterministic policy on the finite range used at the end of the induction. -/
private def tick (p : ℕ × ℤ) : ℕ × ℤ :=
  if p.2 % 2 = 0 then (p.1, p.2 / 2)
  else if p.1 = 0 then
    (1, (3 * (if p.2 % 4 = 1 then p.2 else -p.2) + 1) / 2)
  else (p.1 - 1, (p.2 - 3^(p.1 - 1)) / 2)

private theorem tick_ok (p : ℕ × ℤ) : Steps 1 p (tick p) := by
  obtain ⟨k,c⟩ := p
  by_cases e : c % 2 = 0
  · simpa [tick,e] using Steps.cons (Step.halve (k:=k) (even_of_mod e)) (Steps.refl _)
  have o : Odd c := ⟨c/2,by omega⟩
  cases k with
  | zero =>
    by_cases h : c % 4 = 1
    · simpa [tick,e,h] using Steps.cons (Step.raise (k:=0) o) (Steps.refl _)
    · have o' : Odd (-c) := ⟨-c/2,by omega⟩
      simpa [tick,e,h] using Steps.swapCons (c:=c) (Steps.cons (Step.raise (k:=0) o') (Steps.refl _))
  | succ k =>
    simpa [tick,e] using Steps.cons (Step.lower (k:=k) o) (Steps.refl _)

private theorem ticks (s : ℕ) (p : ℕ × ℤ) : Steps s p (tick^[s] p) := by
  induction s generalizing p with
  | zero => exact Steps.refl _
  | succ s ih =>
    rw [Function.iterate_succ_apply, Nat.add_comm]
    exact Steps.trans (tick_ok p) (ih _)

private theorem table : ∀ z : Fin 21, ∃ s : Fin 12,
    tick^[s.val] (0,(z.val : ℤ)) = (0,0) ∧
    (2:ℤ)^(2*s.val) ≤ 64 * (1+(z.val:ℤ))^5 := by
  decide +kernel

/-- A ratio at most a/b permits the charge T when T a^5 ≤ b^5. -/
theorem fifth_ratio {T A B a b : ℤ} (hT : 0 ≤ T) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hb : 0 < b) (r : b*B ≤ a*A) (h : T*a^5 ≤ b^5) : T*B^5 ≤ A^5 := by
  apply le_of_mul_le_mul_left _ (pow_pos hb 5)
  calc
    _ = T * (b*B)^5 := by ring
    _ ≤ T * (a*A)^5 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) r 5) hT
    _ = T*a^5*A^5 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h (by positivity)

private theorem odd_charge (m : ℕ) (hm : 2 ≤ m) (A B : ℤ)
    (ha : 22 ≤ A) (hb : 1 ≤ B)
    (bound : 2^(m+1)*B ≤ 3*A-2 + 3*2^m) (power : (2:ℤ)^m ≤ 3*A-2) :
    (2:ℤ)^(2*(m+1))*B^5 ≤ A^5 := by
  by_cases big : 5 ≤ m
  · rw [pow_succ] at bound
    apply fifth_ratio (a:=6) (b:=(2:ℤ)^m) (by positivity) (by omega) (by omega)
      (by positivity) (by linarith)
    have e : 2*(m+1)+(3*m-2)=m*5 := by omega
    rw [← pow_mul, ← e, pow_add]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact le_trans (show (6:ℤ)^5 ≤ 2^13 by norm_num)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  interval_cases m
  · apply fifth_ratio (a:=19) (b:=44) (by norm_num) (by omega) (by omega) (by decide)
    · norm_num at bound; omega
    · norm_num
  · apply fifth_ratio (a:=1) (b:=4) (by norm_num) (by omega) (by omega) (by decide)
    · norm_num at bound; omega
    · norm_num
  · apply fifth_ratio (a:=1) (b:=4) (by norm_num) (by omega) (by omega) (by decide)
    · norm_num at bound; omega
    · norm_num

private theorem oriented (c : ℤ) (hc : 21 ≤ |c|) (hc4 : c % 4 = 1) :
    ∃ s : ℕ, ∃ d : ℤ, Steps s (0,c) (0,d) ∧ 0 < s ∧
      (2:ℤ)^(2*s)*(1+|d|)^5 ≤ (1+|c|)^5 := by
  obtain ⟨m,u,ho,eq⟩ := factor_int (show 3*c+1 ≠ 0 by omega)
  have hodd : Odd c := ⟨c/2,by omega⟩
  have hm : 2 ≤ m := by
    by_contra! bad
    obtain ⟨w,hw⟩ := ho
    interval_cases m <;> norm_num at eq <;> omega
  let d := (u-1)/2
  refine ⟨m+1,d,?_,by omega,?_⟩
  · have e : (3*c+1)/2 = 2^(m-1)*u := by
      rw [eq, show (2:ℤ)^m * u = 2 * (2^(m-1)*u) by
        rw [← mul_assoc,← pow_succ',Nat.sub_add_cancel (by omega)]]
      exact Int.mul_ediv_cancel_left _ (by decide)
    have r := Step.raise (k:=0) hodd
    rw [e] at r
    have l : Step (1,u) (0,d) := by simpa [d] using Step.lower (k:=0) ho
    have tr := Steps.cons r (Steps.trans (halve_iter (m-1) 1 u) (Steps.cons l (Steps.refl _)))
    rwa [show m-1+(0+1)+1=m+1 by omega] at tr
  · have t : (2:ℤ)^m*|u| ≤ 3*|c|+1 := by
      rw [← abs_of_nonneg (show 0 ≤ (2:ℤ)^m by positivity), ← abs_mul, ← eq]
      exact (abs_add_le _ _).trans (by rw [abs_mul];norm_num)
    have g : (2:ℤ)^m ≤ 3*|c|+1 := by
      have h : 1 ≤ |u| := Int.one_le_abs (by obtain ⟨w,hw⟩ := ho;omega)
      exact (le_mul_of_one_le_right (by positivity) h).trans t
    have du : 2*(1+|d|) ≤ |u|+3 := by
      obtain ⟨w,hw⟩ := ho
      dsimp [d]
      simp only [abs_eq_max_neg]; omega
    apply odd_charge m hm _ _ (by omega) (by have := abs_nonneg d;omega)
    · rw [pow_succ]
      linarith [mul_le_mul_of_nonneg_left du (show 0 ≤ (2:ℤ)^m by positivity)]
    · omega

private theorem batch_fifth (c : ℤ) (hc : 21 ≤ |c|) :
    ∃ s : ℕ, ∃ d : ℤ, Steps s (0,c) (0,d) ∧ 0 < s ∧
      (2:ℤ)^(2*s)*(1+|d|)^5 ≤ (1+|c|)^5 := by
  by_cases e : c%2 = 0
  · refine ⟨1,c/2,Steps.cons (Step.halve (even_of_mod e)) (Steps.refl _),by decide,?_⟩
    exact fifth_ratio (a:=2) (b:=3) (by norm_num) (by positivity) (by positivity)
      (by decide) (by simp only [abs_eq_max_neg] at hc ⊢; omega) (by norm_num)
  by_cases h : c%4 = 1
  · exact oriented c hc h
  obtain ⟨s,d,st,hs,hb⟩ := oriented (-c) (by rwa [abs_neg]) (by omega)
  exact ⟨s,d,Steps.swapCons st,hs,by rwa [abs_neg] at hb⟩

theorem equal_slopes_fifth (c : ℤ) :
    ∃ s : ℕ, Steps s (0,c) (0,0) ∧ (2:ℤ)^(2*s) ≤ 64*(1+|c|)^5 := by
  by_cases h : |c| ≤ 20
  · obtain ⟨s,stop,charge⟩ := table ⟨c.natAbs,by rw [← Int.natCast_natAbs] at h; omega⟩
    have st := ticks s.val (0,(c.natAbs:ℤ))
    simp only [Int.natCast_natAbs] at stop charge st
    rw [stop] at st
    refine ⟨s.val,?_,charge⟩
    rcases le_total 0 c with pos|neg
    · rwa [abs_of_nonneg pos] at st
    · rw [abs_of_nonpos neg] at st
      exact Steps.swapCons st
  obtain ⟨a,d,st,ha,charge⟩ := batch_fifth c (by omega)
  have lt : d.natAbs < c.natAbs := by
    by_contra! hl
    have mono := pow_le_pow_left₀ (show 0 ≤ 1+|c| by positivity)
      (show 1+|c| ≤ 1+|d| by simp only [← Int.natCast_natAbs]; omega) 5
    have p : (1:ℤ) < 2^(2*a) := one_lt_pow₀ (by decide) (by omega)
    exact (not_lt_of_ge (charge.trans mono)) (lt_mul_of_one_lt_left (by positivity) p)
  obtain ⟨b,endp,hb⟩ := equal_slopes_fifth d
  refine ⟨a+b,st.trans endp,?_⟩
  rw [mul_add, pow_add]
  linarith [mul_le_mul_of_nonneg_left hb (show 0 ≤ (2:ℤ)^(2*a) by positivity)]
termination_by c.natAbs

end AffineMergerLength
