import SelectedResults.Proofs.HankelRank.ExactPrefix

/-! Paper 01, Section 3. Reverse the last b columns and retain one
constant column if and only if its value is nonzero. -/
namespace CollatzConjecture.ATG.Hankel
open Set Submodule
open scoped Classical
set_option maxHeartbeats 1000000

/-- b = 0 covers a constant matrix. Otherwise the first different entry is
at m = 2X + N - 1 - b. -/
theorem tail_rank {K : Type*} [Field K] (f : ℕ → K) (c : K) (X N b : ℕ)
    (width : N ≤ X) (small : b < N)
    (before : ∀ n, X ≤ n → n < 2*X+N-1-b → f n = c)
    (first : 0 < b → f (2*X+N-1-b) ≠ c) :
    (Matrix.of (fun (i : Fin X) (j : Fin N) => f (X+i.val+j.val))).rank =
      b + if c = 0 then 0 else 1 := by
  let m := 2*X+N-1-b
  let d := b + if c = 0 then 0 else 1
  let j : Fin d → Fin N := fun i => ⟨if i.val < b then N-1-i.val else 0,by split <;> omega⟩
  let H : Matrix (Fin X) (Fin N) K := Matrix.of fun i k => f (X+i.val+k.val)
  let V := fun i => H.col (j i)
  have entry (i : Fin d) (r : Fin X) : V i r = f (X+r.val+(j i).val) := rfl
  have left (k : Fin N) (hk : k.val < N-b) : H.col k = fun _ => c := by
    funext r
    exact before (X+r.val+k.val) (by omega) (by omega)
  have sp : span K (range H.col) = span K (range V) := by
    apply le_antisymm
    · apply span_le.mpr
      rintro _ ⟨k,rfl⟩
      by_cases h : k.val < N-b
      · rw [left k h]
        by_cases hc : c = 0
        · subst c; exact zero_mem _
        · apply subset_span
          let i : Fin d := ⟨b,by simp [d,hc]⟩
          exact ⟨i,left (j i) (by simp [j,i];omega)⟩
      · let i : Fin d := ⟨N-1-k.val,by unfold d;omega⟩
        have hj : j i = k := by
          apply Fin.ext
          dsimp [j,i]
          split <;> omega
        apply subset_span
        exact ⟨i,by unfold V;rw [hj]⟩
    · exact span_mono (by rintro _ ⟨i,rfl⟩; exact ⟨j i,rfl⟩)
  have independent : LinearIndependent K V := by
    apply Fintype.linearIndependent_iff.mpr
    intro a ha
    have row (r : Fin X) : ∑ i, a i * V i r = 0 := by
      simpa [Finset.sum_apply] using congrFun ha r
    have top : ∑ i, a i * c = 0 := by
      rw [← row ⟨0,by omega⟩]
      apply Finset.sum_congr rfl
      intro i _
      rw [entry,before _ (by omega) (by dsimp;omega)]
    have vanish : ∀ i : Fin d, i.val < b → a i = 0 := by
      intro i
      induction i using WellFounded.induction (measure (fun v : Fin d => v.val)).wf with
      | h i ih =>
        intro less
        let r : Fin X := ⟨X-b+i.val, by omega⟩
        have pos : V i r ≠ c := by
          rw [entry,show X+r.val+(j i).val=m by dsimp [r,j,m];rw [ite_eq_left less];omega]
          exact first (by omega)
        have eq : ∑ t, a t * (V t r - c) = 0 := by
          simp only [mul_sub,Finset.sum_sub_distrib,row,top,sub_self]
        rw [Finset.sum_eq_single i] at eq
        · exact (mul_eq_zero.mp eq).resolve_right (sub_ne_zero.mpr pos)
        · intro t _ ne
          by_cases h : t.val < i.val
          · rw [ih t h (by omega),zero_mul]
          · have diff : t.val ≠ i.val := fun e => ne (Fin.ext e)
            have early : X+r.val+(j t).val < m := by dsimp [j,r,m];split <;> omega
            rw [entry,before _ (by omega) early,sub_self,mul_zero]
        · simp
    intro i
    by_cases hi : i.val < b
    · exact vanish i hi
    have hc : c ≠ 0 := by intro e; have := i.isLt; simp [d,e] at this;omega
    have dd : d = b+1 := by simp [d,hc]
    rw [Finset.sum_eq_single i] at top
    · exact (mul_eq_zero.mp top).resolve_right hc
    · intro t _ ne
      have diff : t.val ≠ i.val := fun e => ne (Fin.ext e)
      rw [vanish t (by omega),zero_mul]
    · simp
  change H.rank = d
  rw [Matrix.rank_eq_finrank_span_cols,sp,finrank_span_eq_card independent,Fintype.card_fin]

end CollatzConjecture.ATG.Hankel
