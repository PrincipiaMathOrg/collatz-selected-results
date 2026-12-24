module

public import Mathlib

@[expose] public section

/-! Paper 04. Fourier inversion and the triangle inequality give the
support bound directly, without a choice of normalization for Parseval. -/
namespace SelectedResults.MovingPieces
open Finset Polynomial ZMod
open scoped Classical
variable {d : ℕ} [NeZero d]

private theorem dft_bound (v : ZMod d → ℂ) (k : ZMod d) (M : ℝ)
    (bound : ∀ j, ‖v j‖ ≤ M) :
    ‖dft v k‖ ≤ ((univ.filter fun j => v j ≠ 0).card : ℝ) * M := by
  rw [dft_apply]
  apply le_trans (norm_sum_le _ _)
  simp only [smul_eq_mul, norm_mul, stdAddChar_apply, Circle.norm_coe, one_mul]
  have h := sum_le_card_nsmul (univ.filter fun j => ‖v j‖ ≠ 0) (fun j => ‖v j‖) M
    (fun j _ => bound j)
  rw [sum_filter_ne_zero] at h
  simpa using h

private theorem support_bound (v : ZMod d → ℂ) (nz : ∃ j, v j ≠ 0) :
    d ≤ (univ.filter fun j => v j ≠ 0).card * (univ.filter fun k => dft v k ≠ 0).card := by
  obtain ⟨j,hj⟩ := nz
  obtain ⟨i,_,max⟩ := univ.exists_max_image (fun j => ‖v j‖) ⟨j,mem_univ _⟩
  have pos := lt_of_lt_of_le (norm_pos_iff.mpr hj) (max j (mem_univ _))
  have h := dft_bound (dft v) (-i) _ (fun k => dft_bound v k _ (fun a => max a (mem_univ _)))
  rw [dft_dft] at h
  simp only [neg_neg,smul_eq_mul,norm_mul,Complex.norm_natCast] at h
  rw [← mul_assoc,mul_comm ((univ.filter fun k => dft v k ≠ 0).card : ℝ)] at h
  exact_mod_cast le_of_mul_le_mul_right h pos

/-- The Fourier lemma with the binomial made monic. H divides both
X^d − z^d and a nonzero reduction with at most r terms. -/
theorem sparse_factor {z : ℂ} (hz : z ≠ 0) {r : ℕ} (a : ZMod d → ℂ)
    (nz : ∃ j, a j ≠ 0) (terms : (univ.filter fun j => a j ≠ 0).card ≤ r)
    (H : ℂ[X]) (binomial : H ∣ X^d - C (z^d))
    (divides : H ∣ ∑ j, C (a j) * X^j.val) :
    H.natDegree * r + d ≤ d * r := by
  let v := fun j : ZMod d => a j * z^j.val
  let pt := fun k : ZMod d => z * stdAddChar (-k)
  have inject : Function.Injective pt :=
    fun _ _ e => neg_injective (injective_stdAddChar (mul_left_cancel₀ hz e))
  have values (k : ZMod d) :
      eval (pt k) (∑ j, C (a j) * X^j.val) = dft v k := by
    rw [eval_finsetSum,dft_apply]
    apply sum_congr rfl
    intro j _
    simp only [eval_mul,eval_C,eval_pow,eval_X,pt,mul_pow,← AddChar.map_nsmul_eq_pow,
      nsmul_eq_mul,natCast_zmod_val,mul_neg,smul_eq_mul,v]
    ring
  obtain ⟨B,hB⟩ := binomial
  have prod : H * B ≠ 0 := by
    intro e
    have deg := natDegree_X_pow_sub_C (n:=d) (z^d)
    rw [hB,e,natDegree_zero] at deg
    exact NeZero.ne d deg.symm
  have bn := right_ne_zero_of_mul prod
  have deg : H.natDegree + B.natDegree = d := by
    rw [← natDegree_mul (left_ne_zero_of_mul prod) bn,← hB,natDegree_X_pow_sub_C]
  let s := univ.filter fun k => dft v k ≠ 0
  have roots : s.image pt ⊆ B.roots.toFinset := by
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    rw [Multiset.mem_toFinset,mem_roots bn]
    have eq := congrArg (eval (pt k)) hB
    rw [eval_mul,eval_sub,eval_C,eval_pow,eval_X] at eq
    have point : (pt k)^d = z^d := by
      simp [pt,mul_pow,← AddChar.map_nsmul_eq_pow,nsmul_eq_mul]
    rw [point,sub_self] at eq
    apply (mul_eq_zero.mp eq.symm).resolve_left
    intro he
    apply (mem_filter.mp hk).2
    obtain ⟨Q,hQ⟩ := divides
    rw [← values,hQ,eval_mul,he,zero_mul]
  have card : s.card ≤ B.natDegree := by
    have h := card_le_card roots
    rw [card_image_of_injective _ inject] at h
    exact h.trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  have sparse : (univ.filter fun j => v j ≠ 0).card ≤ r := by
    simpa [v,hz] using terms
  obtain ⟨j,hj⟩ := nz
  have size := (support_bound v ⟨j,mul_ne_zero hj (pow_ne_zero _ hz)⟩).trans
    (Nat.mul_le_mul sparse card)
  calc
    _ ≤ H.natDegree * r + r * B.natDegree := Nat.add_le_add_left size _
    _ = _ := by rw [mul_comm r,← add_mul,deg]

end SelectedResults.MovingPieces
