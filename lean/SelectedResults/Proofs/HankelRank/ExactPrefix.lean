import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Basic
import SelectedResults.Proofs.HankelRank.LocalRigidity

/-! Sven Ullrich's extension of the local theorem, from project note n-fba138354a. -/

namespace CollatzConjecture.HankelOctave

private theorem factor (n : ℕ) (hn : 0 < n) :
    ∃ t u : ℕ, n = 2^t * (2*u+1) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2 = 0
    · obtain ⟨t,u,hu⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨t+1,u,?_⟩
      rw [Nat.pow_succ', Nat.mul_assoc, ← hu]
      omega
    · exact ⟨0,n/2,by rw [Nat.pow_zero, Nat.one_mul]; omega⟩

private theorem dyadic {K : Type*} {f : ℕ → K} {X : ℕ}
    (even : ∀ u : ℕ, 0 < u → 2*u ≤ 3*X → f (2*u) = f u)
    (t u : ℕ) (hu : 0 < u) (le : 2^t*u ≤ 3*X) : f (2^t*u) = f u := by
  induction t with
  | zero => rw [Nat.pow_zero, Nat.one_mul]
  | succ t ih =>
    rw [Nat.pow_succ', Nat.mul_assoc] at le ⊢
    exact (even _ (Nat.mul_pos (Nat.pow_pos (by decide)) hu) le).trans (ih (by omega))

private theorem unit (t u : ℕ) (hu : u%3 ≠ 0) : (2^t*u)%3 ≠ 0 := by
  induction t with
  | zero => rwa [Nat.pow_zero, Nat.one_mul]
  | succ t ih =>
    rw [Nat.pow_succ', Nat.mul_assoc]
    omega

theorem initial {K : Type*} {f : ℕ → K} {X : ℕ} (large : 512 ≤ X)
    (even : ∀ u : ℕ, 0 < u → 2*u ≤ 3*X → f (2*u) = f u)
    (odd : ∀ u : ℕ, 2*u+1 ≤ 3*X → 3*u+2 ≤ 3*X → f (2*u+1) = f (3*u+2))
    {c : K} (units : ∀ m : ℕ, X+X/32-1 ≤ m → m < 2*X → m%3 ≠ 0 → f m = c) :
    ∀ n : ℕ, X ≤ n → n ≤ X+2*(X/32) → f n = c := by
  intro n lo hi
  obtain ⟨t,u,rfl⟩ := factor n (by omega)
  rw [dyadic even t _ (by omega) (by omega)]
  by_cases hz : u = 0
  · subst u
    change f 1 = c
    change X ≤ 2^t * 1 at lo
    change 2^t * 1 ≤ X+2*(X/32) at hi
    have ht : 2 ≤ t := by
      by_contra h
      have small : 2^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le ht
    rw [Nat.pow_add] at lo hi
    have h5 : f 5 = f 8 := odd 2 (by omega) (by omega)
    have h8 : f 8 = f 1 := dyadic even 3 1 (by decide) (by change 8 ≤ 3*X; omega)
    exact (h5.trans h8).symm.trans
      ((dyadic even s 5 (by decide) (by omega)).symm.trans
        (units _ (by omega) (by omega) (unit s 5 (by decide))))
  · have hp : 0 < 2^t := Nat.pow_pos (by decide)
    have hpu := Nat.le_mul_of_pos_right (2^t) (show 0 < u by omega)
    have hu := Nat.le_mul_of_pos_left u hp
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_left_comm (2^t) 2] at lo hi
    have hm : 2^t*(3*u+2) = 3*(2^t*u)+2^t*2 := by
      rw [Nat.mul_add, Nat.mul_left_comm (2^t) 3]
    exact (odd u (by omega) (by omega)).trans
      ((dyadic even t (3*u+2) (by omega) (by omega)).symm.trans
        (units _ (by omega) (by omega) (unit t _ (by omega))))

end CollatzConjecture.HankelOctave

namespace CollatzConjecture.HankelOctave

/-- The greatest active coefficient propagates equality with the first row.
No restriction on the constant or on the sum of coefficients is needed. -/
theorem spread {K : Type*} [Field K] {f : ℕ → K} {X N : ℕ} {c : K}
    (block : ∀ n : ℕ, X ≤ n → n ≤ X+2*N → f n = c)
    {w : Fin N → K} (nz : ∃ i, w i ≠ 0)
    (eqn : ∀ r : ℕ, r < X → ∑ i : Fin N, w i * f (X+r+i.val) = 0) :
    ∀ n : ℕ, X ≤ n → n < 2*X → f n = c := by
  classical
  let s := Finset.univ.filter (fun i => w i ≠ 0)
  have sn : s.Nonempty := by
    obtain ⟨i, hi⟩ := nz
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨j, hj, top⟩ := s.exists_max_image Fin.val sn
  have wj : w j ≠ 0 := (Finset.mem_filter.mp hj).2
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro xn nx
    by_cases short : n ≤ X + 2*N
    · exact block n xn short
    let r := n - (X + j.val)
    have rx : r < X := by dsimp [r]; omega
    have last : X + r + j.val = n := by dsimp [r]; omega
    have z : (∑ i : Fin N, (w i * f (X+r+i.val) - w i * f (X+0+i.val))) = 0 := by
      rw [Finset.sum_sub_distrib, eqn r rx, eqn 0 (by omega), sub_self]
    rw [Finset.sum_eq_single j] at z
    · rw [last, block (X+0+j.val) (by omega) (by omega)] at z
      exact mul_left_cancel₀ wj (sub_eq_zero.mp z)
    · intro i _ ne
      by_cases wi : w i = 0
      · simp [wi]
      have le : i.val ≤ j.val := top i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,wi⟩)
      have lt : i.val < j.val := by omega
      rw [ih (X+r+i.val) (by omega) (by omega) (by omega),
        block (X+0+i.val) (by omega) (by omega), sub_self]
    · simp

end CollatzConjecture.HankelOctave

namespace CollatzConjecture.HankelOctave

variable {K : Type*} [Field K] {f : ℕ → K} {X : ℕ}

/-- Doubling covers every earlier positive input. -/
theorem prefix_eq (large : 512 ≤ X)
    (even : ∀ u : ℕ, 0 < u → 2*u ≤ 3*X → f (2*u) = f u)
    (odd : ∀ u : ℕ, 2*u+1 ≤ 3*X → 3*u+2 ≤ 3*X → f (2*u+1) = f (3*u+2))
    {c : K} (units : ∀ m : ℕ, X+X/32-1 ≤ m → m < 2*X → m%3 ≠ 0 → f m = c)
    {w : Fin (X/32) → K} (nz : ∃ i, w i ≠ 0)
    (eqn : ∀ r : ℕ, r < X → ∑ i : Fin (X/32), w i * f (X+r+i.val) = 0) :
    ∀ n : ℕ, 0 < n → n ≤ 2*X → f n = c := by
  have oct := spread (initial large even odd units) nz eqn
  suffices H : ∀ d n : ℕ, 0 < n → n < 2*X → X ≤ n+d → f n = c by
    intro n np le
    rcases le.eq_or_lt with h|h
    · rw [h, even X (by omega) (by omega)]
      exact oct X le_rfl (by omega)
    · exact H X n np h (by omega)
  intro d
  induction d with
  | zero => intro n _ h q; exact oct n (by omega) h
  | succ d ih =>
    intro n np h q
    by_cases big : X ≤ n
    · exact oct n big h
    · rw [← even n np (by omega)]
      exact ih _ (by omega) (by omega) (by omega)

def col (f : ℕ → K) (X : ℕ) (j : Fin (X/32)) (i : Fin X) : K := f (X+i.val+j.val)

omit [Field K] in
theorem equal_first (large : 512 ≤ X) (p : ∀ n : ℕ, 0 < n → n ≤ 2*X → f n = f 1) :
    col f X ⟨0,by omega⟩ = col f X ⟨1,by omega⟩ := by
  funext i
  change f (X+i.val+0) = f (X+i.val+1)
  rw [p _ (by omega) (by omega), p (X+i.val+1) (by omega) (by omega)]

/-- The sole input from the local Hankel theorem is that any dependence
forces constancy on the indicated interior positions coprime to three. -/
theorem defect_iff (large : 512 ≤ X)
    (even : ∀ u : ℕ, 0 < u → 2*u ≤ 3*X → f (2*u) = f u)
    (odd : ∀ u : ℕ, 2*u+1 ≤ 3*X → 3*u+2 ≤ 3*X → f (2*u+1) = f (3*u+2))
    (rigid : ¬ LinearIndependent K (col f X) →
      ∃ c, ∀ m : ℕ, X+X/32-1 ≤ m → m < 2*X → m%3 ≠ 0 → f m = c) :
    (¬ LinearIndependent K (col f X)) ↔ (∀ n : ℕ, 0 < n → n ≤ 2*X → f n = f 1) := by
  constructor
  · intro h
    obtain ⟨c,units⟩ := rigid h
    obtain ⟨w,hw,nz⟩ := Fintype.not_linearIndependent_iff.mp h
    have eqn : ∀ r : ℕ, r < X → ∑ i : Fin (X/32), w i * f (X+r+i.val) = 0 := by
      intro r hr
      have he := congrFun hw (⟨r,hr⟩ : Fin X)
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col, Pi.zero_apply] using he
    have a := prefix_eq large even odd units nz eqn
    intro n np le
    rw [a n np le, a 1 (by decide) (by omega)]
  · intro p li
    exact Nat.zero_ne_one (congrArg Fin.val (li.injective (equal_first large p)))

end CollatzConjecture.HankelOctave

namespace CollatzConjecture.ATG.Hankel
open CollatzConjecture.HankelOctave

variable {K : Type*} [Field K] {f : ℕ → K} {X L : ℕ}

/-- At a fixed scale, dependence is precisely constancy through 2X. -/
theorem exact_prefix (h : Internal f L) (large : 512 ≤ X) (cap : 3*X ≤ L) :
    (¬ LinearIndependent K (column f X (X/32))) ↔
      (∀ n : ℕ, 0 < n → n ≤ 2*X → f n = f 1) := by
  apply defect_iff (f:=f) large (fun u up hu => h.even u up (hu.trans cap))
      (fun t _ ht => h.odd t (ht.trans cap))
  intro dep
  obtain ⟨c,hh⟩ := constant_on_units large cap h dep
  exact ⟨c,fun m lo hi hm => hh m ⟨by omega, hi⟩ hm⟩

/-- The first two columns already witness every possible defect. -/
theorem exact_two_columns (h : Internal f L) (large : 512 ≤ X) (cap : 3*X ≤ L) :
    (¬ LinearIndependent K (column f X (X/32))) ↔
      column f X (X/32) ⟨0,by omega⟩ = column f X (X/32) ⟨1,by omega⟩ := by
  constructor
  · intro dep
    exact equal_first large ((exact_prefix h large cap).mp dep)
  · intro eq li
    exact Nat.zero_ne_one (congrArg Fin.val (li.injective eq))

end CollatzConjecture.ATG.Hankel
