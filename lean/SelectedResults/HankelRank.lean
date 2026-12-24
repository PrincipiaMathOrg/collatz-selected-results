import SelectedResults.Proofs.HankelRank.ExactRank

/-!
# Paper 01: dependence of the Hankel columns

The rank formula also covers the constant matrix and arbitrary coefficient fields.
-/

namespace SelectedResults.HankelRank
open CollatzConjecture.ATG.Hankel

variable {K : Type*} [Field K] {f : ℕ → K} {X L : ℕ}

/-- The columns are dependent exactly when `f` is constant through `2X`. -/
theorem dependent_iff_constant (h : Internal f L) (hX : 512 ≤ X) (hL : 3*X ≤ L) :
    (¬ LinearIndependent K (column f X (X/32))) ↔
      ∀ n : ℕ, 0 < n → n ≤ 2*X → f n = f 1 :=
  exact_prefix h hX hL

/-- The columns are dependent exactly when the first two agree. -/
theorem dependent_iff_first_two_equal (h : Internal f L) (hX : 512 ≤ X) (hL : 3*X ≤ L) :
    (¬ LinearIndependent K (column f X (X/32))) ↔
      column f X (X/32) ⟨0, by omega⟩ = column f X (X/32) ⟨1, by omega⟩ :=
  exact_two_columns h hX hL

/-- The three equivalent conditions of Theorem 1, expressed with matrix rank. -/
theorem rank_form {K : Type*} [Field K] {f : ℕ → K} {X L : ℕ}
    (h : Internal f L) (hx : 512 ≤ X) (hl : 3*X ≤ L) :
    let H : Matrix (Fin X) (Fin (X/32)) K := Matrix.of fun i j => f (X+i.val+j.val)
    (H.rank < X/32 ↔ ∀ n, 0 < n → n ≤ 2*X → f n = f 1) ∧
    (H.rank < X/32 ↔ H.col ⟨0, by omega⟩ = H.col ⟨1, by omega⟩) := by
  intro H
  have dep : H.rank < X/32 ↔ ¬ LinearIndependent K H.col := by
    have le := H.rank_le_width
    rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin, Set.finrank,
        ← Matrix.rank_eq_finrank_span_cols]
    omega
  exact ⟨dep.trans (HankelRank.dependent_iff_constant h hx hl),
         dep.trans (HankelRank.dependent_iff_first_two_equal h hx hl)⟩

open scoped Classical

/-- In the dependent case, b counts the columns past the constant prefix.
If b is positive, the first exceptional entry is at 2X + N - 1 - b.
For a constant matrix b is zero. -/
theorem exact_rank (h : Internal f L) (hx : 512 ≤ X) (hl : 3*X ≤ L)
    (dep : ¬ LinearIndependent K (column f X (X/32))) :
    ∃ b < X/32, (∀ n, X ≤ n → n < 2*X+X/32-1-b → f n = f 1) ∧
      (0 < b → f (2*X+X/32-1-b) ≠ f 1) ∧
      (Matrix.of (fun (i : Fin X) (j : Fin (X/32)) => f (X+i.val+j.val))).rank =
        b + if f 1 = 0 then 0 else 1 := by
  have pref := (dependent_iff_constant h hx hl).mp dep
  let e := 2*X+X/32-1
  have stop : ∃ n, e ≤ n ∨ (X ≤ n ∧ f n ≠ f 1) := ⟨e,Or.inl le_rfl⟩
  let m := Nat.find stop
  have hm : e ≤ m ∨ (X ≤ m ∧ f m ≠ f 1) := Nat.find_spec stop
  have hi : m ≤ e := Nat.find_min' stop (Or.inl le_rfl)
  have lo : 2*X < m := by
    rcases hm with he | ⟨hxm,diff⟩
    · unfold e at he; omega
    · by_contra! le
      exact diff (pref m (by omega) le)
  have small : e-m < X/32 := by unfold e at *; omega
  have before : ∀ n, X ≤ n → n < e-(e-m) → f n = f 1 := by
    intro n hn lt
    by_contra ne
    have : m ≤ n := Nat.find_min' stop (Or.inr ⟨hn,ne⟩)
    omega
  have first : 0 < e-m → f (e-(e-m)) ≠ f 1 := by
    intro pos
    rw [show e-(e-m) = m by omega]
    exact (hm.resolve_left (by omega)).2
  exact ⟨e-m,small,before,first,tail_rank f (f 1) X (X/32) (e-m) (by omega) small before first⟩

/-- The same binary label has the same rank in any two fields. -/
theorem binary_rank {F : Type*} [Field F] (g : ℕ → F)
    (hf : Internal f L) (hg : Internal g L) (hx : 512 ≤ X) (hl : 3*X ≤ L)
    (bit : ∀ n, (f n = 0 ∧ g n = 0) ∨ (f n = 1 ∧ g n = 1)) :
    (Matrix.of (fun (i : Fin X) (j : Fin (X/32)) => f (X+i.val+j.val))).rank =
    (Matrix.of (fun (i : Fin X) (j : Fin (X/32)) => g (X+i.val+j.val))).rank := by
  have same (n : ℕ) : f n = f 1 ↔ g n = g 1 := by
    rcases bit n with a|a <;> rcases bit 1 with b|b <;> simp [a,b]
  by_cases dep : ¬ LinearIndependent K (column f X (X/32))
  · obtain ⟨b,hb,before,first,rank⟩ := exact_rank hf hx hl dep
    rw [rank,tail_rank g (g 1) X (X/32) b (by omega) hb
      (fun n hn lt => (same n).mp (before n hn lt))
      (fun pos eq => first pos ((same _).mpr eq))]
    rcases bit 1 with a|a <;> simp [a]
  · have other : LinearIndependent F (column g X (X/32)) := by
      by_contra bad
      exact dep ((dependent_iff_constant hf hx hl).mpr
        fun n hn le => (same n).mpr ((dependent_iff_constant hg hx hl).mp bad n hn le))
    rw [Matrix.rank_eq_finrank_span_cols,Matrix.rank_eq_finrank_span_cols]
    exact (finrank_span_eq_card (not_not.mp dep)).trans (finrank_span_eq_card other).symm

end SelectedResults.HankelRank
