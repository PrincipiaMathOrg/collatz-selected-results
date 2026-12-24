import SelectedResults.Proofs.MovingPieces.ThreeValleys

/-! Paper 04, Section 4. At a common root, cancellation occurs separately
for each exponent vector in the remaining variables. -/
namespace SelectedResults.MovingPieces
open CollatzConjecture.ValleyOptimization CollatzConjecture.ValleyOptimization.Manuscript

/-- The four terms have exponent vectors 0, a, b, c after dropping the t
coordinate. U, V, W, Z are the values of u₁, v₁, u₂, v₂ at the common root.
The implications on pure characters record that projection zero makes
their ratios constant on the original tuples. -/
def PairRoot (w : Word) : Prop :=
  ∃ (i j k l n : ℕ) (a b c : Fin n → ℤ) (U V W Z : ℂ),
    w = [(i,j),(k,l)] ∧ (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ U*V*W*Z = 1 ∧
    (a = 0 → U ≠ 1) ∧ (c = 0 → Z ≠ 1) ∧
    (a = c-b → U = W → i = k) ∧ (b-a = -c → V = Z → j = l) ∧
    ∀ y, (if y = 0 then (1:ℂ) else 0) - (if y = a then U else 0) +
      (if y = b then U*V else 0) - (if y = c then U*V*W else 0) = 0

theorem square_of_pair_root {w : Word} (root : PairRoot w) :
    ∃ p, w = [p,p] := by
  obtain ⟨i,j,k,l,n,a,b,c,U,V,W,Z,rfl,moves,one,ha,hc,ones,zeros,groups⟩ := root
  have hp : U*V*W ≠ 0 := left_ne_zero_of_mul (one.trans_ne one_ne_zero)
  have hq := left_ne_zero_of_mul hp
  have hu := left_ne_zero_of_mul hq
  have base := groups 0
  have hb : b = 0 := by
    by_contra nb
    by_cases za : a = 0
    · by_cases zc : c = 0
      · have h := groups b
        simp [za,zc,nb,hq] at h
      · simp [za,Ne.symm nb,Ne.symm zc] at base
        exact ha za (by linear_combination -base)
    · by_cases zc : c = 0
      · simp [zc,Ne.symm nb,Ne.symm za] at base
        have e : U*V*W = 1 := by linear_combination -base
        rw [e,one_mul] at one
        exact hc zc one
      · simp [Ne.symm za,Ne.symm nb,Ne.symm zc] at base
  subst b
  have ac : a = c := by
    by_contra ne
    by_cases za : a = 0
    · have nc : c ≠ 0 := fun e => ne (za.trans e.symm)
      have h := groups c
      simp [za,nc,hp] at h
    · have h := groups a
      simp [ne,za,hu] at h
  subst c
  have na : a ≠ 0 := by simpa using moves
  have atA := groups a
  simp [na.symm] at base
  simp [na] at atA
  have uv : U*V = -1 := by linear_combination base
  rw [uv] at atA one
  have uw : U = W := by linear_combination -atA
  have vz : V = Z := by
    apply mul_left_cancel₀ hu
    rw [uv]
    rw [← uw] at one
    linear_combination one
  have ik := ones (by simp) uw
  have jl := zeros (by simp) vz
  exact ⟨(i,j),by rw [ik,jl]⟩

theorem primitive_no_pair_root {w : Word} (prim : Primitive w) : ¬ PairRoot w := by
  intro root
  obtain ⟨p,rfl⟩ := square_of_pair_root root
  apply prim (bits [p]) 2 (by decide)
  simp [bits,List.replicate_succ,List.append_assoc]

end SelectedResults.MovingPieces
