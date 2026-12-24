import SelectedResults.Proofs.AffineMergers.UniformMerger

/-! Extending a fixed prefix and preserving all earlier equalities in Paper 06. -/
namespace AffineMergerLength
open CollatzConjecture.DeterministicAffineMerger Function

/-- The slopes are a and 3^g a. The intercepts are arbitrary integers. -/
structure AffinePair where
  a : ℤ
  b : ℤ
  g : ℕ
  d : ℤ
  positive : 0 < a
  odd : Odd a

def AffinePair.agree (p : AffinePair) (s : ℕ) (x : ℤ) : Prop :=
  T^[s] (p.a*x+p.b) = T^[s] (3^p.g*p.a*x+p.d)

private theorem shifted (j : ℕ) (x : ℤ) :
    ∃ e : ℕ, ∀ y : ℤ, T^[j] (x+2^j*y) = T^[j] x + 3^e*y := by
  induction j generalizing x with
  | zero => exact ⟨0,by simp⟩
  | succ j ih =>
    obtain ⟨e,he⟩ := ih (T x)
    by_cases h : x%2 = 0
    · refine ⟨e, fun y => ?_⟩
      have eq : T (x + 2^(j+1)*y) = T x + 2^j*y := by
        rw [pow_succ',mul_assoc,T_of_even (by omega),T_of_even h]
        omega
      rw [iterate_succ_apply,eq,he,iterate_succ_apply]
    · refine ⟨e+1, fun y => ?_⟩
      have eq : T (x + 2^(j+1)*y) = T x + 2^j*(3*y) := by
        rw [pow_succ',mul_assoc,T_of_odd (by omega),T_of_odd (by omega : x%2=1)]
        rw [show (2:ℤ)^j*(3*y)=3*(2^j*y) by ring]
        omega
      rw [iterate_succ_apply,eq,he,iterate_succ_apply,pow_succ,mul_assoc]

private theorem ordered (A x y : ℤ) (g : ℕ) (h : Odd A) :
    ∃ s : ℕ, ∃ r : ℤ, ∀ q : ℤ,
      T^[s] (x+A*(r+2^s*q)) = T^[s] (y+3^g*A*(r+2^s*q)) := by
  obtain ⟨s,_,z,hz⟩ := bounded_merger g (y-3^g*x)
  obtain ⟨w,hw⟩ := h
  obtain ⟨u,v,hu⟩ : IsCoprime A (2^s) :=
    IsCoprime.pow_right (show IsCoprime A (2:ℤ) from ⟨1,-w,by rw [hw];ring⟩)
  refine ⟨s,u*(z-x),fun q => ?_⟩
  have e : x + A*(u*(z-x)+2^s*q) = z+2^s*(A*q-v*(z-x)) := by
    linear_combination (z-x)*hu
  rw [show y+3^g*A*(u*(z-x)+2^s*q)=3^g*(x+A*(u*(z-x)+2^s*q))+(y-3^g*x) by ring,e]
  exact (hz _).symm

private theorem shifted_pair (A x y : ℤ) (k l : ℕ) (h : Odd A) :
    ∃ s : ℕ, ∃ r : ℤ, ∀ q : ℤ,
      T^[s] (x+3^k*A*(r+2^s*q)) = T^[s] (y+3^l*A*(r+2^s*q)) := by
  have odd (e : ℕ) : Odd ((3:ℤ)^e*A) := (Odd.pow (by decide : Odd (3:ℤ))).mul h
  rcases le_total k l with hl|hk
  · obtain ⟨s,r,hq⟩ := ordered _ x y (l-k) (odd k)
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hl] at hq
    exact ⟨s,r,hq⟩
  · obtain ⟨s,r,hq⟩ := ordered _ y x (k-l) (odd l)
    rw [← mul_assoc,← pow_add,Nat.sub_add_cancel hk] at hq
    exact ⟨s,r,fun q => (hq q).symm⟩

private theorem extend (p : AffinePair) (j : ℕ) (b : ℤ) :
    ∃ s : ℕ, ∃ r : ℤ, ∀ q : ℤ, p.agree (j+s) (b+2^j*(r+2^s*q)) := by
  obtain ⟨k,hk⟩ := shifted j (p.a*b+p.b)
  obtain ⟨l,hl⟩ := shifted j (3^p.g*p.a*b+p.d)
  obtain ⟨s,r,hq⟩ := shifted_pair _ (T^[j] (p.a*b+p.b)) (T^[j] (3^p.g*p.a*b+p.d))
    k (l+p.g) p.odd
  refine ⟨s,r,fun q => ?_⟩
  let v := r+2^s*q
  change p.agree (j+s) (b+2^j*v)
  unfold AffinePair.agree
  rw [Nat.add_comm j s,iterate_add_apply,iterate_add_apply,
      show p.a*(b+2^j*v)+p.b = p.a*b+p.b+2^j*(p.a*v) by ring,
      show 3^p.g*p.a*(b+2^j*v)+p.d = 3^p.g*p.a*b+p.d+2^j*(3^p.g*p.a*v) by ring,
      hk,hl,← mul_assoc,← mul_assoc,← mul_assoc,← pow_add]
  exact hq q

theorem merge_list (pairs : List AffinePair) (j : ℕ) (b : ℤ) :
    ∃ s : ℕ, j ≤ s ∧ ∃ r : ℤ, r ≡ b [ZMOD 2^j] ∧
      ∀ p ∈ pairs, ∀ q : ℤ, p.agree s (r+2^s*q) := by
  induction pairs generalizing j b with
  | nil => exact ⟨j,le_rfl,b,Int.ModEq.refl _,by simp⟩
  | cons p ps ih =>
    obtain ⟨s,js,r,modr,ok⟩ := ih j b
    obtain ⟨t,z,eq⟩ := extend p s r
    refine ⟨s+t,by omega,r+2^s*z,?_,?_⟩
    · apply Int.ModEq.trans _ modr
      apply Int.modEq_iff_dvd.mpr
      rw [show r-(r+2^s*z) = 2^s*(-z) by ring]
      exact dvd_mul_of_dvd_left (pow_dvd_pow (2:ℤ) js) _
    · intro a ha q
      rw [show r+2^s*z+2^(s+t)*q=r+2^s*(z+2^t*q) by rw [pow_add];ring]
      rcases List.mem_cons.mp ha with rfl|h
      · exact eq q
      · have old := ok a h (z+2^t*q)
        unfold AffinePair.agree at *
        rw [Nat.add_comm s t,iterate_add_apply,iterate_add_apply,old]

end AffineMergerLength
