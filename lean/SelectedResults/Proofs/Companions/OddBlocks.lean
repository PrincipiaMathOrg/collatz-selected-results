import SelectedResults.Proofs.Shared.Collatz

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Ledger.OddBlockDescent`
`Collatz.Ledger.OddSubstitution`
-/

section
namespace CollatzConjecture.OddBlockDescent

def Reaches (x y : ℕ) : Prop := ∃ k : ℕ, collatzStep^[k] x = y
def HasBound (x : ℕ) : Prop := ∃ M, ∀ k : ℕ, collatzStep^[k] x ≤ M

end CollatzConjecture.OddBlockDescent
end

section
namespace CollatzConjecture.OddBlockDescent.Graph

variable {x y z x' y' m n : ℕ} {u v : List ℕ}

def Ahead (x y : ℕ) : Prop := ∃ k : ℕ, 0 < k ∧ collatzStep^[k] x = y

theorem Ahead.then_reaches (h : Ahead x y) (g : Reaches y z) : Ahead x z := by
  obtain ⟨k,p,l⟩ := h
  obtain ⟨j,t⟩ := g
  exact ⟨j+k, by omega, by rw [Function.iterate_add_apply,l,t]⟩

theorem Ahead.reaches (h : Ahead x y) : Reaches x y := by
  obtain ⟨k,_,t⟩ := h
  exact ⟨k,t⟩

theorem strip (j x : ℕ) : collatzStep^[j] (2^j*x) = x := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply,pow_succ',mul_assoc]
    simpa only [show collatzStep (2*(2^j*x)) = 2^j*x by simp [collatzStep]] using ih

theorem odd_move (p : x%2=1) (e : 2^n*y=3*x+1) : Ahead x y := by
  refine ⟨n+1, by omega, ?_⟩
  rw [Function.iterate_succ_apply,show collatzStep x = 2^n*y by
    simp [collatzStep,Nat.even_iff,p,e]]
  exact strip _ _

/-- Exact odd trajectory with a prescribed list of halving counts. -/
def RunsWord : List ℕ → ℕ → ℕ → Prop
  | [], x, y => x=y ∧ y%2=1
  | e::w, x, y => 0<e ∧ x%2=1 ∧ ∃ t, 2^e*t=3*x+1 ∧ RunsWord w t y

def Good (u : List ℕ) := ∀ e ∈ u, 0<e

def offset : List ℕ → ℕ
  | [] => 0
  | e::u => 3^u.length + 2^e * offset u

def Eqn (u : List ℕ) (x y : ℕ) : Prop := 2^u.sum*y = 3^u.length*x+offset u

theorem RunsWord.start (a : RunsWord u x y) : x%2=1 := by
  cases u with
  | nil => obtain ⟨rfl,b⟩ := a; exact b
  | cons e u => exact a.2.1

theorem RunsWord.moves (a : RunsWord u x y) (b : u ≠ []) : Ahead x y := by
  induction u generalizing x with
  | nil => exact (b rfl).elim
  | cons e u ih =>
    obtain ⟨_,p,t,h,q⟩ := a
    refine (odd_move p h).then_reaches ?_
    by_cases z : u=[]
    · subst u
      obtain ⟨rfl,_⟩ := q
      exact ⟨0,rfl⟩
    exact (ih q z).reaches

theorem RunsWord.eqn (a : RunsWord u x y) : Eqn u x y := by
  induction u generalizing x with
  | nil =>
    obtain ⟨rfl,_⟩ := a
    simp [Eqn,offset]
  | cons e u ih =>
    obtain ⟨_,_,t,h,q⟩ := a
    have j := ih q
    unfold Eqn at *
    simp only [List.sum_cons,List.length_cons,pow_add,pow_succ,offset]
    calc
      _ = 2^e*(2^u.sum*y) := by ring
      _ = 3^u.length*(2^e*t)+2^e*offset u := by rw [j];ring
      _ = _ := by rw [h];ring

/-- Integrality and oddness at the far end force all the intermediate odd steps. -/
theorem of_eqn (p : Good u) (o : y%2=1) (a : Eqn u x y) : RunsWord u x y := by
  induction u generalizing x with
  | nil =>
    simp [Eqn,offset] at a
    exact ⟨a.symm,o⟩
  | cons e u ih =>
    have l : 0<e := p e (by simp)
    have v : Good u := fun i h => p i (by simp [h])
    simp only [Eqn,List.sum_cons,List.length_cons,pow_add,pow_succ,offset] at a
    have eq : 2^e*(2^u.sum*y) = 3^u.length*(3*x+1)+2^e*offset u := by
      rw [← mul_assoc,a]
      ring
    have m : 2^e ∣ 3^u.length*(3*x+1) := by
      apply (Nat.dvd_add_iff_left (dvd_mul_right (2^e) (offset u))).mpr
      rw [← eq]
      exact dvd_mul_right _ _
    have cp := ((by decide : Nat.Coprime 2 3).pow_left e).pow_right u.length
    obtain ⟨t,h⟩ := cp.dvd_of_dvd_mul_left m
    have ev : 2 ∣ 3*x+1 := by rw [h]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    have s : Eqn u t y := by
      apply Nat.eq_of_mul_eq_mul_left (show 0<2^e by positivity)
      rw [eq,h]; ring
    exact ⟨l,by omega,t,h.symm,ih v s⟩

/-- At the given cut the two odd values obey d*y+c=a*x+b. -/
structure State where
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  pa : 0 < a
  pd : 0 < d

def Rel (s : State) (x y : ℕ) := s.d*y+s.c = s.a*x+s.b
def Small (K : ℕ) (s : State) := s.a≤K ∧ s.b≤K ∧ s.c≤K ∧ s.d≤K

/-- A pair of polynomial identities. Only the two states and the two lists enter. -/
def Check (s t : State) (u v : List ℕ) :=
  let A := 3^u.length
  let B := 2^u.sum
  let C := offset u
  let E := 3^v.length
  let F := 2^v.sum
  let G := offset v
  F*s.d*t.a*A = E*t.d*B*s.a ∧
    F*s.d*(t.a*C+t.b*B)+E*t.d*B*s.c = F*s.d*t.c*B+E*t.d*B*s.b+G*B*s.d*t.d

theorem transfer {s t : State} (r : Rel s x y) (q : Rel t x' y') (e : Check s t u v)
    (p : Good v) (o : y'%2=1) (h : RunsWord u x x') : RunsWord v y y' := by
  apply of_eqn p o
  have b := h.eqn
  obtain ⟨l,f⟩ := e
  unfold Rel at r q
  unfold Eqn at b ⊢
  have sd := s.pd
  have td := t.pd
  apply Nat.eq_of_mul_eq_mul_left (show 0<s.d*t.d*2^u.sum by positivity)
  linear_combination 2^v.sum*s.d*2^u.sum*q + 2^v.sum*s.d*t.a*b -
    3^v.length*t.d*2^u.sum*r + x*l + f

def Track (m : ℕ) (X : ℕ → ℕ) : Prop :=
  Reaches m (X 0) ∧ ∀ i, Ahead (X i) (X (i+1))

variable {X Y : ℕ → ℕ}

theorem Track.clocks (p : Track m X) :
    ∃ t : ℕ → ℕ, StrictMono t ∧ ∀ i, collatzStep^[t i] m = X i := by
  obtain ⟨⟨b,l⟩,h⟩ := p
  choose k j e using h
  let t : ℕ → ℕ := Nat.rec b fun i z => k i+z
  have a (i : ℕ) : t (i+1)=k i+t i := rfl
  refine ⟨t,strictMono_nat_of_lt_succ (fun i => ?_),?_⟩
  · rw [a]
    have := j i
    omega
  intro i
  induction i with
  | zero => exact l
  | succ i ih => rw [a,Function.iterate_add_apply,ih,e i]

theorem Track.avoids_one (p : Track m X) (a : ∀ i, 4 < X i) : ¬ Reaches m 1 := by
  obtain ⟨t,h,k⟩ := p.clocks
  rintro ⟨j,r⟩
  have q : j ≤ t j := h.id_le j
  have u : collatzStep^[t j-j] 1 = X j := by
    rw [← r,← Function.iterate_add_apply,Nat.sub_add_cancel q,k]
  have h₁ := iterate_one_mem (t j-j)
  have h₂ := a j
  omega

theorem of_repeat {i j} (p : i<j) (e : collatzStep^[i] m=collatzStep^[j] m) :
    HasBound m := by
  let f := fun k => collatzStep^[k] m
  refine ⟨(Finset.range j).sup f,?_⟩
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    by_cases h : k<j
    · exact Finset.le_sup (f:=f) (Finset.mem_range.mpr h)
    have l := ih (k-j+i) (by omega)
    rw [Function.iterate_add_apply,e,←Function.iterate_add_apply,Nat.sub_add_cancel (by omega)] at l
    exact l

theorem Track.bounded (p : Track m X) : HasBound m ↔ ∃ B, ∀ i, X i ≤ B := by
  obtain ⟨t,h,k⟩ := p.clocks
  constructor
  · rintro ⟨B,q⟩
    exact ⟨B,fun i => by rw [← k]; exact q _⟩
  rintro ⟨B,q⟩
  let f : ℕ → Fin (B+1) := fun i => ⟨X i,Nat.lt_succ_of_le (q i)⟩
  obtain ⟨i,j,n,e⟩ := Finite.exists_ne_map_eq_of_infinite f
  have u : X i = X j := congrArg Fin.val e
  have v : collatzStep^[t i] m=collatzStep^[t j] m := by rw [k,k,u]
  rcases Nat.lt_or_gt_of_ne n with l|l
  · exact of_repeat (h l) v
  · exact of_repeat (h l) v.symm

theorem bridge {s : ℕ → State} {K : ℕ} (p : Track m X) (q : Track z Y)
    (k : ∀ i, Small K (s i)) (a : ∀ i, Rel (s i) (X i) (Y i)) :
    HasBound m ↔ HasBound z := by
  rw [p.bounded,q.bounded]
  constructor
  · rintro ⟨B,h⟩
    refine ⟨K*B+K,fun i => ?_⟩
    have b := a i
    unfold Rel at b
    have f := Nat.mul_le_mul (k i).1 (h i)
    have t := (k i).2.1
    have w := Nat.le_mul_of_pos_left (Y i) (s i).pd
    omega
  rintro ⟨B,h⟩
  refine ⟨K*B+K,fun i => ?_⟩
  have b := a i
  unfold Rel at b
  have f := Nat.mul_le_mul (k i).2.2.2 (h i)
  have t := (k i).2.2.1
  have w := Nat.le_mul_of_pos_left (X i) (s i).pa
  omega

def Pair (s t : State) (x x' : ℕ) :=
  ∃ u v, u≠[] ∧ v≠[] ∧ RunsWord u x x' ∧ Good v ∧ Check s t u v

theorem propagate {s : ℕ → State} {K : ℕ} (a : Reaches m (X 0)) (b : Reaches z (Y 0))
    (bound : ∀ i, Small K (s i)) (eqs : ∀ i, Rel (s i) (X i) (Y i))
    (o : ∀ i, Y i%2=1) (large : ∀ i, 4 < Y i)
    (g : ∀ i, Pair (s i) (s (i+1)) (X i) (X (i+1))) :
    ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) := by
  have p : Track m X := by
    refine ⟨a,fun i => ?_⟩
    obtain ⟨_,_,h,_,u,_,_⟩ := g i
    exact u.moves h
  have q : Track z Y := by
    refine ⟨b,fun i => ?_⟩
    obtain ⟨_,_,_,h,u,v,k⟩ := g i
    exact (transfer (eqs i) (eqs (i+1)) k v (o _) u).moves h
  exact ⟨q.avoids_one large, bridge p q bound eqs⟩

/-- Move a failure to a smaller start without changing bounded versus unbounded. -/
def Descent (m : ℕ) : Prop :=
  ∃ z, 0 < z ∧ z < m ∧ ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z)

end CollatzConjecture.OddBlockDescent.Graph
end
