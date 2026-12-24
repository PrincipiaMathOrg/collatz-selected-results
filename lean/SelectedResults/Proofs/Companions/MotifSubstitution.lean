import SelectedResults.Proofs.Companions.OddBlocks

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Ledger.OddMotifDescent`
-/

namespace CollatzConjecture.OddBlockDescent.Graph.Motif

variable {u v w : List ℕ} {m r t z x y n e : ℕ}

abbrev A (w : List ℕ) : ℕ := 3^w.length
abbrev B (w : List ℕ) : ℕ := 2^w.sum

theorem apos (w : List ℕ) : 0<A w := by unfold A; positivity
theorem bpos (w : List ℕ) : 0<B w := by unfold B; positivity

theorem A_join (u v : List ℕ) : A (u++v)=A u*A v := by
  simp only [A,List.length_append,pow_add]

theorem B_join (u v : List ℕ) : B (u++v)=B u*B v := by
  simp only [B,List.sum_append,pow_add]

theorem offset_join (u v : List ℕ) :
    offset (u++v)=A v*offset u+B u*offset v := by
  induction u with
  | nil => simp [offset,B]
  | cons e u ih =>
    simp only [List.cons_append,offset,List.length_append,pow_add,ih,A,B,List.sum_cons]
    ring

theorem append_iff : RunsWord (u++v) x y ↔ ∃ z, RunsWord u x z ∧ RunsWord v z y := by
  induction u generalizing x with
  | nil =>
    constructor
    · intro h
      exact ⟨x,⟨rfl,h.start⟩,h⟩
    · rintro ⟨_,⟨rfl,_⟩,h⟩
      exact h
  | cons e u ih =>
    constructor
    · rintro ⟨a,b,i,c,h⟩
      obtain ⟨j,d,f⟩ := ih.mp h
      exact ⟨j,⟨a,b,i,c,d⟩,f⟩
    · rintro ⟨j,⟨a,b,i,c,d⟩,f⟩
      exact ⟨a,b,i,c,ih.mpr ⟨j,d,f⟩⟩

theorem good_end (g : RunsWord u x y) : Good u ∧ y%2=1 := by
  induction u generalizing x with
  | nil => exact ⟨by simp [Good],g.2⟩
  | cons e u ih =>
    obtain ⟨a,_,_,_,b⟩ := g
    obtain ⟨c,d⟩ := ih b
    exact ⟨by simpa [Good] using And.intro a c,d⟩

theorem good_join (a : Good u) (b : Good v) : Good (u++v) := by
  intro i l
  rcases List.mem_append.mp l with h|h
  · exact a i h
  exact b i h

theorem unico (a : RunsWord u x y) (b : RunsWord u x z) : y=z :=
  Nat.eq_of_mul_eq_mul_left (bpos u) (a.eqn.trans b.eqn.symm)

def Move (u v : List ℕ) (x y : ℕ) :=
  RunsWord (u++v) x y ∨ RunsWord ((u++v)++u) x y

def Path (u v : List ℕ) (m : ℕ) :=
  ∃ X : ℕ → ℕ, X 0=m ∧ ∀ i, Move u v (X i) (X (i+1))

def Leg (u v : List ℕ) (x r t z : ℕ) :=
  RunsWord (u++v) x t ∧ RunsWord u x r ∧ RunsWord u t z

theorem first_u (a : Move u v x y) : ∃ r, RunsWord u x r := by
  rcases a with h|h
  · obtain ⟨r,p,_⟩ := append_iff.mp h
    exact ⟨r,p⟩
  obtain ⟨t,p,_⟩ := append_iff.mp h
  obtain ⟨r,q,_⟩ := append_iff.mp p
  exact ⟨r,q⟩

theorem legs (a : Move u v x y) (b : Move u v y n) : ∃ r t z, Leg u v x r t z := by
  rcases a with h|h
  · obtain ⟨r,p,_⟩ := append_iff.mp h
    obtain ⟨z,q⟩ := first_u b
    exact ⟨r,y,z,h,p,q⟩
  obtain ⟨t,p,q⟩ := append_iff.mp h
  obtain ⟨r,l,_⟩ := append_iff.mp p
  exact ⟨r,t,y,p,l,q⟩

theorem Leg.parity (a : Leg u v x r t z) : x%2=1 ∧ r%2=1 ∧ z%2=1 :=
  ⟨a.1.start,(good_end a.2.1).2,(good_end a.2.2).2⟩

theorem Leg.difference (a : Leg u v x r t z) :
    B u*z+A u*x=B u*r+A u*t := by
  have b : B u*r=A u*x+offset u := a.2.1.eqn
  have c : B u*z=A u*t+offset u := a.2.2.eqn
  omega

/-- A positive slope for H. It is not an assumption about growth of the blocks. -/
def Slope (u v : List ℕ) :=
  A u*A (u++v) < (B u+A u)*B (u++v)

theorem Leg.slope (a : Leg u v x r t z) (cheap : A u*t < (B u+A u)*x) :
    Slope u v := by
  have b : B (u++v)*t=A (u++v)*x+offset (u++v) := a.1.eqn
  have e (p : ¬ Slope u v) : False := by
    unfold Slope at p
    have k := Nat.mul_le_mul_right x (Nat.le_of_not_lt p)
    have h := Nat.mul_lt_mul_of_pos_left cheap (bpos (u++v))
    have q := Nat.mul_le_mul_left (A u) (show A (u++v)*x ≤ B (u++v)*t by omega)
    nlinarith only [k,h,q]
  exact of_not_not e

def rate (u v : List ℕ) := (B u+A u)*B (u++v)-A u*A (u++v)
def scale (u v : List ℕ) := B u*B (u++v)
def loss (u v : List ℕ) := A u*offset (u++v)

theorem rate_eq (h : Slope u v) :
    rate u v+A u*A (u++v)=(B u+A u)*B (u++v) := Nat.sub_add_cancel h.le

theorem rate_pos (h : Slope u v) : 0 < rate u v := Nat.sub_pos_of_lt h
theorem scale_pos (u v : List ℕ) : 0 < scale u v := Nat.mul_pos (bpos _) (bpos _)

theorem Leg.linear (a : Leg u v x r t z) (h : Slope u v) :
    scale u v*(x+r)+loss u v = rate u v*x+scale u v*z := by
  have b : B (u++v)*t=A (u++v)*x+offset (u++v) := a.1.eqn
  have c := a.difference
  have f := rate_eq h
  unfold scale loss
  linear_combination B (u++v)*c.symm + A u*b.symm + x*f.symm

structure Rule (u v w w' : List ℕ) : Prop where
  mul : A w=A w'
  den : B w=B w'
  const : scale u v*offset w'+loss u v*B w=rate u v*offset w+loss u v*A w

theorem stay (h : Slope u v) : Rule u v (u++v) (u++v) := by
  refine ⟨rfl,rfl,?_⟩
  unfold scale loss
  linear_combination offset (u++v)*(rate_eq h).symm

theorem swap (h : Slope u v) : Rule u v ((u++v)++u) ((v++u)++u) := by
  have e := rate_eq h
  constructor
  · simp only [A_join]
    ring
  · simp only [B_join]
    ring
  unfold scale loss
  simp only [offset_join,A_join,B_join] at e ⊢
  linear_combination (A u*(A v*offset u+B u*offset v)+B u*B v*offset u)*e.symm

theorem propagate_eq {w' : List ℕ} {r' t' z' : ℕ} (h : Slope u v)
    (a : Leg u v x r t z) (b : Leg u v y r' t' z')
    (g : RunsWord w x y) (f : Rule u v w w') :
    B w'*(y+r')+A w' *z=A w'*(x+r)+offset w'+B w'*z' := by
  have l := a.linear h
  have j := b.linear h
  have k : B w*y=A w*x+offset w := g.eqn
  rw [← f.mul,← f.den]
  apply Nat.eq_of_mul_eq_mul_left (scale_pos u v)
  linear_combination B w*j - A w*l + rate u v*k - f.const

def AllTwo (w : List ℕ) := ∀ e ∈ w, e=2

theorem twos_from_one (a : RunsWord w 1 y) : AllTwo w := by
  induction w with
  | nil => simp [AllTwo]
  | cons e w ih =>
    obtain ⟨p,_,i,j,k⟩ := a
    have t := k.start
    have l : e ≤ 2 := by
      by_contra! h
      have g := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ e by omega)
      have r := Nat.le_mul_of_pos_right (2^e) (show 0 < i by omega)
      norm_num at g
      omega
    have he : e=1 ∨ e=2 := by omega
    rcases he with rfl|rfl
    · norm_num at j
      omega
    norm_num at j
    have b : i=1 := by omega
    subst i
    simpa [AllTwo] using ih k

theorem twos_fall (a : RunsWord w x y) (p : AllTwo w) : y≤x := by
  induction w generalizing x with
  | nil => exact a.1.ge
  | cons e w ih =>
    obtain ⟨_,o,i,j,k⟩ := a
    have q : e=2 := p _ (by simp)
    rw [q] at j
    have g := ih k (fun t l => p t (by simp [l]))
    norm_num at j
    omega

/-- If the far endpoint is positive, an integral starting point was positive too.
The signed starting point is written as L-R. -/
theorem backward {L R : ℕ} (h : Good w) (o : 0<y)
    (a : B w*y+A w*R=A w*L+offset w) : R < L := by
  induction w using List.reverseRecOn generalizing y with
  | nil =>
    simp [A,B,offset] at a
    omega
  | append_singleton w e ih =>
    have p : 0<e := h _ (by simp)
    have g : Good w := fun i l => h i (by simp [l])
    rw [B_join,A_join,offset_join] at a
    have u : A [e]=3 := by simp [A]
    have v : B [e]=2^e := by simp [B]
    have j : offset [e]=1 := by simp [offset]
    rw [u,v,j,mul_one] at a
    have t : 1 < 2^e*y := by
      have l := Nat.pow_le_pow_right (by decide : 0<2) (show 1≤e from p)
      have r := Nat.le_mul_of_pos_right (2^e) o
      norm_num at l
      omega
    have f : B w*(2^e*y-1)+3*(A w*R)=3*(A w*L)+3*offset w := by
      suffices B w*(2^e*y-1)+3*(A w*R)+B w = 3*(A w*L)+3*offset w+B w from
        Nat.add_right_cancel this
      rw [show B w*(2^e*y-1)+3*(A w*R)+B w=B w*(2^e*y-1+1)+3*(A w*R) by ring,
        Nat.sub_add_cancel t.le]
      linear_combination a
    have b : 3 ∣ B w*(2^e*y-1) := by omega
    have c : Nat.Coprime 3 (B w) := (by decide : Nat.Coprime 3 2).pow_right _
    obtain ⟨z,l⟩ := c.dvd_of_dvd_mul_left b
    refine ih g (show 0<z by omega) ?_
    rw [l] at f
    apply Nat.eq_of_mul_eq_mul_left (show 0<3 by decide)
    linear_combination f

/-- The equality between the two signed values L-R and M-N, with an exact word. -/
def Arc (u v : List ℕ) (L R M N : ℕ) :=
  ∃ w, Good w ∧ (w=u++v ∨ w=(v++u)++u) ∧
    B w*M+A w*R=A w*L+offset w+B w*N

variable {L R M N : ℕ}

theorem arc {r' t' z' : ℕ} (h : Slope u v)
    (a : Leg u v x r t z) (b : Leg u v y r' t' z') (g : Move u v x y) :
    Arc u v (x+r) z (y+r') z' := by
  have c := (good_end a.1).1
  rcases g with g|g
  · exact ⟨_,c,.inl rfl,propagate_eq h a b g (stay h)⟩
  obtain ⟨j,gu,gv⟩ := append_iff.mp a.1
  have p := (good_end gu).1
  have q := (good_end gv).1
  exact ⟨_,good_join (good_join q p) p,.inr rfl,propagate_eq h a b g (swap h)⟩

theorem Arc.forward (a : Arc u v L R M N) (p : R < L) : N < M := by
  obtain ⟨w,_,_,e⟩ := a
  have k := Nat.mul_lt_mul_of_pos_left p (apos w)
  by_contra! f
  have j := Nat.mul_le_mul_left (B w) f
  omega

theorem Arc.back (a : Arc u v L R M N) (p : N < M) : R < L := by
  obtain ⟨w,g,_,e⟩ := a
  have j := Nat.mul_le_mul_left (B w) p.le
  apply backward g (Nat.sub_pos_of_lt p)
  rw [Nat.mul_sub_left_distrib]
  omega

theorem Arc.move (a : Arc u v L R M N) (p : R < L) (q : (M-N)%2=1)
    (n : u≠[]) (k : ¬AllTwo (u++v)) :
    Ahead (L-R) (M-N) ∧ L-R≠1 := by
  have r := a.forward p
  obtain ⟨w,g,j,e⟩ := a
  have t : RunsWord w (L-R) (M-N) := by
    apply of_eqn g q
    change B w*(M-N)=A w*(L-R)+offset w
    have g₁ := Nat.mul_le_mul_left (B w) r.le
    have g₂ := Nat.mul_le_mul_left (A w) p.le
    rw [Nat.mul_sub_left_distrib,Nat.mul_sub_left_distrib]
    omega
  have f : w≠[] := by rcases j with rfl|rfl <;> simp [n]
  refine ⟨t.moves f,fun l => k ?_⟩
  rw [l] at t
  have b := twos_from_one t
  rcases j with rfl|rfl
  · exact b
  intro i hi
  exact b i (by simp only [List.mem_append] at *; tauto)

variable {X I J Z : ℕ → ℕ}

theorem track (g : ∀ i, Move u v (X i) (X (i+1))) (n : u≠[]) : Track (X 0) X := by
  refine ⟨⟨0,rfl⟩,fun i => ?_⟩
  rcases g i with h|h <;> exact h.moves (by simp [n])

theorem avoid_one (p : Track m X) (a : ∀ i, X i % 2=1) (b : ∀ i, X i≠1) :
    ¬ Reaches m 1 := by
  obtain ⟨t,h,k⟩ := p.clocks
  rintro ⟨j,r⟩
  have q : j ≤ t j := h.id_le j
  have u : collatzStep^[t j-j] 1 = X j := by
    rw [← r,← Function.iterate_add_apply,Nat.sub_add_cancel q,k]
  have h₁ := iterate_one_mem (t j-j)
  have h₂ := a j
  have h₃ := b j
  omega

def fixedState (h : Slope u v) : State :=
  ⟨rate u v,0,loss u v,scale u v,rate_pos h,scale_pos _ _⟩

/-- Boundedness is preserved regardless of the growth rates of the two input motifs. -/
theorem shadow (h : Slope u v) (n : u≠[])
    (g : ∀ i, Move u v (X i) (X (i+1))) (l : ∀ i, Leg u v (X i) (I i) (J i) (Z i))
    (k : X 0<J 0) (p : Z 0<X 0+I 0) :
    ¬ Reaches (X 0+I 0-Z 0) 1 ∧ (HasBound (X 0) ↔ HasBound (X 0+I 0-Z 0)) := by
  have f : ¬ AllTwo (u++v) := fun e => (not_le_of_gt k) (twos_fall (l 0).1 e)
  let Y := fun i => X i+I i-Z i
  have ar (i : ℕ) := arc h (l i) (l (i+1)) (g i)
  have pos (i : ℕ) : Z i<X i+I i := by
    induction i with
    | zero => exact p
    | succ i ih => exact (ar i).forward ih
  have odd (i : ℕ) : Y i%2=1 := by
    obtain ⟨a,b,c⟩ := (l i).parity
    have d := pos i
    unfold Y
    omega
  have step (i : ℕ) : Ahead (Y i) (Y (i+1)) ∧ Y i≠1 :=
    (ar i).move (pos i) (odd _) n f
  have q : Track (Y 0) Y := ⟨⟨0,rfl⟩,fun i => (step i).1⟩
  have a (i : ℕ) : Rel (fixedState h) (X i) (Y i) := by
    have w := (l i).linear h
    have q := Nat.mul_le_mul_left (scale u v) (pos i).le
    simp only [Rel,fixedState,Y,Nat.mul_sub_left_distrib]
    omega
  have small : Small (rate u v+loss u v+scale u v) (fixedState h) := by
    simp only [Small,fixedState]
    omega
  exact ⟨avoid_one q odd (fun i => (step i).2),
    bridge (s:=fun _ => fixedState h) (track g n) q (fun _ => small) a⟩

theorem cheaper (l : Leg u v x r t z) (k : x<t) : r<z := by
  have w := l.difference
  have j := Nat.mul_lt_mul_of_pos_left k (apos u)
  by_contra! f
  have c := Nat.mul_le_mul_left (B u) f
  omega

theorem price (l : Leg u v x r t z) (c : A u*t<(B u+A u)*x) : z<x+r := by
  have w := l.difference
  rw [Nat.add_mul] at c
  by_contra! f
  have a := Nat.mul_le_mul_left (B u) f
  rw [Nat.mul_add] at a
  omega

theorem automatic (h : Slope u v) (n : u≠[])
    (g : ∀ i, Move u v (X i) (X (i+1))) (l : ∀ i, Leg u v (X i) (I i) (J i) (Z i))
    (bad : ¬HasBound (X 0)) : Z 0 < X 0+I 0 := by
  by_contra! p
  have no (i : ℕ) : X i+I i≤Z i := by
    induction i with
    | zero => exact p
    | succ i ih =>
      exact Nat.le_of_not_lt (fun q => (not_lt_of_ge ih)
        ((arc h (l i) (l (i+1)) (g i)).back q))
  apply bad
  apply (track g n).bounded.mpr
  refine ⟨loss u v,fun i => ?_⟩
  have f := (l i).linear h
  have r := Nat.mul_le_mul_left (scale u v) (no i)
  have k := Nat.le_mul_of_pos_left (X i) (rate_pos h)
  omega

/-- B z + A t = (B+A)m is z = m - (A/B)(t-m), cleared of denominators. -/
theorem explicit_motif {u v : List ℕ} {m t : ℕ} (n : u ≠ []) (p : Path u v m)
    (a : RunsWord (u++v) m t) (k : m < t) (c : A u*t < (B u+A u)*m) :
    ∃ z, B u*z + A u*t = (B u+A u)*m ∧ z%2 = 1 ∧
      0 < z ∧ z < m ∧ ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) := by
  obtain ⟨X,rfl,g⟩ := p
  choose I J Z l using fun i => legs (g i) (g (i+1))
  have eq := unico a (l 0).1
  subst t
  have h := (l 0).slope c
  have q := price (l 0) c
  have b := cheaper (l 0) k
  refine ⟨X 0+I 0-Z 0, ?_, ?_, Nat.sub_pos_of_lt q, by omega, shadow h n g l k q⟩
  · have diff := (l 0).difference
    have pos := Nat.mul_le_mul_left (B u) q.le
    rw [Nat.mul_add] at pos
    rw [Nat.mul_sub_left_distrib, Nat.mul_add, Nat.add_mul]
    omega
  · obtain ⟨_,_,_⟩ := (l 0).parity
    omega

/-- The sharp positive entrance test for arbitrary U and V. -/
theorem descent (n : u≠[]) (p : Path u v m) (a : RunsWord (u++v) m t)
    (k : m < t) (c : A u*t < (B u+A u)*m) : Descent m := by
  obtain ⟨z,_,_,result⟩ := explicit_motif n p a k c
  exact ⟨z,result⟩

/-- At an unbounded input only the linear slope and a first upward move are needed. -/
theorem smaller_unbounded (h : Slope u v) (n : u≠[]) (p : Path u v m)
    (a : RunsWord (u++v) m t) (k : m < t) (bad : ¬HasBound m) :
    ∃ z, 0 < z ∧ z < m ∧ ¬HasBound z := by
  obtain ⟨X,rfl,g⟩ := p
  choose I J Z l using fun i => legs (g i) (g (i+1))
  have eq := unico a (l 0).1
  subst t
  have q := automatic h n g l bad
  have b := cheaper (l 0) k
  have d := shadow h n g l k q
  exact ⟨_,Nat.sub_pos_of_lt q,by omega,fun e => bad (d.2.mpr e)⟩

theorem previous_bound (a : Reaches m t) (b : HasBound t) : HasBound m := by
  obtain ⟨j,h⟩ := a
  obtain ⟨B,q⟩ := b
  obtain ⟨i,p,g,l⟩ := exists_periodic_of_bounded q
  apply of_repeat (show i+j<p+(i+j) by omega)
  have t₀ : collatzStep^[i+j] m=collatzStep^[i] t := by rw [Function.iterate_add_apply,h]
  calc
    _ = collatzStep^[i] t := t₀
    _ = collatzStep^[p] (collatzStep^[i] t) := l.symm
    _ = _ := by rw [Function.iterate_add_apply, t₀]

/-- A least unbounded start must leave the language whenever the linear slope is positive. -/
theorem must_exit (h : Slope u v) (n : u≠[])
    (below : ∀ z, 0 < z → z < m → HasBound z) (bad : ¬ HasBound m) : ¬ Path u v m := by
  intro p
  have first : ∃ t, RunsWord (u++v) m t := by
    obtain ⟨X,rfl,g⟩ := p
    obtain ⟨_,t,_,l⟩ := legs (g 0) (g 1)
    exact ⟨t,l.1⟩
  obtain ⟨t,a⟩ := first
  have f := a.moves (by simp [n])
  rcases lt_trichotomy m t with k|k|k
  · obtain ⟨z,b,c,r⟩ := smaller_unbounded h n p a k bad
    exact r (below z b c)
  · obtain ⟨j,b,l⟩ := f
    exact bad (of_repeat b (by simpa using k.trans l.symm))
  have o := (good_end a).2
  exact bad (previous_bound f.reaches (below t (by omega) k))

end CollatzConjecture.OddBlockDescent.Graph.Motif
