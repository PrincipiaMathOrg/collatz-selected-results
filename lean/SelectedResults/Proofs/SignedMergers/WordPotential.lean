import Mathlib
import SelectedResults.Proofs.SignedMergers.AffinePair

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.SymbolicAffineFairBits`
`Collatz.Community.Ledger.SymbolicAffinePotential`
`Collatz.Community.Ledger.SymbolicAffineWait`
`Collatz.Community.Ledger.SymbolicWalkCost`
`Collatz.Community.Ledger.SymbolicJumpSupermartingale`
`Collatz.Community.Ledger.SymbolicWaitCorrector`
`Collatz.Community.Ledger.SymbolicPhysicalPotentialNow`
-/

section
namespace CollatzConjecture.SymbolicAffineFairBits
open Function
open SymbolicAffineMerger (step)
open CollatzConjecture.SymbolicAffineMerger (step_even step_odd odd_pow bezout)
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

abbrev State := ℕ × ℤ

def other (s : State) (x : ℤ) : ℤ := 3^s.1*x+s.2

def bit (b : Bool) : ℤ := if b then 1 else 0

/-- The relative state after one tick, with the lower ternary
exponent first. At exponent zero the odd/even branch swaps arms. -/
def next (s : State) (b : Bool) : State :=
  if s.2%2=0 then
    (s.1, if b then (3*s.2+1-3^s.1)/2 else s.2/2)
  else if b then
    if s.1=0 then (1,(1-3*s.2)/2) else (s.1-1,(s.2-3^(s.1-1))/2)
  else (s.1+1,(3*s.2+1)/2)

def slope (s : State) (b : Bool) : ℤ :=
  if b then (if s.1=0 ∧ s.2%2=1 then 1 else 3) else 1

def offset (s : State) (b : Bool) : ℤ :=
  if b then (if s.1=0 ∧ s.2%2=1 then (1+s.2)/2 else 2) else 0

def rebase (s : State) (b : Bool) (z : ℤ) : ℤ := slope s b*z+offset s b

theorem slope_cases (s : State) (b : Bool) : slope s b=1 ∨ slope s b=3 := by
  cases b
  · exact Or.inl rfl
  · by_cases h : s.1=0 ∧ s.2%2=1 <;> simp [slope,h]

/-- Both actual signed shortcuts realize the oriented relative
transition. The chosen input bit removes exactly one binary digit;
the output base has an odd positive affine multiplier. -/
theorem branch_pair (s : State) (b : Bool) (z : ℤ) :
    let x := 2*z+bit b
    let v := rebase s b z
    let y := other (next s b) v
    (step x=v ∧ step (other s x)=y) ∨
      (step x=y ∧ step (other s x)=v) := by
  rcases s with ⟨q,e⟩
  have hp := odd_pow q
  let A : ℤ := 3^q
  have hA : A%2=1 := hp
  let w := e/2
  let c := (A-1)/2
  have hc : A=2*c+1 := by dsimp [c];omega
  by_cases he : e%2=0
  · have hw : e=2*w := by dsimp [w];omega
    cases b
    · left
      simp only [bit, Bool.false_eq_true, if_false, add_zero, rebase, slope,
        offset, one_mul, other, next, Prod.fst, Prod.snd, he, if_true]
      constructor
      · exact step_even z
      · rw [show (3:ℤ)^q*(2*z)+e=2*((3:ℤ)^q*z+w) by rw [hw];ring,step_even]
    · left
      have hswap : ¬ (q=0 ∧ e%2=1) := by omega
      simp only [bit, if_true, rebase, slope, offset, Prod.fst, Prod.snd, hswap,
        if_false, other, next, he, zero_ne_one, and_false]
      constructor
      · exact step_odd z
      · have hy : (3:ℤ)^q*(2*z+1)+e=2*((3:ℤ)^q*z+c+w)+1 := by
          change A*(2*z+1)+e=_
          rw [show (3:ℤ)^q=A by rfl,hw]
          linear_combination hc
        rw [hy,step_odd]
        have hcarry : (3*e+1-(3:ℤ)^q)/2=3*w-c := by
          change (3*e+1-A)/2=_
          omega
        rw [hcarry]
        change 3*(A*z+c+w)+2=A*(3*z+2)+(3*w-c)
        linear_combination -2*hc
  · have he' : e%2=1 := by omega
    have hw : e=2*w+1 := by dsimp [w];omega
    cases b
    · left
      simp only [bit, Bool.false_eq_true, if_false, add_zero, rebase, slope,
        offset, one_mul, other, next, Prod.fst, Prod.snd, he]
      constructor
      · exact step_even z
      · rw [show (3:ℤ)^q*(2*z)+e=2*((3:ℤ)^q*z+w)+1 by rw [hw];ring,step_odd,
          pow_succ]
        have hcarry : (3*e+1)/2=3*w+2 := by omega
        rw [hcarry]
        ring
    · by_cases hq : q=0
      · right
        subst q
        simp only [bit, if_true, rebase, slope, offset, Prod.fst, Prod.snd,
          he', and_self, one_mul, other, next, he, if_false, pow_zero, pow_one, one_ne_zero]
        have h1 : (1+e)/2=w+1 := by omega
        have h2 : (1-3*e)/2= -3*w-1 := by omega
        rw [h1,h2]
        constructor
        · rw [step_odd];ring
        · rw [show 2*z+1+e=2*(z+w+1) by rw [hw];ring,step_even]
          ring
      · left
        have hswap : ¬ (q=0 ∧ e%2=1) := fun h => hq h.1
        simp only [bit, if_true, rebase, slope, offset, Prod.fst, Prod.snd, hswap,
          if_false, other, next, he, hq]
        constructor
        · exact step_odd z
        · have hq' : q-1+1=q := by omega
          have hpow : (3:ℤ)^q=3*(3:ℤ)^(q-1) := by
            conv_lhs => rw [←hq',pow_succ]
            ring
          let B : ℤ := 3^(q-1)
          have hB : B%2=1 := odd_pow _
          have hd : (e-B)/2=(e-B)/2 := rfl
          let d := (e-B)/2
          have hd' : e=B+2*d := by dsimp [d];omega
          have hy : (3:ℤ)^q*(2*z+1)+e=2*(B*(3*z+2)+d) := by
            rw [hpow,hd']
            change (3*B)*(2*z+1)+(B+2*d)=_
            ring
          rw [hy,step_even]
          rfl

/-- Exact branch trace, depending only on the relative state and a
finite list of oriented base bits. -/
def trace : State → List Bool → State
  | s, [] => s
  | s, b::w => trace (next s b) w

/-- A signed integer belongs to the bit-word cylinder. -/
def follows : State → ℤ → List Bool → Prop
  | _, _, [] => True
  | s, x, b::w => x%2=bit b ∧ follows (next s b) (rebase s b ((x-bit b)/2)) w

/-- The final oriented base, for an input following the word. -/
def terminal : State → ℤ → List Bool → ℤ
  | _, x, [] => x
  | s, x, b::w => terminal (next s b) (rebase s b ((x-bit b)/2)) w

private theorem preimage (a c r : ℤ) (H : ℕ) (ha : a=1 ∨ a=3) :
    ∃ z₀ : ℤ, ∀ z : ℤ,
      (∃ k : ℤ, a*z+c=r+2^H*k) ↔ (∃ k : ℤ, z=z₀+2^H*k) := by
  obtain ⟨u,v,huv⟩ : ∃ u v : ℤ, a*u+2^H*v=1 := by
    rcases ha with h|h
    · exact ⟨1,0,by simp [h]⟩
    · rw [h]; exact bezout H
  refine ⟨(r-c)*u,?_⟩
  intro z
  constructor
  · rintro ⟨k,hk⟩
    refine ⟨k*u+v*z,?_⟩
    calc
      z = z*(a*u+2^H*v) := by rw [huv,mul_one]
      _ = (a*z+c-c)*u+2^H*(v*z) := by ring
      _ = _ := by rw [hk];ring
  · rintro ⟨k,hk⟩
    refine ⟨a*k-(r-c)*v,?_⟩
    rw [hk]
    calc
      _ = (r-c)*(a*u+2^H*v)+c+2^H*(a*k-(r-c)*v) := by ring
      _ = _ := by rw [huv];ring

/-- Every oriented word is exactly one whole residue modulo its
length's power of two. There is no independence assumption on the
two original arms. In particular all length-H words have equal
dyadic mass 2^(-H). -/
theorem word_cylinder (s : State) (w : List Bool) :
    ∃ r : ℤ, ∀ x : ℤ, follows s x w ↔ ∃ z : ℤ, x=r+2^w.length*z := by
  induction w generalizing s with
  | nil =>
    refine ⟨0,?_⟩
    intro x
    simp only [follows,List.length_nil,pow_zero,one_mul,zero_add,true_iff]
    exact ⟨x,rfl⟩
  | cons b w ih =>
    obtain ⟨r,hr⟩ := ih (next s b)
    obtain ⟨z₀,hz₀⟩ := preimage (slope s b) (offset s b) r w.length (slope_cases s b)
    refine ⟨2*z₀+bit b,?_⟩
    intro x
    simp only [follows,List.length_cons,pow_succ]
    rw [hr]
    change (x%2=bit b ∧ (∃ k : ℤ, slope s b*((x-bit b)/2)+offset s b=r+2^w.length*k)) ↔ _
    rw [hz₀]
    have hb : bit b=0 ∨ bit b=1 := by cases b <;> simp [bit]
    constructor
    · rintro ⟨hp,k,hk⟩
      refine ⟨k,?_⟩
      have hx : x=2*((x-bit b)/2)+bit b := by omega
      linear_combination hx+2*hk
    · rintro ⟨k,hk⟩
      have hx : x=2*(z₀+2^w.length*k)+bit b := by rw [hk];ring
      constructor
      · rcases hb with h|h <;> rw [hx,h] <;> omega
      · refine ⟨k,?_⟩
        rw [hx]
        omega

/-- Both genuine signed iterates are the oriented terminal pair,
possibly in reverse order. -/
theorem terminal_pair (s : State) (x : ℤ) (w : List Bool) (h : follows s x w) :
    let v := terminal s x w
    let y := other (trace s w) v
    (step^[w.length] x=v ∧ step^[w.length] (other s x)=y) ∨
      (step^[w.length] x=y ∧ step^[w.length] (other s x)=v) := by
  induction w generalizing s x with
  | nil => left; simp [terminal,trace]
  | cons b w ih =>
    simp only [follows] at h
    have hx : x=2*((x-bit b)/2)+bit b := by omega
    have hb := branch_pair s b ((x-bit b)/2)
    simp only [←hx] at hb
    have ht := ih (next s b) (rebase s b ((x-bit b)/2)) h.2
    simp only [terminal,trace,List.length_cons,iterate_succ_apply]
    rcases hb with ⟨h1,h2⟩|⟨h1,h2⟩ <;> rw [h1,h2]
    · exact ht
    · rcases ht with ⟨h1,h2⟩|⟨h1,h2⟩
      · exact Or.inr ⟨h2,h1⟩
      · exact Or.inl ⟨h2,h1⟩

/-- Every input follows one word at each specified length. -/
theorem word_exists (s : State) (x : ℤ) (H : ℕ) :
    ∃ w : List Bool, w.length=H ∧ follows s x w := by
  induction H generalizing s x with
  | zero => exact ⟨[],rfl,trivial⟩
  | succ H ih =>
    let b : Bool := decide (x%2=1)
    have hb : x%2=bit b := by
      by_cases h : x%2=1
      · simp [b,bit,h]
      · have h0 : x%2=0 := by omega
        simp [b,bit,h,h0]
    obtain ⟨w,hw,hf⟩ := ih (next s b) (rebase s b ((x-bit b)/2))
    exact ⟨b::w,by simp [hw],hb,hf⟩

/-- Distinct words of the same length occupy disjoint residues. -/
theorem word_unique (s : State) (x : ℤ) (v w : List Bool)
    (hlen : v.length=w.length) (hv : follows s x v) (hw : follows s x w) : v=w := by
  induction v generalizing s x w with
  | nil => cases w <;> simp_all
  | cons b v ih =>
    cases w with
    | nil => simp at hlen
    | cons c w =>
      simp only [follows] at hv hw
      have he : bit b=bit c := hv.1.symm.trans hw.1
      have hbc : b=c := by cases b <;> cases c <;> simp_all [bit]
      subst c
      have hlen' : v.length=w.length := by simpa using hlen
      exact congrArg (List.cons b) (ih _ _ _ hlen' hv.2 hw.2)

/-- Along an entire word cylinder the terminal oriented base
changes by a strictly positive integer multiple of the lift. -/
theorem terminal_shift (s : State) (x : ℤ) (w : List Bool) (h : follows s x w) :
    ∃ A : ℤ, 0<A ∧ ∀ z : ℤ,
      follows s (x+2^w.length*z) w ∧
        terminal s (x+2^w.length*z) w=terminal s x w+A*z := by
  induction w generalizing s x with
  | nil => exact ⟨1,by decide,by simp [terminal,follows]⟩
  | cons b w ih =>
    simp only [follows] at h
    obtain ⟨A,hA,hall⟩ := ih (next s b) (rebase s b ((x-bit b)/2)) h.2
    have ha : 0<slope s b := by rcases slope_cases s b with h|h <;> omega
    refine ⟨A*slope s b,mul_pos hA ha,?_⟩
    intro z
    have eq : x+2^(b::w).length*z=x+2*(2^w.length*z) := by
      simp only [List.length_cons,pow_succ];ring
    have p : (x+2*(2^w.length*z))%2=bit b := by omega
    have quotient : (x+2*(2^w.length*z)-bit b)/2=(x-bit b)/2+2^w.length*z := by omega
    have base_eq : rebase s b ((x-bit b)/2+2^w.length*z)=
      rebase s b ((x-bit b)/2)+2^w.length*(slope s b*z) := by
      simp only [rebase];ring
    rw [eq]
    simp only [follows,terminal,quotient,base_eq]
    refine ⟨⟨p,(hall (slope s b*z)).1⟩,?_⟩
    rw [(hall (slope s b*z)).2]
    ring

private theorem pair_eq (s : State) (x : ℤ) (w : List Bool)
    (hf : follows s x w) (hm : step^[w.length] x=step^[w.length] (other s x)) :
    other (trace s w) (terminal s x w)=terminal s x w := by
  rcases terminal_pair s x w hf with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact h2.symm.trans (hm.symm.trans h1)
  · exact h1.symm.trans (hm.trans h2)

/-- Equality at two consecutive lifts of one word cylinder forces
symbolic absorption, not just accidental equality at one input. -/
theorem trace_absorbs (s : State) (x : ℤ) (w : List Bool) (hf : follows s x w)
    (h0 : step^[w.length] x=step^[w.length] (other s x))
    (h1 : step^[w.length] (x+2^w.length)=step^[w.length] (other s (x+2^w.length))) :
    trace s w=(0,0) := by
  obtain ⟨A,hA,hall⟩ := terminal_shift s x w hf
  have hs := hall 1
  simp only [mul_one] at hs
  have eq0 := pair_eq s x w hf h0
  have eq1 := pair_eq s (x+2^w.length) w hs.1 h1
  rw [hs.2] at eq1
  generalize ht : trace s w = r at eq0 eq1 ⊢
  rcases r with ⟨q,e⟩
  simp only [other,Prod.fst,Prod.snd] at eq0 eq1
  have hprod : ((3:ℤ)^q-1)*A=0 := by linear_combination eq1-eq0
  have hp : (3:ℤ)^q=1 := by
    rcases mul_eq_zero.mp hprod with h|h <;> omega
  have hq : q=0 := by
    by_contra h
    cases q with
    | zero => exact h rfl
    | succ q =>
      rw [pow_succ] at hp
      have hpos : 0<(3:ℤ)^q := by positivity
      omega
  subst q
  simp only [pow_zero,one_mul] at eq0
  have he : e=0 := by omega
  subst e
  rfl

end CollatzConjecture.SymbolicAffineFairBits
end

section
namespace CollatzConjecture.SymbolicAffinePotential
open SymbolicAffineFairBits
noncomputable section
set_option maxHeartbeats 5000000

def carry (s : State) : ℝ := (s.2:ℝ)/(3:ℝ)^s.1
def V (s : State) : ℝ := Real.sqrt |carry s|
def alpha : ℝ := 91/128
def beta : ℝ := 157/128
def rho : ℝ := 31/32

theorem V_nonneg (s : State) : 0≤V s := Real.sqrt_nonneg _

private theorem half_cast (e : ℤ) (he : e%2=0) : ((e/2:ℤ):ℝ)=(e:ℝ)/2 := by
  have h : 2*(e/2)=e := by omega
  have h' : (2:ℝ)*((e/2:ℤ):ℝ)=(e:ℝ) := by exact_mod_cast h
  linarith

private theorem sqrt_upper {x r : ℝ} (hx : 0≤x) (hr : 0≤r) (hs : x≤r^2) :
    Real.sqrt x≤r := by
  by_contra! h
  have hh := mul_pos (sub_pos.mpr h) (show 0<Real.sqrt x+r by linarith [Real.sqrt_nonneg x])
  nlinarith [Real.sq_sqrt hx]

private theorem sqrt_sum_bound (x y : ℝ) (hx : 0≤x) (hy : 0≤y) :
    Real.sqrt (x+y)≤Real.sqrt x+Real.sqrt y := by
  apply sqrt_upper (add_nonneg hx hy) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  nlinarith [Real.sq_sqrt hx,Real.sq_sqrt hy,mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

private theorem bound (x a k r : ℝ) (hr : 0≤r) (ha : |a|≤r^2) (hk : |k|≤1) :
    Real.sqrt |a*x+k|≤r*Real.sqrt |x|+1 := by
  have h := abs_add_le (a*x) k
  rw [abs_mul] at h
  have hm := mul_le_mul_of_nonneg_right ha (abs_nonneg x)
  calc
    _ ≤ Real.sqrt (|a| * |x|+|k|) := Real.sqrt_le_sqrt h
    _ ≤ Real.sqrt (|a| * |x|)+Real.sqrt |k| :=
      sqrt_sum_bound _ _ (mul_nonneg (abs_nonneg a) (abs_nonneg x)) (abs_nonneg k)
    _ ≤ _ := by
      rw [Real.sqrt_mul (abs_nonneg a)]
      have h1 := mul_le_mul_of_nonneg_right (sqrt_upper (abs_nonneg a) hr ha) (Real.sqrt_nonneg |x|)
      have h2 := sqrt_upper (abs_nonneg k) (show (0:ℝ)≤1 by norm_num)
        (by simpa using hk)
      linarith

open CollatzConjecture.SymbolicAffineMerger (odd_pow)

/-- Exact normalized carry on simultaneous even ticks. -/
theorem carry_EE (q : ℕ) (e : ℤ) (he : e%2=0) :
    carry (next (q,e) false)=carry (q,e)/2 := by
  simp only [next,Prod.snd,Prod.fst,he,if_true,Bool.false_eq_true,if_false,carry]
  rw [half_cast e he]
  ring

/-- Exact normalized carry on simultaneous odd ticks. -/
theorem carry_OO (q : ℕ) (e : ℤ) (he : e%2=0) :
    carry (next (q,e) true)=(3/2:ℝ)*carry (q,e)+(1/(3:ℝ)^q-1)/2 := by
  have hpar := odd_pow q
  have h : (3*e+1-(3:ℤ)^q)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,if_true,carry]
  rw [half_cast _ h]
  push_cast
  have hp : (3:ℝ)^q≠0 := by positivity
  field_simp
  <;> ring

/-- Exact upward jump from the even base, odd crossed arm. -/
theorem carry_EO (q : ℕ) (e : ℤ) (he : e%2=1) :
    carry (next (q,e) false)=carry (q,e)/2+1/(2*(3:ℝ)^(q+1)) := by
  have h : (3*e+1)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,one_ne_zero,if_false,Bool.false_eq_true,carry]
  rw [half_cast _ h]
  push_cast
  rw [pow_succ]
  have hp : (3:ℝ)^q≠0 := by positivity
  field_simp
  <;> ring

/-- Exact downward jump from the odd base, even crossed arm. -/
theorem carry_OE (q : ℕ) (e : ℤ) (he : e%2=1) :
    carry (next (q+1,e) true)=(3/2:ℝ)*carry (q+1,e)-1/2 := by
  have hpar := odd_pow q
  have h : (e-(3:ℤ)^q)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,one_ne_zero,if_false,if_true,Nat.succ_ne_zero,
    Nat.add_sub_cancel,carry]
  rw [half_cast _ h]
  push_cast
  rw [pow_succ]
  have hp : (3:ℝ)^q≠0 := by positivity
  field_simp
  <;> ring

/-- At exponent zero the odd/even jump swaps the arms. -/
theorem carry_swap (e : ℤ) (he : e%2=1) :
    carry (next (0,e) true)= -carry (0,e)/2+1/6 := by
  have h : (1-3*e)%2=0 := by omega
  simp only [next,Prod.snd,Prod.fst,he,one_ne_zero,if_false,if_true,carry,pow_zero,pow_one,div_one]
  rw [half_cast _ h]
  push_cast
  ring

/-- All even-base choices obey the normalized square-root drift
with the rational upper bound alpha≥sqrt(1/2). -/
theorem even_bit (s : State) : V (next s false)≤alpha*V s+1 := by
  rcases s with ⟨q,e⟩
  unfold V
  by_cases he : e%2=0
  · rw [carry_EE q e he,show carry (q,e)/2=(1/2:ℝ)*carry (q,e)+0 by ring]
    exact bound _ _ _ _ (by norm_num [alpha]) (by norm_num [alpha]) (by norm_num)
  · have ho : e%2=1 := by omega
    rw [carry_EO q e ho,show carry (q,e)/2=(1/2:ℝ)*carry (q,e) by ring]
    apply bound _ _ _ _ (by norm_num [alpha]) (by norm_num [alpha])
    have hp : (1:ℝ)≤3^(q+1) := by exact one_le_pow₀ (by norm_num)
    have hpos : 0<(2:ℝ)*3^(q+1) := by positivity
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ hpos).2
    linarith

/-- The swapped jump has the same alpha bound, not beta. -/
theorem swap_bit (e : ℤ) (he : e%2=1) :
    V (next (0,e) true)≤alpha*V (0,e)+1 := by
  unfold V
  rw [carry_swap e he,show -carry (0,e)/2=(-1/2:ℝ)*carry (0,e) by ring]
  exact bound _ _ _ _ (by norm_num [alpha]) (by norm_num [alpha]) (by norm_num)

theorem odd_bit (s : State) : V (next s true)≤beta*V s+1 := by
  rcases s with ⟨q,e⟩
  by_cases he : e%2=0
  · unfold V
    rw [carry_OO q e he]
    apply bound _ _ _ _ (by norm_num [beta]) (by norm_num [beta])
    have hp : (1:ℝ)≤3^q := one_le_pow₀ (by norm_num)
    have hpos : 0<(3:ℝ)^q := by positivity
    have hlo : 0≤1/(3:ℝ)^q := by positivity
    have hhi : 1/(3:ℝ)^q≤1 := (div_le_iff₀ hpos).2 (by simpa using hp)
    apply abs_le.mpr
    constructor <;> linarith
  · have ho : e%2=1 := by omega
    cases q with
    | zero =>
      have h := swap_bit e ho
      have hm := mul_le_mul_of_nonneg_right (show alpha≤beta by norm_num [alpha,beta])
        (V_nonneg (0,e))
      linarith
    | succ q =>
      unfold V
      rw [carry_OE q e ho,sub_eq_add_neg]
      exact bound _ _ _ _ (by norm_num [beta]) (by norm_num [beta]) (by norm_num)

theorem fair_drift (s : State) : (V (next s false)+V (next s true))/2≤rho*V s+1 := by
  have h0 := even_bit s
  have h1 := odd_bit s
  norm_num [alpha,beta,rho] at *
  linarith

/-- Fair bits at slope one with even offset need no additive
constant. This controls the deterministic wait before departure. -/
theorem zero_even_drift (e : ℤ) (he : e%2=0) :
    (V (next (0,e) false)+V (next (0,e) true))/2≤rho*V (0,e) := by
  unfold V
  rw [carry_EE 0 e he,carry_OO 0 e he]
  norm_num only [pow_zero,div_one,sub_self,zero_div,add_zero]
  rw [show carry (0,e)/2=(1/2:ℝ)*carry (0,e) by ring]
  rw [abs_mul,abs_mul,show |(1/2:ℝ)|=1/2 by norm_num,
    show |(3/2:ℝ)|=3/2 by norm_num,Real.sqrt_mul (by norm_num : (0:ℝ)≤1/2),
    Real.sqrt_mul (by norm_num : (0:ℝ)≤3/2)]
  have h1 : Real.sqrt (1/2:ℝ)≤alpha := sqrt_upper (by norm_num) (by norm_num [alpha]) (by norm_num [alpha])
  have h2 : Real.sqrt (3/2:ℝ)≤beta := sqrt_upper (by norm_num) (by norm_num [beta]) (by norm_num [beta])
  have h3 := mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg |carry (0,e)|)
  have h4 := mul_le_mul_of_nonneg_right h2 (Real.sqrt_nonneg |carry (0,e)|)
  norm_num [alpha,beta,rho] at *
  linarith

/-- Exact normalized finite average over all length-n fair oriented
words, with repeated states counted by their distinct words. -/
def moment : ℕ → State → ℝ
  | 0,s => V s
  | n+1,s => (moment n (next s false)+moment n (next s true))/2

theorem moment_bound (n : ℕ) (s : State) :
    moment n s≤rho^n*V s+32*(1-rho^n) := by
  induction n generalizing s with
  | zero => simp [moment]
  | succ n ih =>
    have hn : 0≤rho^n := by unfold rho;positivity
    have h := mul_le_mul_of_nonneg_left (fair_drift s) hn
    have h0 := ih (next s false)
    have h1 := ih (next s true)
    simp only [moment,pow_succ]
    have hr : 32*rho=31 := by norm_num [rho]
    nlinarith
theorem moment_le_add (n : ℕ) (s : State) : moment n s≤V s+32 := by
  have h := moment_bound n s
  have hn : 0≤rho^n := by unfold rho;positivity
  have hle : rho^n≤1 := pow_le_one₀ (by norm_num [rho]) (by norm_num [rho])
  have hv := mul_le_mul_of_nonneg_right hle (V_nonneg s)
  linarith

end
end CollatzConjecture.SymbolicAffinePotential
end

section
namespace CollatzConjecture.SymbolicAffineWait
open SymbolicAffineFairBits SymbolicAffinePotential
noncomputable section
set_option maxHeartbeats 5000000

def Exact (k : ℕ) (e : ℤ) : Prop :=
  ∃ u : ℤ, u%2=1 ∧ e=2^k*u

def High (k : ℕ) (e : ℤ) : Prop :=
  ∃ u : ℤ, e=2^k*u

private theorem even_eq (q : ℕ) (e x y : ℤ)
    (hx : e=2*x) (hy : 3*e+1-(3:ℤ)^q=2*y) :
    next (q,e) false=(q,x) ∧ next (q,e) true=(q,y) := by
  have he : e%2=0 := by omega
  have h0 : e/2=x := by omega
  have h1 : (3*e+1-(3:ℤ)^q)/2=y := by omega
  simp [next,he,h0,h1]

/-- Below the high threshold both children decrease the exact
valuation, regardless of the sign of the offset. -/
theorem low_split (q k l : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1+l+1)*u) (he : Exact (k+1) e) :
    ∃ x y : ℤ, next (q,e) false=(q,x) ∧ next (q,e) true=(q,y) ∧
      Exact k x ∧ Exact k y := by
  rcases he with ⟨v,hv,he⟩
  let c : ℤ := (2:ℤ)^(l+1)*u
  have hc : c%2=0 := by
    dsimp [c]
    rw [pow_succ]
    have hh : (2:ℤ)^l*2*u=2*((2:ℤ)^l*u) := by ring
    rw [hh]
    omega
  have hf' : (3:ℤ)^q-1=2^(k+1)*c := by
    rw [hf]
    dsimp [c]
    rw [show k+1+l+1=(k+1)+(l+1) by omega,pow_add]
    ring
  let x : ℤ := 2^k*v
  let y : ℤ := 2^k*(3*v-c)
  have hx : e=2*x := by rw [he,pow_succ];dsimp [x];ring
  have hy : 3*e+1-(3:ℤ)^q=2*y := by
    rw [he]
    dsimp [y]
    rw [pow_succ] at hf' ⊢
    linear_combination -hf'
  have hh := even_eq q e x y hx hy
  exact ⟨x,y,hh.1,hh.2,⟨v,hv,rfl⟩,⟨3*v-c,by omega,rfl⟩⟩

/-- At high valuation exactly one bit remains high and the other
has valuation one below the threshold. -/
theorem high_split (q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) (he : High (k+1) e) :
    ∃ x y : ℤ, next (q,e) false=(q,x) ∧ next (q,e) true=(q,y) ∧
      ((High (k+1) x ∧ Exact k y) ∨ (Exact k x ∧ High (k+1) y)) := by
  rcases he with ⟨v,he⟩
  let x : ℤ := 2^k*v
  let y : ℤ := 2^k*(3*v-u)
  have hx : e=2*x := by rw [he,pow_succ];dsimp [x];ring
  have hy : 3*e+1-(3:ℤ)^q=2*y := by
    rw [he]
    dsimp [y]
    rw [pow_succ] at hf ⊢
    linear_combination -hf
  have hh := even_eq q e x y hx hy
  refine ⟨x,y,hh.1,hh.2,?_⟩
  by_cases hv : v%2=0
  · left
    refine ⟨⟨v/2,?_⟩,⟨3*v-u,by omega,rfl⟩⟩
    have h : v=2*(v/2) := by omega
    dsimp [x]
    rw [pow_succ]
    linear_combination (2:ℤ)^k*h
  · right
    have h : (3*v-u)%2=0 := by omega
    refine ⟨⟨v,by omega,rfl⟩,⟨(3*v-u)/2,?_⟩⟩
    have h' : 3*v-u=2*((3*v-u)/2) := by omega
    dsimp [y]
    rw [pow_succ]
    linear_combination (2:ℤ)^k*h'

end
end CollatzConjecture.SymbolicAffineWait
end

section
namespace CollatzConjecture.SymbolicWalkCost
open SymbolicMergerValuation Finset
noncomputable section
set_option maxHeartbeats 5000000

/-- Green supersolution for the simple symmetric exponent walk killed at zero. -/
def green (j q : ℕ) : ℝ := 2 * ((min j q : ℕ) : ℝ)

theorem green_drift (j q : ℕ) :
    green j (q+1) - (green j q + green j (q+2))/2 =
      if j=q+1 then 1 else 0 := by
  rcases lt_trichotomy j (q+1) with h | h | h
  · have h0 : j ≤ q := by omega
    have h1 : j ≤ q+1 := by omega
    have h2 : j ≤ q+2 := by omega
    simp [green,min_eq_left h0,min_eq_left h1,min_eq_left h2,ne_of_lt h] <;> ring
  · subst j
    have h0 : q ≤ q+1 := by omega
    have h1 : q+1 ≤ q+2 := by omega
    simp [green,min_eq_right h0,min_eq_left h1] <;> ring
  · have h0 : q ≤ j := by omega
    have h1 : q+1 ≤ j := by omega
    have h2 : q+2 ≤ j := by omega
    simp [green,min_eq_right h0,min_eq_right h1,min_eq_right h2,ne_of_gt h] <;> ring

def potential (A : ℕ) (cost : ℕ → ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ range (A-1), green (j+1) q * cost (j+1)

theorem potential_drift (A q : ℕ) (cost : ℕ → ℝ) (hq : q+1<A) :
    potential A cost (q+1) -
      (potential A cost q + potential A cost (q+2))/2 = cost (q+1) := by
  have hq' : q ∈ range (A-1) := mem_range.mpr (by omega)
  calc
    _ = ∑ j ∈ range (A-1),
        (green (j+1) (q+1)-(green (j+1) q+green (j+1) (q+2))/2)*cost (j+1) := by
      unfold potential
      rw [←Finset.sum_add_distrib,div_eq_mul_inv,Finset.sum_mul,←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = ∑ j ∈ range (A-1), if j=q then cost (j+1) else 0 := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [green_drift]
      by_cases h : j=q
      · simp [h]
      · have h' : j+1 ≠ q+1 := by omega
        simp [h,h']
    _ = cost (q+1) := by simp [hq']

theorem potential_nonneg (A q : ℕ) (cost : ℕ → ℝ)
    (hc : ∀ j, 0≤cost j) : 0≤potential A cost q := by
  apply Finset.sum_nonneg
  intro j hj
  exact mul_nonneg (by unfold green; positivity) (hc _)

theorem potential_le (A q : ℕ) (cost : ℕ → ℝ) (hc : ∀ j, 0≤cost j) :
    potential A cost q ≤ 2*(q:ℝ) * ∑ j ∈ range (A-1), cost (j+1) := by
  unfold potential
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  apply mul_le_mul_of_nonneg_right _ (hc _)
  unfold green
  have h : ((min (j+1) q:ℕ):ℝ) ≤ (q:ℝ) := by exact_mod_cast min_le_right (j+1) q
  linarith

theorem wait_sum (A : ℕ) : (∑ j ∈ range A, (tau (j+1)+2)) ≤ 4*A+A/2 := by
  have eq : ∀ n : ℕ, (∑ j ∈ range n, (tau (j+1)+2))=budget n+n := by
    intro n
    induction n with
    | zero => simp [budget,floorSum]
    | succ n ih =>
      rw [sum_range_succ,ih]
      have h := budget_step (n+1) (by omega)
      rw [show n+1-1=n by omega] at h
      omega
  rw [eq]
  have h := budget_le A
  omega

def clockCost (j : ℕ) : ℝ := (tau j : ℝ)+2

theorem clockCost_nonneg (j : ℕ) : 0≤clockCost j := by unfold clockCost; positivity

/-- For the physical-tick corrector, the Green sum has linear product
bound in initial exponent and barrier, using the summed valuation budget. -/
theorem valuation_cost (A q : ℕ) :
    potential A clockCost q ≤ 9*(q:ℝ)*(A:ℝ) := by
  have h := potential_le A q clockCost clockCost_nonneg
  have hs := wait_sum (A-1)
  have hs' : (∑ j ∈ range (A-1), clockCost (j+1)) ≤ (9/2:ℝ)*(A:ℝ) := by
    have h0 : (∑ j ∈ range (A-1), clockCost (j+1)) =
        ((∑ j ∈ range (A-1), (tau (j+1)+2) : ℕ) : ℝ) := by
      push_cast <;> rfl
    rw [h0]
    have h1 : 2*(∑ j ∈ range (A-1), (tau (j+1)+2)) ≤ 9*A := by omega
    have h2 : (2:ℝ)*((∑ j ∈ range (A-1), (tau (j+1)+2) : ℕ) : ℝ) ≤ 9*(A:ℝ) := by exact_mod_cast h1
    linarith
  have hh := mul_le_mul_of_nonneg_left hs' (show 0≤2*(q:ℝ) by positivity)
  linarith

theorem valuation_cost_lower (A q : ℕ) (hq : 0<q) (hA : q<A) :
    clockCost q ≤ potential A clockCost q := by
  have hmem : q-1 ∈ range (A-1) := mem_range.mpr (by omega)
  have h := Finset.single_le_sum (f:=fun j => green (j+1) q*clockCost (j+1))
    (fun j hj => mul_nonneg (by unfold green; positivity) (clockCost_nonneg _)) hmem
  have hq' : q-1+1=q := by omega
  rw [hq'] at h
  have hqR : (1:ℝ)≤q := by exact_mod_cast (show 1≤q by omega)
  have hm := mul_le_mul_of_nonneg_right (show (1:ℝ)≤2*(q:ℝ) by linarith) (clockCost_nonneg q)
  rw [show green q q=2*(q:ℝ) by simp [green]] at h
  have hm' : clockCost q ≤ 2*(q:ℝ)*clockCost q := by simpa only [one_mul] using hm
  exact hm'.trans h

end
end CollatzConjecture.SymbolicWalkCost
end

section
namespace CollatzConjecture.SymbolicJumpSupermartingale
noncomputable section
set_option maxHeartbeats 4000000

def a : ℝ := 91/128
def b : ℝ := 157/128
def r : ℝ := 29/32
def D : ℝ := 44
def K : ℝ := 208

/-- One supersolution of the killed weighted walk, capturing both
the returning coefficient and the additive drift budget. -/
def phi (q : ℕ) (v : ℝ) : ℝ := r^q*v+D*K*(1-r^q)

theorem phi_zero (v : ℝ) : phi 0 v=v := by simp [phi]
theorem r_nonneg : 0≤r := by norm_num [r]
theorem r_le_one : r≤1 := by norm_num [r]

theorem phi_nonneg (q : ℕ) {v : ℝ} (hv : 0≤v) : 0≤phi q v := by
  have hr : 0≤r^q := pow_nonneg r_nonneg _
  have hr' : r^q≤1 := pow_le_one₀ r_nonneg r_le_one
  unfold phi
  exact add_nonneg (mul_nonneg hr hv)
    (mul_nonneg (by norm_num [D,K]) (sub_nonneg.mpr hr'))

theorem phi_mono (q : ℕ) {x y : ℝ} (h : x≤y) : phi q x≤phi q y := by
  unfold phi
  have h0 := mul_le_mul_of_nonneg_left h (pow_nonneg r_nonneg q)
  linarith

/-- One fair opposite-parity jump contracts the supersolution in
conditional mean, using only two upper bounds on those means. -/
theorem conditional_drift (q : ℕ) (v u d : ℝ) (hv : 0≤v)
    (hu : u≤a*v+D) (hd : d≤b*v+D) :
    (phi (q+2) u+phi q d)/2≤phi (q+1) v := by
  have hu' := phi_mono (q+2) hu
  have hd' := phi_mono q hd
  calc
    _ ≤ (phi (q+2) (a*v+D)+phi q (b*v+D))/2 := by linarith
    _ = phi (q+1) v-r^q*((r-(a*r^2+b)/2)*v+
        D*(K*(1-r)^2-(1+r^2))/2) := by
      simp only [phi,pow_succ]
      ring
    _ ≤ _ := by
      apply sub_le_self
      apply mul_nonneg (pow_nonneg r_nonneg _)
      apply add_nonneg
      · exact mul_nonneg (by norm_num [r,a,b]) hv
      · norm_num [D,K,r]

end
end CollatzConjecture.SymbolicJumpSupermartingale
end

section
namespace CollatzConjecture.SymbolicWaitCorrector
open SymbolicAffineFairBits SymbolicAffineWait SymbolicMergerValuation
set_option maxHeartbeats 3000000

/-- A bounded valuation classifier including the zero offset:
the value m means divisibility by 2^m, with no finite valuation needed. -/
def truncVal : ℕ → ℤ → ℕ
  | 0, _ => 0
  | m+1,e => if e%2=0 then 1+truncVal m (e/2) else 0

private theorem exact_half (k : ℕ) (e : ℤ) (h : Exact (k+1) e) :
    e%2=0 ∧ Exact k (e/2) := by
  rcases h with ⟨u,hu,he⟩
  have he' : e=2*((2:ℤ)^k*u) := by rw [he,pow_succ]; ring
  refine ⟨by omega,u,hu,?_⟩
  omega

private theorem high_half (k : ℕ) (e : ℤ) (h : High (k+1) e) :
    e%2=0 ∧ High k (e/2) := by
  rcases h with ⟨u,he⟩
  have he' : e=2*((2:ℤ)^k*u) := by rw [he,pow_succ]; ring
  exact ⟨by omega,u,by omega⟩

theorem exact_value (m k : ℕ) (e : ℤ) (hk : k < m) (he : Exact k e) :
    truncVal m e=k := by
  induction m generalizing k e with
  | zero => omega
  | succ m ih =>
    cases k with
    | zero =>
      rcases he with ⟨u,hu,he⟩
      have h : e%2=1 := by simpa [he] using hu
      simp [truncVal,show e%2≠0 by omega]
    | succ k =>
      obtain ⟨he,hhalf⟩ := exact_half k e he
      simp [truncVal,he,ih k (e/2) (by omega) hhalf,Nat.add_comm]

theorem high_value (m : ℕ) (e : ℤ) (he : High m e) : truncVal m e=m := by
  induction m generalizing e with
  | zero => rfl
  | succ m ih =>
    obtain ⟨he,hhalf⟩ := high_half m e he
    simp [truncVal,he,ih (e/2) hhalf,Nat.add_comm]

theorem classify (m : ℕ) (e : ℤ) :
    (truncVal m e < m ∧ Exact (truncVal m e) e) ∨
    (truncVal m e=m ∧ High m e) := by
  induction m generalizing e with
  | zero => exact Or.inr ⟨rfl,e,by simp⟩
  | succ m ih =>
    by_cases he : e%2=0
    · have hdiv : e=2*(e/2) := by omega
      simp only [truncVal,he,if_true]
      rcases ih (e/2) with ⟨hl,u,hu,hh⟩|⟨hm,u,hh⟩
      · left
        refine ⟨by omega,u,hu,?_⟩
        calc
          e=2*(e/2) := hdiv
          _=2*((2:ℤ)^(truncVal m (e/2))*u) := congrArg (fun z : ℤ => 2*z) hh
          _=2^(1+truncVal m (e/2))*u := by rw [pow_add]; norm_num <;> ring
      · right
        refine ⟨by omega,u,?_⟩
        calc
          e=2*(e/2) := hdiv
          _=2*((2:ℤ)^m*u) := by rw [hh]
          _=2^(m+1)*u := by rw [pow_succ]; ring
    · left
      have ho : e%2=1 := by omega
      simp only [truncVal,he,if_false]
      exact ⟨by omega,e,ho,by simp⟩

/-- Expected cost until an odd relative offset at a fixed positive
exponent: exact low valuation or the high geometric-wait cost. -/
def waitCost (m : ℕ) (e : ℤ) : ℕ :=
  if truncVal m e=m then m+1 else truncVal m e

theorem waitCost_le (m : ℕ) (e : ℤ) : waitCost m e ≤ m+1 := by
  unfold waitCost
  rcases classify m e with ⟨h,_⟩|⟨h,_⟩
  · have hn : truncVal m e≠m := by omega
    simp [hn] <;> omega
  · simp [h]

theorem waitCost_exact (m k : ℕ) (e : ℤ) (hk : k < m) (he : Exact k e) :
    waitCost m e=k := by
  have hne : k≠m := by omega
  simp [waitCost,exact_value m k e hk he,hne]

theorem waitCost_high (m : ℕ) (e : ℤ) (he : High m e) :
    waitCost m e=m+1 := by simp [waitCost,high_value m e he]

theorem waitCost_odd (m : ℕ) (e : ℤ) (hm : 0 < m) (he : e%2=1) :
    waitCost m e=0 := waitCost_exact m 0 e hm ⟨e,he,by simp⟩

/-- Exact single-physical-tick cost equation, including high
valuation and the signed offset zero. -/
theorem waitCost_even (q m : ℕ) (u e : ℤ) (hm : 0 < m) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^m*u) (he : e%2=0) :
    2*waitCost m e=2+waitCost m (next (q,e) false).2+
      waitCost m (next (q,e) true).2 := by
  rcases classify m e with ⟨hk,hx⟩|⟨hk,hx⟩
  · generalize hval : truncVal m e=k at hk hx
    cases k with
    | zero =>
      rcases hx with ⟨v,hv,hh⟩
      have ho : e%2=1 := by simpa [hh] using hv
      omega
    | succ k =>
      have hm' : m=k+1+(m-(k+2))+1 := by omega
      have hf' : (3:ℤ)^q-1=2^(k+1+(m-(k+2))+1)*u := by rw [←hm']; exact hf
      obtain ⟨x,y,hx',hy',hex,hey⟩ :=
        low_split q k (m-(k+2)) u e hu hf' hx
      rw [hx',hy',waitCost_exact m (k+1) e hk hx,
        waitCost_exact m k x (by omega) hex,waitCost_exact m k y (by omega) hey]
      omega
  · have hm' : m=m-1+1 := by omega
    have hf' : (3:ℤ)^q-1=2^(m-1+1)*u := by rw [←hm']; exact hf
    have hx' : High (m-1+1) e := by rw [←hm']; exact hx
    obtain ⟨x,y,hx',hy',hh⟩ := high_split q (m-1) u e hu hf' hx'
    rw [hx',hy',waitCost_high m e hx]
    rcases hh with ⟨hh,hlo⟩|⟨hlo,hh⟩
    · rw [←hm'] at hh
      rw [waitCost_high m x hh,waitCost_exact m (m-1) y (by omega) hlo]
      omega
    · rw [←hm'] at hh
      rw [waitCost_high m y hh,waitCost_exact m (m-1) x (by omega) hlo]
      omega

theorem actual_wait_cost (q : ℕ) (e : ℤ) (hq : 0<q) (he : e%2=0) :
    2*waitCost (tau q) e=2+waitCost (tau q) (next (q,e) false).2+
      waitCost (tau q) (next (q,e) true).2 := by
  obtain ⟨u,hu,hf⟩ := ternary_valuation q hq
  have ht : 0<tau q := by unfold tau; split <;> omega
  exact waitCost_even q (tau q) u e ht hu hf he

open SymbolicWalkCost

noncomputable section

/-- Killed physical-tick Green potential. At the upper barrier it
is zero, so the drift there can only be stronger than the uncut
Green sum identity. -/
def F (A : ℕ) (s : State) : ℝ :=
  if 0<s.1 ∧ s.1<A then
    potential A clockCost s.1-((tau s.1:ℝ)+1)+(waitCost (tau s.1) s.2:ℝ)
  else 0

theorem F_le_green (A : ℕ) (s : State) :
    F A s≤potential A clockCost s.1 := by
  unfold F
  split
  · have h : (waitCost (tau s.1) s.2:ℝ)≤(tau s.1:ℝ)+1 := by
      exact_mod_cast waitCost_le (tau s.1) s.2
    linarith
  · exact potential_nonneg A s.1 clockCost clockCost_nonneg

theorem F_nonneg (A : ℕ) (s : State) : 0≤F A s := by
  unfold F
  split
  · rename_i h
    have hg := valuation_cost_lower A s.1 h.1 h.2
    change (tau s.1:ℝ)+2≤potential A clockCost s.1 at hg
    linarith [show 0≤(waitCost (tau s.1) s.2:ℝ) by positivity]
  · exact le_rfl

theorem F_bounds (A : ℕ) (s : State) :
    0≤F A s ∧ F A s≤9*(s.1:ℝ)*(A:ℝ) :=
  ⟨F_nonneg A s,(F_le_green A s).trans (valuation_cost A s.1)⟩

/-- Every physical fair tick is paid while the exponent is interior.
No embedded jump clock or limit of waiting distributions is used. -/
theorem F_drift (A : ℕ) (s : State) (hq : 0<s.1) (hA : s.1<A) :
    1+(F A (next s false)+F A (next s true))/2≤F A s := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  change q<A at hA
  have hi : 0<q ∧ q<A := ⟨hq,hA⟩
  by_cases he : e%2=0
  · have h0 : (next (q,e) false).1=q := by simp [next,he]
    have h1 : (next (q,e) true).1=q := by simp [next,he]
    have hw := actual_wait_cost q e hq he
    have hwR : 2*(waitCost (tau q) e:ℝ)=
        2+(waitCost (tau q) (next (q,e) false).2:ℝ)+
          (waitCost (tau q) (next (q,e) true).2:ℝ) := by exact_mod_cast hw
    unfold F
    rw [h0,h1]
    simp only [Prod.fst,Prod.snd,hq,hA,true_and,ite_true]
    linarith
  · have ho : e%2=1 := by omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ,q=j+1 := ⟨q-1,by omega⟩
    have h0 : (next (j+1,e) false).1=j+2 := by simp [next,he]
    have h1 : (next (j+1,e) true).1=j := by simp [next,he]
    have hs0 := F_le_green A (next (j+1,e) false)
    have hs1 := F_le_green A (next (j+1,e) true)
    rw [h0] at hs0
    rw [h1] at hs1
    have hg := potential_drift A j clockCost hA
    have ht : 0<tau (j+1) := by unfold tau; split <;> omega
    have hz := waitCost_odd (tau (j+1)) e ht ho
    change 1+(F A (next (j+1,e) false)+F A (next (j+1,e) true))/2≤F A (j+1,e)
    rw [show F A (j+1,e)=potential A clockCost (j+1)-((tau (j+1):ℝ)+1) by
      simp [F,hi,hA,hz]]
    change potential A clockCost (j+1)-(potential A clockCost j + potential A clockCost (j+2))/2=(tau (j+1):ℝ)+2 at hg
    linarith

end

end CollatzConjecture.SymbolicWaitCorrector
end

section
namespace CollatzConjecture.SymbolicPhysicalPotentialNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicAffineWait
open SymbolicWaitCorrector SymbolicMergerValuation SymbolicJumpSupermartingale
noncomputable section
set_option maxHeartbeats 5000000

/-- The potential at the odd-offset exit, exact at low valuation
and a uniform envelope at high valuation (including zero). -/
def waitV (m : ℕ) (s : State) : ℝ :=
  if truncVal m s.2 = m then V s + 34 else moment (truncVal m s.2) s

private theorem moment_nonneg (n : ℕ) (s : State) : 0 ≤ moment n s := by
  induction n generalizing s with
  | zero => exact V_nonneg s
  | succ n ih =>
    simp only [moment]
    linarith [ih (next s false),ih (next s true)]

private theorem waitV_bounds (m : ℕ) (s : State) :
    0 ≤ waitV m s ∧ waitV m s ≤ V s + 34 := by
  unfold waitV
  split
  · exact ⟨by linarith [V_nonneg s],le_rfl⟩
  · exact ⟨moment_nonneg _ _,by linarith [moment_le_add (truncVal m s.2) s]⟩

private theorem waitV_exact (m k q : ℕ) (e : ℤ) (hk : k < m)
    (he : Exact k e) : waitV m (q,e) = moment k (q,e) := by
  have hn : k ≠ m := by omega
  simp [waitV,exact_value m k e hk he,hn]

private theorem waitV_high (m q : ℕ) (e : ℤ) (he : High m e) :
    waitV m (q,e) = V (q,e)+34 := by simp [waitV,high_value m e he]

/-- The exact low-wait expectation and high-wait envelope are
superharmonic for a physical even-offset tick. -/
private theorem waitV_even (q k : ℕ) (u e : ℤ) (hu : u%2=1)
    (hf : (3:ℤ)^q-1=2^(k+1)*u) (he : e%2=0) :
    (waitV (k+1) (next (q,e) false)+waitV (k+1) (next (q,e) true))/2
      ≤ waitV (k+1) (q,e) := by
  rcases classify (k+1) e with ⟨hl,hx⟩|⟨hh,hx⟩
  · generalize hv : truncVal (k+1) e=l at hl hx
    cases l with
    | zero =>
      rcases hx with ⟨v,hv',hh⟩
      have ho : e%2=1 := by simpa [hh] using hv'
      omega
    | succ l =>
      have hf' : (3:ℤ)^q-1=2^(l+1+(k-l-1)+1)*u := by
        rw [show l+1+(k-l-1)+1=k+1 by omega]
        exact hf
      obtain ⟨x,y,h0,h1,hex,hey⟩ := low_split q l (k-l-1) u e hu hf' hx
      rw [h0,h1,waitV_exact (k+1) l q x (by omega) hex,
        waitV_exact (k+1) l q y (by omega) hey,
        waitV_exact (k+1) (l+1) q e hl hx]
      simp only [moment,h0,h1,le_refl]
  · obtain ⟨x,y,h0,h1,hxy⟩ := high_split q k u e hu hf hx
    have hd := fair_drift (q,e)
    rw [h0,h1] at hd
    have hv := mul_le_mul_of_nonneg_right (show rho ≤ 1 by norm_num [rho]) (V_nonneg (q,e))
    rw [h0,h1,waitV_high (k+1) q e hx]
    rcases hxy with ⟨hx',hy'⟩|⟨hx',hy'⟩
    · rw [waitV_high (k+1) q x hx',waitV_exact (k+1) k q y (by omega) hy']
      linarith [moment_le_add k (q,y)]
    · rw [waitV_exact (k+1) k q x (by omega) hx',waitV_high (k+1) q y hy']
      linarith [moment_le_add k (q,x)]

def U (s : State) : ℝ := if s.1=0 then V s else waitV (tau s.1) s

theorem U_bounds (s : State) : 0≤U s ∧ U s≤V s+34 := by
  unfold U
  split
  · exact ⟨V_nonneg _,by linarith⟩
  · exact waitV_bounds _ _

theorem U_odd (q : ℕ) (e : ℤ) (he : e%2=1) : U (q,e)=V (q,e) := by
  by_cases hq : q=0
  · simp [U,hq]
  · have ht : 0<tau q := by unfold tau; split <;> omega
    have h := waitV_exact (tau q) 0 q e ht ⟨e,he,by simp⟩
    simpa [U,hq,moment] using h

private theorem U_even_pos (q : ℕ) (e : ℤ) (hq : 0<q) (he : e%2=0) :
    (U (next (q,e) false)+U (next (q,e) true))/2≤U (q,e) := by
  have h0 : (next (q,e) false).1=q := by simp [next,he]
  have h1 : (next (q,e) true).1=q := by simp [next,he]
  have ht : 0<tau q := by unfold tau; split <;> omega
  obtain ⟨u,hu,hf⟩ := ternary_valuation q hq
  have hτ : tau q=tau q-1+1 := by omega
  have hf' : (3:ℤ)^q-1=2^(tau q-1+1)*u := by rw [←hτ]; exact hf
  have hw := waitV_even q (tau q-1) u e hu hf' he
  rw [←hτ] at hw
  unfold U
  rw [h0,h1]
  simpa [show q≠0 by omega] using hw

/-- Corrected physical potential. No returned kernel is used. -/
def S (s : State) : ℝ := phi s.1 (U s)

theorem S_bounds (s : State) : 0≤S s ∧ S s≤V s+9186 := by
  have hu := U_bounds s
  refine ⟨phi_nonneg _ hu.1,?_⟩
  have hp : r^s.1≤1 := pow_le_one₀ r_nonneg r_le_one
  have hn := pow_nonneg r_nonneg s.1
  have h1 := mul_le_mul_of_nonneg_right hp hu.1
  have h2 : D*K*(1-r^s.1)≤9152 := by norm_num [D,K]; linarith
  unfold S phi
  linarith [hu.2]

theorem S_zero (e : ℤ) : S (0,e)=V (0,e) := by simp [S,U,phi_zero]

/-- At a positive exponent the corrected physical potential is
superharmonic through both same-parity waits and actual jumps. -/
theorem S_pos_drift (s : State) (hq : 0<s.1) :
    (S (next s false)+S (next s true))/2 ≤ S s := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  by_cases he : e%2=0
  · have h0 : (next (q,e) false).1=q := by simp [next,he]
    have h1 : (next (q,e) true).1=q := by simp [next,he]
    have hu := U_even_pos q e hq he
    have hp := mul_le_mul_of_nonneg_left hu (pow_nonneg r_nonneg q)
    unfold S phi
    rw [h0,h1]
    change (r^q*U (next (q,e) false)+D*K*(1-r^q)+
      (r^q*U (next (q,e) true)+D*K*(1-r^q)))/2≤
      r^q*U (q,e)+D*K*(1-r^q)
    linarith
  · have ho : e%2=1 := by omega
    obtain ⟨j,rfl⟩ : ∃ j : ℕ,q=j+1 := ⟨q-1,by omega⟩
    have h0 : (next (j+1,e) false).1=j+2 := by simp [next,he]
    have h1 : (next (j+1,e) true).1=j := by simp [next,he]
    have hu := (U_bounds (next (j+1,e) false)).2
    have hd := (U_bounds (next (j+1,e) true)).2
    have hV0 := even_bit (j+1,e)
    have hV1 := odd_bit (j+1,e)
    have hh0 : U (next (j+1,e) false)≤a*V (j+1,e)+D := by
      norm_num [a,D,alpha] at *; linarith
    have hh1 : U (next (j+1,e) true)≤b*V (j+1,e)+D := by
      norm_num [b,D,beta] at *; linarith
    have h := conditional_drift j (V (j+1,e)) _ _ (V_nonneg _) hh0 hh1
    unfold S
    rw [h0,h1,U_odd (j+1) e ho]
    exact h

theorem S_zero_even (e : ℤ) (he : e%2=0) :
    (S (next (0,e) false)+S (next (0,e) true))/2 ≤ rho*S (0,e) := by
  have h0 : (next (0,e) false).1=0 := by simp [next,he]
  have h1 : (next (0,e) true).1=0 := by simp [next,he]
  have p0 : (0,(next (0,e) false).2)=next (0,e) false := Prod.ext h0.symm rfl
  have p1 : (0,(next (0,e) true).2)=next (0,e) true := Prod.ext h1.symm rfl
  rw [←p0,←p1,S_zero,S_zero,S_zero,p0,p1]
  exact zero_even_drift e he

theorem S_zero_odd (e : ℤ) (he : e%2=1) :
    (S (next (0,e) false)+S (next (0,e) true))/2 ≤ (2/3:ℝ)*S (0,e)+890 := by
  have hn : e%2≠0 := by omega
  have h0 : (next (0,e) false).1=1 := by simp [next,hn]
  have h1 : (next (0,e) true).1=1 := by simp [next,hn]
  have hv0 := even_bit (0,e)
  have hv1 := swap_bit e he
  have hu := (U_bounds (next (0,e) false)).2
  have hd := (U_bounds (next (0,e) true)).2
  have hh0 : U (next (0,e) false)≤alpha*V (0,e)+35 := by linarith
  have hh1 : U (next (0,e) true)≤alpha*V (0,e)+35 := by linarith
  have p0 := phi_mono 1 hh0
  have p1 := phi_mono 1 hh1
  rw [S_zero]
  unfold S
  rw [h0,h1]
  norm_num [phi,r,D,K,alpha] at p0 p1 ⊢
  linarith [V_nonneg (0,e)]

/-- Uniform contraction at zero outside the compact return set.
At positive exponent the preceding theorem has no additive drift. -/
theorem S_zero_outside (e : ℤ) (h : 5340<V (0,e)) :
    (S (next (0,e) false)+S (next (0,e) true))/2≤rho*S (0,e) := by
  by_cases he : e%2=0
  · exact S_zero_even e he
  · have ho : e%2=1 := by omega
    have hh := S_zero_odd e ho
    rw [S_zero] at hh ⊢
    norm_num [rho]
    linarith

end
end CollatzConjecture.SymbolicPhysicalPotentialNow
end
