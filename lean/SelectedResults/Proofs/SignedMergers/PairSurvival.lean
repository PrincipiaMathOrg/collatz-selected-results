import SelectedResults.Proofs.SignedMergers.AffinePair
import SelectedResults.Proofs.SignedMergers.WordPotential

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.SymbolicCombinedCompactNow`
`Collatz.Community.Ledger.SymbolicSurvivalDirectNow`
`Collatz.Community.Ledger.SymbolicCompactTrialNow`
`Collatz.Community.Ledger.SymbolicMergerTailNow`
-/

section
namespace CollatzConjecture.SymbolicCombinedCompactNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicPhysicalPotentialNow
open SymbolicWaitCorrector
noncomputable section
set_option maxHeartbeats 5000000
open Classical

def compact (s : State) : Prop := s.1=0 ∧ V s≤5340

def G (A : ℕ) (s : State) : ℝ := F A s+(A:ℝ)/16*S s
def J (s : State) : ℝ := (s.1:ℝ)+S s/128

private theorem q_mean (s : State) (hq : 0<s.1) :
    ((next s false).1:ℝ)/2+((next s true).1:ℝ)/2=(s.1:ℝ) := by
  rcases s with ⟨q,e⟩
  change 0<q at hq
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, q=j+1 := ⟨q-1,by omega⟩
  by_cases he : e%2=0 <;> simp [next,he] <;> ring

private theorem q_zero (e : ℤ) (b : Bool) : (next (0,e) b).1≤1 := by
  by_cases he : e%2=0 <;> cases b <;> simp [next,he]

private theorem G_nonneg (A : ℕ) (s : State) : 0≤G A s := by
  unfold G
  exact add_nonneg (F_nonneg _ _) (mul_nonneg (by positivity) (S_bounds s).1)

private theorem J_ge (s : State) : (s.1:ℝ)≤J s := by
  unfold J
  linarith [(S_bounds s).1]

private theorem J_nonneg (s : State) : 0≤J s :=
  (by positivity : 0≤(s.1:ℝ)).trans (J_ge s)

/-- The two direct physical-tick inequalities needed for the compact
barrier. They hold at all states outside compact and below A. -/
theorem drift (A : ℕ) (s : State) (hA : 0<A) (hqA : s.1<A) (hc : ¬compact s) :
    1+(G A (next s false)+G A (next s true))/2≤G A s ∧
    (J (next s false)+J (next s true))/2≤J s := by
  by_cases hz : s.1=0
  · obtain ⟨q,e⟩ := s
    change q=0 at hz
    subst q
    have hV : 5340<V (0,e) := by
      by_contra! h
      exact hc ⟨rfl,h⟩
    have hs := S_zero_outside e hV
    have hS : 5340<S (0,e) := by rwa [S_zero]
    have hcut : (S (next (0,e) false)+S (next (0,e) true))/2≤S (0,e)-5340/32 := by
      norm_num [rho] at hs
      linarith
    have q0 : ((next (0,e) false).1:ℝ)≤1 := by exact_mod_cast q_zero e false
    have q1 : ((next (0,e) true).1:ℝ)≤1 := by exact_mod_cast q_zero e true
    have hF0 := (F_bounds A (next (0,e) false)).2
    have hF1 := (F_bounds A (next (0,e) true)).2
    have h0 := mul_le_mul_of_nonneg_right q0 (show 0≤9*(A:ℝ) by positivity)
    have h1 := mul_le_mul_of_nonneg_right q1 (show 0≤9*(A:ℝ) by positivity)
    have hmeanF : (F A (next (0,e) false)+F A (next (0,e) true))/2≤9*(A:ℝ) := by linarith
    have hmeanS := mul_le_mul_of_nonneg_left hcut (show 0≤(A:ℝ)/16 by positivity)
    have hF : F A (0,e)=0 := by simp [F]
    have ha1 : (1:ℕ)≤A := by omega
    have hAR : (1:ℝ)≤A := by exact_mod_cast ha1
    constructor
    · unfold G
      rw [hF]
      linarith
    · unfold J
      change (((next (0,e) false).1:ℝ)+S (next (0,e) false)/128+
        (((next (0,e) true).1:ℝ)+S (next (0,e) true)/128))/2≤0+S (0,e)/128
      linarith
  · have hpos : 0<s.1 := by omega
    have hF := F_drift A s hpos hqA
    have hS := S_pos_drift s hpos
    have hq := q_mean s hpos
    have hh := mul_le_mul_of_nonneg_left hS (show 0≤(A:ℝ)/16 by positivity)
    constructor
    · unfold G
      linarith
    · unfold J
      linarith

/-- Finite expected capped physical clock for any terminal predicate. -/
def cap (stop : State → Prop) : ℕ → State → ℝ
  | 0,_ => 0
  | n+1,s => if stop s then 0 else 1+(cap stop n (next s false)+cap stop n (next s true))/2

theorem cap_bounds (stop : State → Prop) (n : ℕ) (s : State) :
    0≤cap stop n s ∧ cap stop n s≤(n:ℝ) := by
  induction n generalizing s with
  | zero => simp [cap]
  | succ n ih =>
    simp only [cap,Nat.cast_succ]
    split
    · exact ⟨le_rfl,by positivity⟩
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      constructor <;> linarith [h0.1,h1.1,h0.2,h1.2]

def stopA (A : ℕ) (s : State) : Prop := compact s ∨ A ≤ s.1

abbrev B (A : ℕ) := cap (stopA A)
abbrev D := cap compact

/-- The stopped clock before either compact entry or the upper
barrier is bounded by the physical potential G. -/
theorem B_le (A n : ℕ) (s : State) (hA : 0<A) : B A n s≤G A s := by
  induction n generalizing s with
  | zero => exact G_nonneg A s
  | succ n ih =>
    by_cases h : stopA A s
    · simp [B,cap,h,G_nonneg A s]
    · have hc : ¬compact s := fun hc => h (Or.inl hc)
      have hq : s.1<A := by
        by_contra! hh
        exact h (Or.inr hh)
      have hd := (drift A s hA hq hc).1
      change cap (stopA A) (n+1) s≤_
      simp only [cap,h,if_false]
      linarith [ih (next s false),ih (next s true)]

/-- The finite loss from paths crossing the upper barrier is paid
by nJ/A. This estimate uses the same actual two children. -/
theorem D_compare (A n : ℕ) (s : State) (hA : 0<A) :
    D n s≤B A n s+(n:ℝ)/(A:ℝ)*J s := by
  have hAR : 0<(A:ℝ) := by exact_mod_cast hA
  induction n generalizing s with
  | zero => simp [D,B,cap]
  | succ n ih =>
    by_cases hc : compact s
    · have hstop : stopA A s := Or.inl hc
      simp only [D,B,cap,hc,hstop,if_true,zero_add]
      exact mul_nonneg (by positivity) (J_nonneg s)
    · by_cases hq : A ≤ s.1
      · have hstop : stopA A s := Or.inr hq
        have hJ : (A:ℝ)≤J s := (by exact_mod_cast hq : (A:ℝ)≤(s.1:ℝ)).trans (J_ge s)
        have h := (cap_bounds compact (n+1) s).2
        have hm := mul_le_mul_of_nonneg_left hJ (show 0≤((n+1:ℕ):ℝ)/(A:ℝ) by positivity)
        have hd : ((n+1:ℕ):ℝ)/(A:ℝ)*(A:ℝ)=(n+1:ℕ) := by field_simp
        rw [hd] at hm
        change cap compact (n+1) s≤cap (stopA A) (n+1) s+_
        simp only [cap,hstop,if_true,zero_add]
        change cap compact (n+1) s≤_
        linarith
      · have hstop : ¬stopA A s := by
          intro h
          exact h.elim hc hq
        have hlt : s.1<A := by omega
        have hj := (drift A s hA hlt hc).2
        have hj' := mul_le_mul_of_nonneg_left hj (show 0≤(n:ℝ)/(A:ℝ) by positivity)
        have hj'' : (n:ℝ)/(A:ℝ)*J s≤((n+1:ℕ):ℝ)/(A:ℝ)*J s := by
          apply mul_le_mul_of_nonneg_right _ (J_nonneg s)
          apply div_le_div_of_nonneg_right _ hAR.le
          norm_num
        change cap compact (n+1) s≤cap (stopA A) (n+1) s+_
        simp only [cap,hc,hstop,if_false]
        linarith [ih (next s false),ih (next s true)]

/-- Explicit two-potential upper bound at an arbitrary positive
barrier, for every finite physical tick horizon. -/
theorem compact_cap (A n : ℕ) (s : State) (hA : 0<A) :
    D n s≤(A:ℝ)*(9*(s.1:ℝ)+S s/16)+(n:ℝ)/(A:ℝ)*((s.1:ℝ)+S s/128) := by
  have hB := B_le A n s hA
  have hD := D_compare A n s hA
  have hF := (F_bounds A s).2
  unfold G at hB
  unfold J at hD
  linarith

/-- Choosing a barrier between sqrt(n) and twice sqrt(n) gives the
square-root clock bound with the explicit constants from the two
potentials. -/
theorem compact_cap_sqrt (n : ℕ) (s : State) (hn : 0<n) :
    D n s≤Real.sqrt (n:ℝ)*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186)) := by
  let R : ℝ := Real.sqrt (n:ℝ)
  have hn1 : (1:ℕ)≤n := by omega
  have hNR : (1:ℝ)≤n := by exact_mod_cast hn1
  have hR : 1≤R := by
    dsimp [R]
    have h := Real.sqrt_le_sqrt hNR
    simpa using h
  let A : ℕ := ⌈R⌉₊
  have hRA : R≤(A:ℝ) := Nat.le_ceil R
  have hApos : 0<A := by
    by_contra! hz
    have hAz : A=0 := by omega
    simp [hAz] at hRA
    linarith
  have hAR : 0<(A:ℝ) := by exact_mod_cast hApos
  have hA2 : (A:ℝ)≤2*R := by
    have hh : (A:ℝ)<R+1 := Nat.ceil_lt_add_one (by linarith : 0≤R)
    linarith
  have hS := S_bounds s
  have hRN : R*R=(n:ℝ) := by
    dsimp [R]
    nlinarith [Real.sq_sqrt (show 0≤(n:ℝ) by positivity)]
  have hNRA : (n:ℝ)/(A:ℝ)≤R := by
    apply (div_le_iff₀ hAR).2
    rw [←hRN]
    exact mul_le_mul_of_nonneg_left hRA (by linarith)
  have h1 := mul_le_mul_of_nonneg_right hA2
    (show 0≤9*(s.1:ℝ)+S s/16 by linarith [hS.1,show 0≤(s.1:ℝ) by positivity])
  have h2 := mul_le_mul_of_nonneg_right hNRA
    (show 0≤(s.1:ℝ)+S s/128 by linarith [hS.1,show 0≤(s.1:ℝ) by positivity])
  have h3 := mul_le_mul_of_nonneg_left hS.2 (show 0≤R*(17/128:ℝ) by positivity)
  have h := compact_cap A n s hApos
  change D n s≤R*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186))
  linarith

end
end CollatzConjecture.SymbolicCombinedCompactNow
end

section
namespace CollatzConjecture.SymbolicSurvivalDirectNow
open SymbolicAffineFairBits SymbolicCombinedCompactNow
open Classical
noncomputable section
set_option maxHeartbeats 5000000
def surv (stop : State → Prop) : ℕ → State → ℝ
  | 0,s => if stop s then 0 else 1
  | n+1,s => if stop s then 0 else (surv stop n (next s false)+surv stop n (next s true))/2
theorem surv_bounds (stop : State → Prop) (n : ℕ) (s : State) :
    0 ≤ surv stop n s ∧ surv stop n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [surv]; split <;> norm_num
  | succ n ih =>
    simp only [surv]
    split
    · norm_num
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      constructor <;> linarith [h0.1,h0.2,h1.1,h1.2]
theorem surv_le_cap (stop : State → Prop) (n : ℕ) (s : State) :
    (n:ℝ)*surv stop n s ≤ cap stop n s := by
  induction n generalizing s with
  | zero => simp [cap]
  | succ n ih =>
    by_cases hs : stop s
    · simp [surv,cap,hs]
    · have h0 := ih (next s false)
      have h1 := ih (next s true)
      have h2 := (surv_bounds stop n (next s false)).2
      have h3 := (surv_bounds stop n (next s true)).2
      simp only [surv,cap,hs,if_false,Nat.cast_succ]
      linarith
theorem surv_antitone_stop (a b : State → Prop) (hn : ∀ s, a s → b s) (n : ℕ) (s : State) :
    surv b n s ≤ surv a n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : b s
    · simp only [surv,h,if_true]; exact (surv_bounds a 0 s).1
    · simp [surv,h,show ¬a s from fun ha => h (hn s ha)]
  | succ n ih =>
    by_cases h : b s
    · change (if b s then 0 else _) ≤ _
      rw [ite_eq_left h]
      exact (surv_bounds a (n+1) s).1
    · have ha : ¬a s := fun ha => h (hn s ha)
      simp only [surv,h,ha,if_false]
      linarith [ih (next s false),ih (next s true)]
def firstZero (s : State) : Prop := s.1=0
def absorb (s : State) : Prop := s=(0,0)
def L (n : ℕ) (x : ℝ) : ℝ := x/Real.sqrt (x^2+3*(n:ℝ)+1)
private theorem pos_rad (n : ℕ) (x : ℝ) : 0<x^2+3*(n:ℝ)+1 := by positivity
private theorem L_time (n : ℕ) (x : ℝ) (hx : 0 ≤ x) : L (n+1) x ≤ L n x := by
  unfold L
  apply div_le_div_of_nonneg_left hx (Real.sqrt_pos.2 (pos_rad n x))
  apply Real.sqrt_le_sqrt
  push_cast
  linarith
private theorem L_zero_le_one (x : ℝ) (hx : 0 ≤ x) : L 0 x ≤ 1 := by
  unfold L
  have hpos := pos_rad 0 x
  apply (div_le_iff₀ (Real.sqrt_pos.2 hpos)).2
  rw [one_mul]
  by_contra! hh
  have h := mul_pos (sub_pos.mpr hh) (show 0<x+Real.sqrt (x^2+3*((0:ℕ):ℝ)+1) by positivity)
  nlinarith [Real.sq_sqrt hpos.le]
private theorem tangent (X B : ℝ) (hX : 0<X) (hB : 0<B) :
    (3*B-X)/(2*B*Real.sqrt B) ≤ 1/Real.sqrt X := by
  have hx := Real.sq_sqrt hX.le
  have hb := Real.sq_sqrt hB.le
  apply (div_le_div_iff₀ (by positivity : 0<2*B*Real.sqrt B) (Real.sqrt_pos.2 hX)).2
  have h := mul_nonneg (sq_nonneg (Real.sqrt X-Real.sqrt B))
    (show 0 ≤ Real.sqrt X+2*Real.sqrt B by positivity)
  have he : (Real.sqrt X-Real.sqrt B)^2*(Real.sqrt X+2*Real.sqrt B)=
      X*Real.sqrt X-3*B*Real.sqrt X+2*B*Real.sqrt B := by
    linear_combination Real.sqrt X * hx + (2 * Real.sqrt B - 3 * Real.sqrt X) * hb
  rw [he] at h
  linarith
theorem L_jump (n : ℕ) (x : ℝ) (hx : 1 ≤ x) :
    L (n+1) x ≤ (L n (x-1)+L n (x+1))/2 := by
  let X0 := (x-1)^2+3*(n:ℝ)+1
  let X1 := (x+1)^2+3*(n:ℝ)+1
  let B := x^2+3*((n+1:ℕ):ℝ)+1
  have hB : 0<B := pos_rad (n+1) x
  have h0 : 0<X0 := pos_rad n (x-1)
  have h1 : 0<X1 := pos_rad n (x+1)
  have hB' : (x-1)*(3*B-X0)+(x+1)*(3*B-X1)=4*x*B := by
    dsimp [B,X0,X1]
    push_cast
    ring
  have t0 := mul_le_mul_of_nonneg_left (tangent X0 B h0 hB) (show 0 ≤ x-1 by linarith)
  have t1 := mul_le_mul_of_nonneg_left (tangent X1 B h1 hB) (show 0 ≤ x+1 by linarith)
  have he : (x-1)*((3*B-X0)/(2*B*Real.sqrt B))+
      (x+1)*((3*B-X1)/(2*B*Real.sqrt B))=2*(x/Real.sqrt B) := by
    rw [←mul_div_assoc,←mul_div_assoc,←add_div,hB']
    have hn : Real.sqrt B≠0 := ne_of_gt (Real.sqrt_pos.2 hB)
    field_simp [ne_of_gt hB,hn]
    <;> ring
  change x/Real.sqrt B ≤ ((x-1)/Real.sqrt X0+(x+1)/Real.sqrt X1)/2
  rw [mul_one_div] at t0 t1
  linarith
theorem first_zero_lower (n : ℕ) (s : State) :
    L n (s.1:ℝ) ≤ surv firstZero n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : s.1=0
    · simp [L,surv,firstZero,h]
    · simpa [surv,firstZero,h] using L_zero_le_one (s.1:ℝ) (by positivity)
  | succ n ih =>
    rcases s with ⟨q,e⟩
    by_cases hq : q=0
    · simp [L,surv,firstZero,hq]
    · have hqpos : 1 ≤ q := by omega
      have hqR : (1:ℝ) ≤ q := by exact_mod_cast hqpos
      have h0 := ih (next (q,e) false)
      have h1 := ih (next (q,e) true)
      have hn : ¬firstZero (q,e) := hq
      simp only [surv,hn,if_false]
      by_cases he : e%2=0
      · have hq0 : (next (q,e) false).1=q := by simp [next,he]
        have hq1 : (next (q,e) true).1=q := by simp [next,he]
        rw [hq0] at h0
        rw [hq1] at h1
        have ht := L_time n (q:ℝ) (by positivity)
        linarith
      · have hq0 : (next (q,e) false).1=q+1 := by simp [next,he,hq]
        have hq1 : (next (q,e) true).1=q-1 := by simp [next,he,hq]
        rw [hq0,Nat.cast_add,Nat.cast_one] at h0
        rw [hq1,Nat.cast_sub hqpos,Nat.cast_one] at h1
        have ht := L_jump n (q:ℝ) hqR
        linarith
theorem absorbed_lower_positive_gap (n : ℕ) (s : State) :
    L n (s.1:ℝ) ≤ surv absorb n s := by
  apply (first_zero_lower n s).trans
  apply surv_antitone_stop absorb firstZero
  intro t ht
  have h : t=(0,0) := ht
  simp [firstZero,h]
private theorem denom_pos (n : ℕ) : 0<3*(n:ℝ)+2 := by positivity
private theorem lower_time (n : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    c/Real.sqrt (3*((n+1:ℕ):ℝ)+2) ≤ c/Real.sqrt (3*(n:ℝ)+2) := by
  apply div_le_div_of_nonneg_left hc (Real.sqrt_pos.2 (denom_pos n))
  apply Real.sqrt_le_sqrt
  push_cast
  linarith
private theorem lower_base (c : ℝ) (hc : c ≤ 1) : c/Real.sqrt (3*((0:ℕ):ℝ)+2) ≤ 1 := by
  have h := Real.sqrt_le_sqrt (show (1:ℝ) ≤ 3*((0:ℕ):ℝ)+2 by norm_num)
  apply (div_le_iff₀ (Real.sqrt_pos.2 (denom_pos 0))).2
  norm_num only [Real.sqrt_one,one_mul] at h ⊢
  linarith
private theorem branch_lower (e : ℤ) (he : e≠0) (H : ℕ) :
    surv absorb H (next (0,e) false)/2 ≤ surv absorb (H+1) (0,e) := by
  have h : ¬absorb (0,e) := by simp [absorb,he]
  simp only [surv,h,if_false]
  linarith [(surv_bounds absorb H (next (0,e) true)).1]
theorem zero_gap_lower_aux (n : ℕ) (e : ℤ) (he : e≠0) (hn : e.natAbs=n) :
    ∃ c : ℝ, 0<c ∧ c ≤ 1 ∧ ∀ H : ℕ, c/Real.sqrt (3*(H:ℝ)+2) ≤ surv absorb H (0,e) := by
  induction n using Nat.strong_induction_on generalizing e with
  | ind n ih =>
    have hab : ¬absorb (0,e) := by simp [absorb,he]
    by_cases hev : e%2=0
    · have heq : e=2*(e/2) := by omega
      have hne : e/2≠0 := by intro hz; apply he; rw [heq,hz,mul_zero]
      have hsplit : e.natAbs=2*(e/2).natAbs := by
        conv_lhs => rw [heq]
        simp [Int.natAbs_mul]
      have hpos : 0<(e/2).natAbs := by
        by_contra! hh
        have hz : (e/2).natAbs=0 := by omega
        exact hne (by simpa using hz)
      have hlt : (e/2).natAbs<n := by omega
      obtain ⟨c,hc,hc1,hall⟩ := ih (e/2).natAbs hlt (e/2) hne rfl
      refine ⟨c/2,by linarith,by linarith,?_⟩
      intro H
      cases H with
      | zero => simpa [surv,hab] using lower_base (c/2) (by linarith)
      | succ H =>
        have hx : next (0,e) false=(0,e/2) := by simp [next,hev]
        calc
          _ ≤ (c/2)/Real.sqrt (3*(H:ℝ)+2) := lower_time H _ (by linarith)
          _ = (c/Real.sqrt (3*(H:ℝ)+2))/2 := by ring
          _ ≤ surv absorb H (next (0,e) false)/2 := by rw [hx]; linarith [hall H]
          _ ≤ _ := branch_lower e he H
    · refine ⟨1/2,by norm_num,by norm_num,?_⟩
      intro H
      cases H with
      | zero => simpa [surv,hab] using lower_base (1/2) (by norm_num)
      | succ H =>
        have hq : (next (0,e) false).1 = 1 := by simp [next,hev]
        have h := absorbed_lower_positive_gap H (next (0,e) false)
        rw [hq] at h
        have hL : L H (1:ℝ)=1/Real.sqrt (3*(H:ℝ)+2) := by
          unfold L
          congr 1
          ring
        simp only [Nat.cast_one] at h
        rw [hL] at h
        calc
          _ ≤ (1/2:ℝ)/Real.sqrt (3*(H:ℝ)+2) := lower_time H _ (by norm_num)
          _ = (1/Real.sqrt (3*(H:ℝ)+2))/2 := by ring
          _ ≤ surv absorb H (next (0,e) false)/2 := by linarith
          _ ≤ _ := branch_lower e he H
theorem zero_gap_lower (e : ℤ) (he : e≠0) :
    ∃ c : ℝ, 0<c ∧ c ≤ 1 ∧ ∀ H : ℕ, c/Real.sqrt (3*(H:ℝ)+2) ≤ surv absorb H (0,e) :=
  zero_gap_lower_aux e.natAbs e he rfl

end
end CollatzConjecture.SymbolicSurvivalDirectNow
end

section
namespace CollatzConjecture.SymbolicCompactTrialNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicCombinedCompactNow
open SymbolicMergerClocks (cleanup_bits)
open Classical
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 4000

def absorbed (s : State) : Prop := s=(0,0)
abbrev MCap := cap absorbed

private theorem absorbed_compact (s : State) (h : absorbed s) : compact s := by
  have hs : s=(0,0) := h
  subst s
  norm_num [compact,V,carry]

private theorem zero_trace (w : List Bool) : trace (0,0) w=(0,0) := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    have h : next (0,0) b=(0,0) := by cases b <;> norm_num [next]
    simpa only [trace,h] using ih

private theorem trace_app (s : State) (u v : List Bool) :
    trace s (u++v)=trace (trace s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons b u ih => exact ih (next s b)

theorem successful_trial (s : State) (hc : compact s) :
    ∃ w : List Bool, w.length=127 ∧ trace s w=(0,0) := by
  rcases s with ⟨q,e⟩
  rcases hc with ⟨hq,hV⟩
  change q=0 at hq
  subst q
  have hv : Real.sqrt |(e:ℝ)|≤5340 := by simpa [V,carry] using hV
  have hx : |(e:ℝ)|≤5340^2 := by
    have h := mul_nonneg (sub_nonneg.mpr hv) (show 0≤5340+Real.sqrt |(e:ℝ)| by positivity)
    nlinarith [Real.sq_sqrt (abs_nonneg (e:ℝ))]
  have ha : (e.natAbs:ℝ)=|(e:ℝ)| := by
    cases e with
    | ofNat n => simp
    | negSucc n =>
      simp
      rw [abs_of_nonpos (show (-1:ℝ) + -(n:ℝ)≤0 by linarith [show 0≤(n:ℝ) by positivity])]
      ring
  have hb : (e.natAbs:ℝ)<(2:ℝ)^25 := by rw [ha]; norm_num at hx ⊢; linarith
  have he : e.natAbs<2^25 := by exact_mod_cast hb
  obtain ⟨l,hl,hle⟩ := cleanup_bits e 25 he
  rcases hl with ⟨r,hr⟩
  obtain ⟨w,hw,hf⟩ := word_exists (0,e) r l
  have h₀ := hr 0
  have h₁ := hr 1
  have habs : trace (0,e) w=(0,0) := by
    apply trace_absorbs (0,e) r w hf
    · simpa [hw,other] using h₀
    · simpa [hw,other] using h₁
  refine ⟨w++List.replicate (127-l) false,?_,?_⟩
  · simp only [List.length_append,List.length_replicate,hw]
    omega
  · rw [trace_app,habs,zero_trace]

private theorem q_step (s : State) (b : Bool) :
    (next s b).1 ≤ s.1+1 := by
  rcases s with ⟨q,e⟩
  by_cases he : e%2=0
  · cases b <;> simp [next,he]
  · by_cases hq : q=0 <;> cases b <;> simp [next,he,hq] <;> omega

private theorem V_step (s : State) (b : Bool) : V (next s b)+1≤2*(V s+1) := by
  cases b
  · have h := even_bit s
    norm_num [alpha] at h
    linarith [V_nonneg s]
  · have h := odd_bit s
    norm_num [beta] at h
    linarith [V_nonneg s]

theorem trial_growth (s : State) (w : List Bool) :
    (trace s w).1 ≤ s.1+w.length ∧ V (trace s w)+1≤2^w.length*(V s+1) := by
  induction w generalizing s with
  | nil => simp [trace]
  | cons b w ih =>
    have h := ih (next s b)
    have hq := q_step s b
    have hv := mul_le_mul_of_nonneg_left (V_step s b) (show 0≤(2:ℝ)^w.length by positivity)
    simp only [trace,List.length_cons,pow_succ]
    constructor
    · omega
    · linarith [h.2,hv]

private theorem cap_step_le (stop : State → Prop) (n : ℕ) (s : State) :
    cap stop (n+1) s≤1+(cap stop n (next s false)+cap stop n (next s true))/2 := by
  by_cases hs : stop s
  · simp only [cap,hs,if_true]
    linarith [(cap_bounds stop n (next s false)).1,(cap_bounds stop n (next s true)).1]
  · simp [cap,hs]

/-- A finite complete word tree with all leaf costs bounded by X
has cap at most its depth plus X. -/
private theorem tree_bound (stop : State → Prop) (n m : ℕ) (s : State) (X : ℝ)
    (hall : ∀ w : List Bool, w.length=n → cap stop m (trace s w)≤X) :
    cap stop (m+n) s≤(n:ℝ)+X := by
  induction n generalizing s with
  | zero => simpa [trace] using hall [] rfl
  | succ n ih =>
    have h0 := ih (next s false) (fun w hw => hall (false::w) (by simp [hw]))
    have h1 := ih (next s true) (fun w hw => hall (true::w) (by simp [hw]))
    have h := cap_step_le stop (m+n) s
    rw [Nat.add_succ]
    push_cast
    linarith

/-- One designated zero leaf saves its exact fair word mass, without
any infinite stopping-time or independence assumption. -/
private theorem tree_discount (stop : State → Prop) (n m : ℕ) (s : State) (X : ℝ)
    (hall : ∀ w : List Bool, w.length=n → cap stop m (trace s w)≤X)
    (v : List Bool) (hv : v.length=n) (hz : cap stop m (trace s v)=0) :
    cap stop (m+n) s≤(n:ℝ)+(1-(1/2:ℝ)^n)*X := by
  induction n generalizing s v with
  | zero =>
    have h : v=[] := List.length_eq_zero_iff.mp hv
    subst v
    simp [trace] at hz
    simpa using hz.le
  | succ n ih =>
    cases v with
    | nil => simp at hv
    | cons b v =>
      have hv' : v.length=n := by simpa using hv
      let P := (1/2:ℝ)^n
      have h0 : ∀ w : List Bool, w.length=n → cap stop m (trace (next s false) w)≤X :=
        fun w hw => hall (false::w) (by simp [hw])
      have h1 : ∀ w : List Bool, w.length=n → cap stop m (trace (next s true) w)≤X :=
        fun w hw => hall (true::w) (by simp [hw])
      have h := cap_step_le stop (m+n) s
      rw [Nat.add_succ,pow_succ]
      push_cast
      cases b
      · have hd := ih (next s false) h0 v hv' hz
        have hb := tree_bound stop n m (next s true) X h1
        linarith
      · have hd := ih (next s true) h1 v hv' hz
        have hb := tree_bound stop n m (next s false) X h0
        linarith

def K : ℝ := 19*127+(17/128:ℝ)*(2^127*5341+9186)
def p : ℝ := (1/2)^127

private theorem K_nonneg : 0≤K := by norm_num [K]
private theorem p_pos : 0<p := by norm_num [p]
private theorem p_le_one : p≤1 := by norm_num [p]

/-- Finite strong clock induction, avoiding any supremum over states
or integrability assumptions. M is a fixed allowance for H. -/
theorem strong_cap (H : ℕ) (hH : 0<H) (h : ℕ) (hh : h≤H) (s : State) :
    MCap h s≤D h s+(127+K)*Real.sqrt (H:ℝ)/p := by
  let R := Real.sqrt (H:ℝ)
  let M := (127+K)*R/p
  change MCap h s≤D h s+M
  have hR : 1≤R := by
    have h1 : (1:ℝ)≤H := by exact_mod_cast (show 1≤H by omega)
    simpa [R] using Real.sqrt_le_sqrt h1
  have hM0 : 0≤M := div_nonneg (mul_nonneg (by linarith [K_nonneg]) (by linarith)) p_pos.le
  have hMR : p*M=(127+K)*R := by dsimp [M]; field_simp [ne_of_gt p_pos]
  have hM127 : 127≤M := by
    have hp := mul_le_mul_of_nonneg_right p_le_one hM0
    have hr := mul_le_mul_of_nonneg_left hR (show 0≤127+K by linarith [K_nonneg])
    linarith [K_nonneg]
  induction h using Nat.strong_induction_on generalizing s with
  | ind h ih =>
    cases h with
    | zero => simpa [MCap,D,cap] using hM0
    | succ h =>
      by_cases hc : compact s
      · have hD : D (h+1) s=0 := by simp [D,cap,hc]
        rw [hD,zero_add]
        by_cases hs : h+1<127
        · have hc' := (cap_bounds absorbed (h+1) s).2
          have hlt : ((h+1:ℕ):ℝ)≤127 := by exact_mod_cast (show h+1≤127 by omega)
          linarith
        · let m : ℕ := h+1-127
          have hm : m+127=h+1 := by dsimp [m]; omega
          have hmlt : m<h+1 := by dsimp [m]; omega
          have hmH : m≤H := by omega
          have hall : ∀ w : List Bool, w.length=127 → MCap m (trace s w)≤K*R+M := by
            intro w hw
            have hih := ih m hmlt hmH (trace s w)
            have hg := trial_growth s w
            have hq : (trace s w).1 ≤ 127 := by rw [hw,hc.1] at hg; omega
            have hqR : ((trace s w).1:ℝ)≤127 := by exact_mod_cast hq
            have hV := mul_le_mul_of_nonneg_left (show V s+1≤5341 by linarith [hc.2])
              (show 0≤(2:ℝ)^127 by positivity)
            have hv : V (trace s w)≤(2:ℝ)^127*5341 := by rw [hw] at hg; linarith [hg.2]
            have hb : D m (trace s w)≤K*R := by
              by_cases hm0 : m=0
              · simpa [hm0,D,cap] using (mul_nonneg K_nonneg (show 0≤R by linarith))
              · have hdm := compact_cap_sqrt m (trace s w) (by omega)
                have hsqrt : Real.sqrt (m:ℝ)≤R := by
                  apply Real.sqrt_le_sqrt
                  exact_mod_cast hmH
                have hcoef : 19*((trace s w).1:ℝ)+(17/128:ℝ)*(V (trace s w)+9186)≤K := by
                  unfold K
                  linarith
                have hc0 : 0≤19*((trace s w).1:ℝ)+(17/128:ℝ)*(V (trace s w)+9186) := by linarith [V_nonneg (trace s w),show 0≤((trace s w).1:ℝ) by positivity]
                have h1 := mul_le_mul_of_nonneg_right hsqrt hc0
                have h2 := mul_le_mul_of_nonneg_left hcoef (show 0≤R by linarith)
                calc
                  _ ≤ _ := hdm
                  _ ≤ _ := h1
                  _ ≤ K*R := by linarith
            linarith
          obtain ⟨w,hw,hz⟩ := successful_trial s hc
          have hzero : MCap m (trace s w)=0 := by
            rw [hz]
            cases m <;> simp [MCap,cap,absorbed]
          have hd := tree_discount absorbed 127 m s (K*R+M) hall w hw hzero
          rw [hm] at hd
          change MCap (h+1) s≤_ at hd
          have hd' : MCap (h+1) s≤127+(1-p)*(K*R+M) := by
            simpa only [Nat.cast_ofNat,p] using hd
          have hkR : 0≤K*R := mul_nonneg K_nonneg (by linarith)
          have hpKR := mul_nonneg p_pos.le hkR
          linarith
      · have ha : ¬absorbed s := fun ha => hc (absorbed_compact s ha)
        have h0 := ih h (by omega) (show h≤H by omega) (next s false)
        have h1 := ih h (by omega) (show h≤H by omega) (next s true)
        change cap absorbed (h+1) s≤cap compact (h+1) s+M
        simp only [cap,ha,hc,if_false]
        linarith

/-- The finite expected capped equal-clock symbolic merger time
is bounded by a constant times sqrt(H) for every signed state. -/
theorem merger_cap_sqrt (H : ℕ) (s : State) (hH : 0<H) :
    MCap H s≤Real.sqrt (H:ℝ)*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186)+(127+K)/p) := by
  have h1 := strong_cap H hH H le_rfl s
  have h2 := compact_cap_sqrt H s hH
  calc
    _ ≤ D H s+(127+K)*Real.sqrt (H:ℝ)/p := h1
    _ ≤ Real.sqrt (H:ℝ)*(19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186))+(127+K)*Real.sqrt (H:ℝ)/p :=
      add_le_add h2 le_rfl
    _ = _ := by ring

end
end CollatzConjecture.SymbolicCompactTrialNow
end

section
namespace CollatzConjecture.SymbolicMergerTailNow
open SymbolicAffineFairBits SymbolicAffinePotential SymbolicCompactTrialNow SymbolicSurvivalDirectNow
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
def C (s : State) : ℝ := 19*(s.1:ℝ)+(17/128:ℝ)*(V s+9186)+(127+K)/p

theorem upper (s : State) (H : ℕ) (hH : 0<H) :
    surv absorb H s ≤ C s/Real.sqrt (H:ℝ) := by
  let R := Real.sqrt (H:ℝ)
  have hR : 0<R := Real.sqrt_pos.2 (by exact_mod_cast hH)
  have hsq : R*R=(H:ℝ) := by
    dsimp [R]
    nlinarith [Real.sq_sqrt (show 0 ≤ (H:ℝ) by positivity)]
  have h1 := surv_le_cap absorb H s
  have h2 := merger_cap_sqrt H s hH
  change (H:ℝ)*surv absorb H s ≤ MCap H s at h1
  have h3 : (H:ℝ)*surv absorb H s ≤ R*C s := h1.trans h2
  apply (le_div_iff₀ hR).2
  rw [←hsq] at h3
  apply le_of_mul_le_mul_left _ hR
  calc
    R*(surv absorb H s*R)=R*R*surv absorb H s := by ring
    _ ≤ R*C s := h3
private theorem lower_scale (q : ℕ) (h : 0<q) (H : ℕ) (hH : 0<H) :
    ((q:ℝ)/Real.sqrt ((q:ℝ)^2+4))/Real.sqrt (H:ℝ) ≤ L H (q:ℝ) := by
  have hR : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  have hx : (q:ℝ)^2+3*(H:ℝ)+1 ≤ ((q:ℝ)^2+4)*(H:ℝ) := by
    have hm := mul_nonneg (show 0 ≤ (q:ℝ)^2+1 by positivity) (show 0 ≤ (H:ℝ)-1 by linarith)
    nlinarith
  unfold L
  rw [div_div,←Real.sqrt_mul (show 0 ≤ (q:ℝ)^2+4 by positivity)]
  exact div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.2 (by positivity)) (Real.sqrt_le_sqrt hx)
private theorem zero_scale (c : ℝ) (hc : 0 ≤ c) (H : ℕ) (hH : 0<H) :
    (c/Real.sqrt 5)/Real.sqrt (H:ℝ) ≤ c/Real.sqrt (3*(H:ℝ)+2) := by
  have hR : (1:ℝ) ≤ H := by exact_mod_cast (show 1 ≤ H by omega)
  rw [div_div,←Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 5)]
  exact div_le_div_of_nonneg_left hc (Real.sqrt_pos.2 (by positivity))
    (Real.sqrt_le_sqrt (by linarith))
theorem sharp_tail (s : State) (hs : s≠(0,0)) :
    ∃ c : ℝ, 0<c ∧ ∀ H : ℕ, 0<H →
      c/Real.sqrt (H:ℝ) ≤ surv absorb H s ∧ surv absorb H s ≤ C s/Real.sqrt (H:ℝ) := by
  rcases s with ⟨q,e⟩
  by_cases hq : q=0
  · subst q
    have he : e≠0 := by intro h; subst e; exact hs rfl
    obtain ⟨c,hc,hc1,hall⟩ := zero_gap_lower e he
    refine ⟨c/Real.sqrt 5,by positivity,?_⟩
    intro H hH
    exact ⟨(zero_scale c hc.le H hH).trans (hall H),upper (0,e) H hH⟩
  · have hq' : 0<q := by omega
    refine ⟨(q:ℝ)/Real.sqrt ((q:ℝ)^2+4),by positivity,?_⟩
    intro H hH
    exact ⟨(lower_scale q hq' H hH).trans (absorbed_lower_positive_gap H (q,e)),upper (q,e) H hH⟩

end
end CollatzConjecture.SymbolicMergerTailNow
end
