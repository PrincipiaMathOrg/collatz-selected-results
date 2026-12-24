import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Rat.Lemmas
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import SelectedResults.Proofs.AffineMergers.UniformMerger
import SelectedResults.Proofs.AffineRank.HartCriterion.Main
import SelectedResults.Proofs.Shared.Shortcut

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineRankRigidity`
-/

namespace CollatzConjecture.AR
structure F where
  a : ℕ
  b : ℤ
deriving DecidableEq
variable {ι : Type}
def F.val (p : F) (x : ℚ) : ℚ := 3^p.a*x+p.b
def F.raw (p : F) (d : Bool) : ℤ := 3^p.a*(if d then 1 else 0)+p.b
def F.odd (p : F) (d : Bool) : Bool := decide (p.raw d % 2 = 1)
def F.step (p : F) (d : Bool) : F :=
  if p.odd d then ⟨p.a+1,(3*p.raw d+1)/2⟩ else ⟨p.a,p.raw d/2⟩
def F.hi (p : F) : F := ⟨p.a+2,9*p.b+2⟩
def F.next (p : F) : F := ⟨p.a+1,3*p.b+1⟩
def child (s : ι → F) (d : Bool) : ι → F := fun i => (s i).step d
def Full (s : ι → F) (d : Bool) : Prop :=
  ∀ i, ∃ j, i ≠ j ∧ child s d i = child s d j
structure Closed (B : (ι → F) → Prop) : Prop where
  inj : ∀ {s}, B s → Function.Injective s
  fork : ∀ {s}, B s → ∀ d, B (child s d) ∨ Full s d
def Cover (s : ι → F) (i : ι) : Prop :=
  ∀ j, ∃ l h, s h = (s l).hi ∧ (s l).a ≤ (s i).a ∧ (j = l ∨ j = h)
def Neg (s : ι → F) (x : ℚ) : Prop := ∀ i, (s i).val x = -1
def Twin (s : ι → F) : Prop := ∃ i j, (s j).a = (s i).a+1 ∧ (s j).b = 3*(s i).b+2
end CollatzConjecture.AR
namespace CollatzConjecture.AR
variable {ι : Type}
structure Walk (s : ι → F) (x : ℚ) where
  state : ℕ → ι → F
  point : ℕ → ℚ
  bit : ℕ → Bool
  first : state 0 = s
  init : point 0 = x
  move : ∀ t, state (t+1) = child (state t) (bit t)
  shift : ∀ t, point t = 2*point (t+1)+(if bit t then 1 else 0)
  parity : ∀ t i, (state t i).odd (bit t) = true ↔ Odd ((state t i).val (point t)).num
  den : ∀ t i, Odd ((state t i).val (point t)).den
end CollatzConjecture.AR

namespace CollatzConjecture.AR
theorem F.val_step (p : F) (d : Bool) (y : ℚ) :
    (p.step d).val y = if p.odd d then (3*p.val (2*y+(if d then 1 else 0))+1)/2
      else p.val (2*y+(if d then 1 else 0))/2 := by
  have r : ((p.raw d : ℤ) : ℚ) = 3^p.a*(if d then 1 else 0)+(p.b:ℚ) := by
    cases d <;> simp [F.raw]
  unfold F.step
  split
  · rename_i h
    have e : 2*((3*p.raw d+1)/2) = 3*p.raw d+1 := by
      simp [F.odd] at h
      omega
    have ee : 2*(((3*p.raw d+1)/2:ℤ):ℚ) = 3*(p.raw d:ℚ)+1 := by exact_mod_cast e
    simp only [F.val,pow_succ]
    rw [r] at ee
    linarith
  · rename_i h
    have e : 2*(p.raw d/2) = p.raw d := by
      simp [F.odd] at h
      omega
    have ee : 2*((p.raw d/2:ℤ):ℚ) = (p.raw d:ℚ) := by exact_mod_cast e
    simp only [F.val]
    rw [r] at ee
    linarith
end CollatzConjecture.AR

namespace CollatzConjecture.PairedRigidityStart
set_option maxHeartbeats 1500000

def run : List Bool → ℚ → ℚ
  | [], x => x
  | e::w, x => if e then (3*run w x+1)/2 else run w x/2

def odds : List Bool → ℕ
  | [] => 0
  | e::w => odds w + if e then 1 else 0

def num : List Bool → ℤ → ℤ
  | [], b => b
  | e::w, b => if e then 3*num w b + 2^w.length else num w b

def grade (w : List Bool) (g : Bool) (a : ℕ) := a+(if g then 2 else 0)+odds w
def intercept (g : Bool) (b : ℤ) : ℤ := if g then 9*b+2 else b
def source (g : Bool) (a : ℕ) (b : ℤ) (c : ℚ) :=
  let f := (3:ℚ)^a*c+b
  if g then 9*f+2 else f

variable {w : List Bool} {g : Bool} {a A : ℕ} {b C : ℤ} {c : ℚ}

theorem expansion (w : List Bool) (g : Bool) (a : ℕ) (b : ℤ) (c : ℚ) :
    2^w.length*run w (source g a b c) =
      (3:ℚ)^(grade w g a)*c + num w (intercept g b) := by
  induction w with
  | nil =>
    cases g <;> simp [source,run,grade,odds,num,intercept,pow_add]; ring
  | cons e w ih =>
    have step : grade (e::w) g a=grade w g a+(if e then 1 else 0) := by
      simp [grade,odds,Nat.add_assoc]
    cases e <;> simp [run,num,step,pow_succ] <;> linarith

theorem centered (center : (3:ℚ)^A*c=C) (high : A ≤ grade w g a) (b : ℤ) :
    2^w.length*run w (source g a b c) =
      ((3^(grade w g a-A)*C + num w (intercept g b) : ℤ) : ℚ) := by
  rw [expansion]
  push_cast
  rw [←center,←mul_assoc,←pow_add,Nat.sub_add_cancel high]

private theorem unit_pow (j : ℕ) : (2:ℤ)^j%3 ≠ 0 := by
  induction j with
  | zero => decide
  | succ j ih => rw [pow_succ];omega

private theorem num_unit (h : b%3≠0 ∨ 0 < odds w) : num w b%3≠0 := by
  induction w with
  | nil => simpa [num,odds] using h
  | cons e w ih =>
    cases e
    · exact ih (by simpa [odds] using h)
    simp only [num,ite_true]
    have := unit_pow w.length
    omega

/-- At every depth, the scaled value on a higher grade is a ternary unit. -/
theorem unit (center : (3:ℚ)^A*c=C) (base : a ≤ A) (high : A < grade w g a) (b : ℤ) :
    ∃ z : ℤ, 2^w.length*run w (source g a b c) = z ∧ z%3≠0 := by
  have ok : num w (intercept g b)%3≠0 := by
    apply num_unit
    cases g
    · right
      simp [grade] at high
      omega
    left
    simp [intercept]
    omega
  refine ⟨_,centered center high.le b,?_⟩
  obtain ⟨k,e⟩ := Nat.exists_eq_succ_of_ne_zero (show grade w g a-A≠0 by omega)
  rw [e,pow_succ',mul_assoc]
  omega

theorem early (center : (3:ℚ)^A*c=C) (base : a ≤ A) (high : A < grade w g a)
    (short : w.length ≤ 2) (b : ℤ) :
    run w (source g a b c) ≠ (-16/2^w.length-1)/3 := by
  obtain ⟨z,h,u⟩ := unit center base high b
  intro eq
  rw [eq] at h
  rcases (show w.length=0 ∨ w.length=1 ∨ w.length=2 by omega) with e|e|e
  · have t : (3:ℚ)*z= -17 := by rw [e] at h;linarith
    have : (3:ℤ)*z= -17 := by exact_mod_cast t
    omega
  · have t : (z:ℚ)= -6 := by rw [e] at h;linarith
    have : z= -6 := by exact_mod_cast t
    omega
  have t : (3:ℚ)*z= -20 := by rw [e] at h;linarith
  have : (3:ℤ)*z= -20 := by exact_mod_cast t
  omega

/-- At depth three the desired unscaled residue 25 would require
numerator 8·25 = 11 modulo 27. -/
theorem residue (base : a ≤ A) (high : A+3 ≤ grade w g a) (len : w.length=3) (b : ℤ) :
    num w (intercept g b)%27 ≠ 11 := by
  rcases w with _|⟨x,_|⟨y,_|⟨z,_|⟨t,v⟩⟩⟩⟩ <;> simp at len
  cases x <;> cases y <;> cases z <;> cases g <;>
    simp [grade,odds,intercept,num] at high ⊢ <;> omega

theorem fourth (center : (3:ℚ)^A*c=C) (base : a ≤ A) (high : A+3 ≤ grade w g a)
    (len : w.length=3) (b : ℤ) : run w (source g a b c) ≠ -2 := by
  have no := residue base high len b
  have h := centered center (show A ≤ grade w g a by omega) b
  intro eq
  rw [eq,len] at h
  have z : ((3^(grade w g a-A)*C + num w (intercept g b) : ℤ) : ℚ) = -16 := by
    linarith
  have zi : 3^(grade w g a-A)*C + num w (intercept g b) = -16 := by exact_mod_cast z
  obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le (show 3 ≤ grade w g a-A by omega)
  rw [e,pow_add,mul_assoc] at zi
  omega

/-- A single statement for the first four partner tests. -/
theorem no_partner (center : (3:ℚ)^A*c=C) (base : a ≤ A) (g : Bool) (w : List Bool)
    (b : ℤ) :
    (w.length ≤ 2 → grade w g a=A+1 → 3*run w (source g a b c)+1 ≠ -16/2^w.length) ∧
    (w.length=3 → grade w g a=A+3 → run w (source g a b c) ≠ -2) := by
  constructor
  · intro t e found
    apply early center base (show A < grade w g a by omega) t b
    linarith
  intro t e
  exact fourth center base e.ge t b

end CollatzConjecture.PairedRigidityStart

namespace CollatzConjecture.PairedRigidityEnd

def center (d : ℕ) : ℚ := -(1+7/(3:ℚ)^d)/4

/-- On rationals of odd denominator the binary parity is the parity of the
    reduced numerator. -/
def rationalStep (x : ℚ) : ℚ :=
  if x.num%2=0 then x/2 else (3*x+1)/2

private theorem three_pow_even (k : ℕ) : ∃ a : ℕ, 3^(2*k)=8*a+1 := by
  induction k with
  | zero => exact ⟨0,rfl⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih
    refine ⟨9*a+1,?_⟩
    rw [show 2*(k+1)=2*k+2 by omega,pow_add,ha]
    ring

/-- These parity assertions concern the numerator and denominator in
    lowest terms. The bounds in fact hold for every d at least two. -/
theorem center_arithmetic {d : ℕ} (hd : Even d) (large : 2 ≤ d) :
    Even (center d).num ∧ Odd (center d).den ∧ -(2:ℚ)/3 < center d ∧ center d < 0 := by
  obtain ⟨k,hk⟩ := hd
  obtain ⟨a,ha⟩ := three_pow_even k
  rw [show 2*k=d by omega] at ha
  let n : ℤ := -2*((a:ℤ)+1)
  let b : ℤ := 8*(a:ℤ)+1
  have castpow : (3:ℚ)^d=8*(a:ℚ)+1 := by exact_mod_cast ha
  have repr : center d=(n:ℚ)/(b:ℚ) := by
    unfold center n b
    push_cast
    rw [castpow]
    field_simp
    ring
  have ob : Odd b := ⟨4*(a:ℤ),by unfold b; ring⟩
  have en : Even n := ⟨-((a:ℤ)+1),by unfold n; ring⟩
  obtain ⟨c,hnum,hden⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den n (d:=b)
    (by dsimp [b]; omega)
  rw [←repr] at hnum hden
  rw [hden,Int.odd_mul] at ob
  rw [hnum,Int.even_mul] at en
  have denpos : (0:ℚ) < 3^d := by positivity
  have nine : (9:ℚ) ≤ 3^d :=
    (show (3:ℚ)^2 ≤ 3^d from pow_le_pow_right₀ (by norm_num) large)
  have fr : (7:ℚ)/3^d < 1 := (div_lt_one denpos).mpr (by linarith)
  have nn : (0:ℚ) ≤ 7/3^d := by positivity
  exact ⟨en.resolve_left (Int.not_even_iff_odd.mpr ob.1),
    (Int.odd_natCast _).mp ob.2,by unfold center; linarith,by unfold center; linarith⟩

/-- After an initial halving above −2/3 every subsequent legal choice
    stays above −1/3. Even an arbitrary choice of later branches suffices. -/
theorem avoids_neg_one_of_initial_half (step : ℚ → ℚ) {y : ℚ} (low : -(2:ℚ)/3 < y)
    (first : step y=y/2) (branches : ∀ x, step x=x/2 ∨ step x=(3*x+1)/2) :
    ∀ j : ℕ, step^[j] y ≠ -1 := by
  have stay (j : ℕ) : -(1:ℚ)/3 < step^[j] (step y) := by
    induction j with
    | zero => simpa only [Function.iterate_zero_apply,first] using
        (show -(1:ℚ)/3 < y/2 by linarith)
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      rcases branches (step^[j] (step y)) with h|h <;> rw [h] <;> linarith
  intro j
  cases j with
  | zero => simpa only [Function.iterate_zero_apply] using (show y≠-1 by linarith)
  | succ j => rw [Function.iterate_succ_apply]; linarith [stay j]

theorem center_avoids_neg_one {d : ℕ} (hd : Even d) (large : 2 ≤ d) (j : ℕ) :
    rationalStep^[j] (center d) ≠ -1 := by
  obtain ⟨even,_,lo,_⟩ := center_arithmetic hd large
  apply avoids_neg_one_of_initial_half rationalStep lo _ _ j
  · simp [rationalStep,Int.even_iff.mp even]
  · intro x
    unfold rationalStep
    split <;> simp

end CollatzConjecture.PairedRigidityEnd

namespace CollatzConjecture.RigidityTail

variable {ι : Type*}

private theorem uniform (s : Finset ι) {P : ι → ℕ → Prop}
    (up : ∀ i m n, m ≤ n → P i m → P i n)
    (h : ∀ i ∈ s, ∃ n, P i n) : ∃ n, ∀ i ∈ s, P i n := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨m,ha⟩ := h a (by simp)
    obtain ⟨n,hs⟩ := ih (fun i hi => h i (Finset.mem_insert_of_mem hi))
    refine ⟨max m n, fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact up _ _ _ (le_max_left _ _) ha
    · exact up _ _ _ (le_max_right _ _) (hs i hi)

private theorem stationary {f : ℕ → ℕ} (mono : Monotone f)
    (b : ∃ K, ∀ t, f t ≤ K) : ∃ n, ∀ t ≥ n, f (t+1)=f t := by
  classical
  obtain ⟨K,hK⟩ := b
  have ex : ∃ d, ∃ t, K-f t = d := ⟨_,0,rfl⟩
  obtain ⟨n,hn⟩ := Nat.find_spec ex
  refine ⟨n,fun t ht => ?_⟩
  have lo := Nat.find_min' ex (show ∃ s, K-f s = K-f (t+1) from ⟨_,rfl⟩)
  have a := mono ht
  have b : f t ≤ f (t+1) := mono (Nat.le_succ t)
  have c := hK (t+1)
  omega

/-- A bounded gap to some higher grade at each missed increase forces
a common tail on which all grades grow at unit speed. -/
theorem growth [Finite ι] {g : ι → ℕ → ℕ} (D : ℕ)
    (step : ∀ i t, g i (t+1) ≤ g i t + 1)
    (near : ∀ i t, g i (t+1) ≠ g i t + 1 →
      ∃ j, g i t < g j t ∧ g j t ≤ g i t + D) :
    ∃ N, ∀ i t, N ≤ t → g i (t+1) = g i t + 1 := by
  classical
  let _ := Fintype.ofFinite ι
  let d := fun i t => g i 0 + t - g i t
  have hi (i : ι) (t : ℕ) : g i t ≤ g i 0 + t := by
    induction t with
    | zero => simp
    | succ t ht => have := step i t; omega
  have mono (i : ι) : Monotone (d i) := by
    apply monotone_nat_of_le_succ
    intro t
    dsimp [d]
    have := step i t
    omega
  let bounded := fun i => ∃ K, ∀ t, d i t ≤ K
  let bad := Finset.univ.filter (fun i => ¬bounded i)
  have bad_iff (i) : i ∈ bad ↔ ¬ bounded i := by simp [bad]
  obtain ⟨K,hK⟩ := uniform (P := fun i k => ∀ t, d i t ≤ k)
    (Finset.univ.filter bounded) (fun _ _ _ le h t => le_trans (h t) le)
    (fun _ h => (Finset.mem_filter.mp h).2)
  have later (B : ℕ) : ∃ T, ∀ i ∈ bad, B + g i 0 < d i T := by
    apply uniform (P := fun i t => B + g i 0 < d i t) bad
      (fun i _ _ le h => lt_of_lt_of_le h (mono i le))
    intro i h
    by_contra! no
    exact (bad_iff i).mp h ⟨_,no⟩
  have all (i : ι) : bounded i := by
    by_contra fail
    have ne : bad.Nonempty := ⟨i,(bad_iff i).mpr fail⟩
    obtain ⟨T,hT⟩ := later (K+D)
    have large (s : ℕ) : ∃ j ∈ bad, s ≤ g j (T+s) := by
      induction s with
      | zero => exact ⟨i,(bad_iff i).mpr fail,Nat.zero_le _⟩
      | succ s ih =>
        obtain ⟨k,hk,hks⟩ := ih
        obtain ⟨j,hj,top⟩ := bad.exists_max_image (fun j => g j (T+s)) ne
        have gr : g j (T+s+1) = g j (T+s)+1 := by
          by_contra missed
          obtain ⟨l,lt,gap⟩ := near _ _ missed
          have good : bounded l := by
            by_contra h
            exact lt.not_ge (top l ((bad_iff l).mpr h))
          have bd := hK l (by simp [good]) (T+s)
          have low := lt_of_lt_of_le (hT j hj) (mono j (Nat.le_add_right T s))
          dsimp [d] at bd low
          omega
        refine ⟨j,hj,?_⟩
        have := top k hk
        rw [← Nat.add_assoc,gr]
        omega
    obtain ⟨s,hs⟩ := later T
    obtain ⟨j,hj,h⟩ := large s
    have far := lt_of_lt_of_le (hs j hj) (mono j (Nat.le_add_left s T))
    dsimp [d] at far
    omega
  obtain ⟨N,hN⟩ := uniform (P := fun i n => ∀ t ≥ n, d i (t+1) = d i t)
    Finset.univ (fun _ _ _ le h t ht => h t (le_trans le ht))
    (fun i _ => stationary (mono i) (all i))
  refine ⟨N,fun i t ht => ?_⟩
  have st := hN i (Finset.mem_univ _) t ht
  have a := hi i t
  have b := hi i (t+1)
  dsimp [d] at st
  omega

/-- Includes all values of the ternary affine arms at a centre in ℤ[1/3]. -/
def OddDen (x : ℚ) : Prop := ∃ d : ℕ, Odd d ∧ ∃ m : ℤ, (d : ℚ)*x = m

theorem oddDen_of_den {x : ℚ} (h : Odd x.den) : OddDen x := by
  refine ⟨x.den,h,x.num,?_⟩
  have ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  exact (mul_comm _ _).trans ((div_eq_iff ne).mp x.num_div_den).symm

/-- All-odd iteration of the shortcut in rationals with odd denominator
forces the initial value to be −1. -/
theorem odd_tail {v : ℕ → ℚ} {t : ℕ}
    (den : ∀ s ≥ t, OddDen (v s))
    (step : ∀ s ≥ t, 2*v (s+1) = 3*v s + 1) : v t = -1 := by
  let x := v t + 1
  have iter (n : ℕ) : 2^n * (v (t+n)+1) = 3^n * x := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      have st := step (t+n) (Nat.le_add_right t n)
      rw [← Nat.add_assoc,pow_succ,pow_succ']
      calc
        _ = 3*(2^n*(v (t+n)+1)) := by linear_combination 2^n*st
        _ = _ := by rw [ih,mul_assoc]
  let n := x.num.natAbs
  obtain ⟨d,hd,m,hm⟩ := den (t+n) (Nat.le_add_right _ _)
  have ne : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have hx := (div_eq_iff ne).mp x.num_div_den
  have rat : ((3:ℚ)^n*d)*x.num = 2^n*((m+(d:ℚ))*x.den) := by
    rw [hx,←hm]
    linear_combination -((d:ℚ)*x.den)*iter n
  have int : ((3:ℤ)^n*d)*x.num = 2^n*((m+(d:ℤ))*x.den) := by exact_mod_cast rat
  have dvd : (2:ℤ)^n ∣ (3^n*(d:ℤ))*x.num := ⟨_,int⟩
  have nat := Int.natAbs_dvd_natAbs.mpr dvd
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at nat
  have cop : Nat.Coprime (2^n) (3^n*d) :=
    (Nat.Coprime.pow n n (by decide)).mul_right
      ((Nat.coprime_two_left.mpr hd).pow_left n)
  have small : n = 0 := by
    by_contra h
    exact Nat.lt_two_pow_self.not_ge
      (Nat.le_of_dvd (Nat.pos_of_ne_zero h) (cop.dvd_of_dvd_mul_left nat))
  have zero : x.num = 0 := Int.natAbs_eq_zero.mp small
  have : v t + 1 = 0 := Rat.num_eq_zero.mp zero
  exact eq_neg_of_add_eq_zero_left this

/-- At a rational probe, any paired tail whose higher-grade arms
always take the odd branch must end with all arms at −1. Only the
partners of even arms are needed. -/
theorem rigidity [Finite ι] {g : ι → ℕ → ℕ} {v : ι → ℕ → ℚ} (D : ℕ)
    (step : ∀ i t, g i (t+1) ≤ g i t + 1)
    (near : ∀ i t, g i (t+1) ≠ g i t + 1 →
      ∃ j, g i t < g j t ∧ g j t ≤ g i t + D)
    (den : ∀ i t, OddDen (v i t))
    (odd : ∀ i t, g i (t+1) = g i t + 1 → 2*v i (t+1) = 3*v i t + 1) :
    ∃ N, ∀ i t, N ≤ t → g i (t+1) = g i t + 1 ∧ v i t = -1 := by
  obtain ⟨N,h⟩ := growth D step near
  refine ⟨N,fun i t ht => ⟨h i t ht,?_⟩⟩
  exact odd_tail (fun s _ => den i s) (fun s hs => odd i s (h i s (ht.trans hs)))

end CollatzConjecture.RigidityTail

namespace CollatzConjecture.AR

private theorem F.fork_pow (a : ℕ) : (3:ℤ)^a % 2 = 1 := by
  induction a with
  | zero => norm_num
  | succ a ih => rw [pow_succ]; omega

theorem F.odd_not (p : F) (d : Bool) : p.odd (!d) = !(p.odd d) := by
  have h := F.fork_pow p.a
  apply Bool.eq_iff_iff.mpr
  cases d <;> simp [F.odd, F.raw] <;> omega

private theorem F.fork_raw (p : F) (d : Bool) :
    p.next.raw d = 3 * p.raw d + 1 := by
  simp only [F.raw, F.next, pow_succ]
  ring

theorem F.odd_next (p : F) (d : Bool) : p.next.odd d = !(p.odd d) := by
  apply Bool.eq_iff_iff.mpr
  simp [F.odd, F.fork_raw]
  omega

private theorem F.fork_ext {p q : F} {d : Bool} (ha : p.a = q.a)
    (hb : p.raw d = q.raw d) : p = q := by
  unfold F.raw at hb
  rw [ha] at hb
  have : p.b = q.b := by omega
  cases p; cases q
  simp_all

private theorem F.fork_num (p : F) (d : Bool) :
    2 * (p.step d).b = if p.odd d then 3*p.raw d+1 else p.raw d := by
  unfold F.step
  split <;> rename_i h <;> simp only [F.odd, decide_eq_true_eq] at h <;> dsimp <;> omega

theorem F.step_eq_iff {p q : F} {d : Bool} (ne : p ≠ q) :
    p.step d = q.step d ↔ (q = p.next ∧ p.odd d = true) ∨
                           (p = q.next ∧ q.odd d = true) := by
  constructor
  · intro eq
    have ha := congrArg F.a eq
    have hb := congrArg (fun x : F => 2*x.b) eq
    change 2*(p.step d).b = 2*(q.step d).b at hb
    rw [F.fork_num, F.fork_num] at hb
    cases hp : p.odd d <;> cases hq : q.odd d <;>
      simp [F.step,hp,hq] at ha <;> simp [hp,hq] at hb
    · exact False.elim (ne (F.fork_ext ha hb))
    · right
      exact ⟨F.fork_ext (d:=d) ha (by rw [F.fork_raw]; exact hb), rfl⟩
    · left
      exact ⟨F.fork_ext (d:=d) ha.symm (by rw [F.fork_raw]; exact hb.symm), rfl⟩
    · exact False.elim (ne (F.fork_ext ha (by omega : p.raw d = q.raw d)))
  · rintro (⟨rfl,hp⟩ | ⟨rfl,hq⟩)
    · simp [F.step, hp, F.odd_next, F.fork_raw, show p.next.a = p.a+1 from rfl]
    · simp [F.step, hq, F.odd_next, F.fork_raw, show q.next.a = q.a+1 from rfl]

private theorem F.fork_opposite {p : F} {d : Bool} (h : p.odd d = true) :
    p.next.step (!d) = (p.step (!d)).hi := by
  have he : p.raw (!d) % 2 ≠ 1 := by
    have ht : p.odd (!d) = false := by simp [F.odd_not, h]
    simpa [F.odd] using ht
  simp [F.step, F.odd_next, F.odd_not, h, F.fork_raw, F.hi,
    show p.next.a = p.a+1 from rfl]
  omega

variable {ι : Type} [Finite ι] [Nonempty ι] {B : (ι → F) → Prop}
    {s : ι → F} {d : Bool}

omit [Finite ι] [Nonempty ι] in
private theorem fork_at_max (cl : Closed B) (bs : B s) (full : Full s d)
    {m : ι} (hm : ∀ j, (s j).a ≤ (s m).a) :
    ∃ i, s m = (s i).next ∧ (s i).odd d = true := by
  obtain ⟨i, hmi, eq⟩ := full m
  rcases (F.step_eq_iff (d:=d) (cl.inj bs |>.ne hmi)).mp eq with h | h
  · have := hm i
    rw [h.1] at this
    exact False.elim (Nat.not_succ_le_self _ this)
  · exact ⟨i,h⟩

omit [Finite ι] [Nonempty ι] in
private theorem fork_pair {i m : ι} (eq : s m = (s i).next) (odd : (s i).odd d = true) :
    child s (!d) m = (child s (!d) i).hi ∧
    (child s (!d) i).a + 1 = (s m).a := by
  simp only [child,eq]
  exact ⟨F.fork_opposite odd, by simp [F.step,F.odd_not,odd,F.next]⟩

theorem safeCover (cl : Closed B) (bs : B s) (full : Full s d) :
    B (child s (!d)) ∧ ∃ i, Cover (child s (!d)) i ∧
      ∃ j, child s (!d) j = (child s (!d) i).hi := by
  obtain ⟨m, hm⟩ := Finite.exists_max (fun j => (s j).a)
  obtain ⟨i, eq, odd⟩ := fork_at_max cl bs full hm
  have ⟨hmi, ha⟩ := fork_pair eq odd
  constructor
  · rcases cl.fork bs (!d) with h | hf
    · exact h
    obtain ⟨j, ej, oj⟩ := fork_at_max cl bs hf hm
    have h : (s m).odd d = false := by rw [eq,F.odd_next,odd]; rfl
    have h' : (s m).odd (!d) = false := by rw [ej,F.odd_next,oj]; rfl
    simp [F.odd_not, h] at h'
  refine ⟨i, ?_, m, hmi⟩
  intro j
  obtain ⟨k, hjk, hk⟩ := full j
  rcases (F.step_eq_iff (d:=d) (cl.inj bs |>.ne hjk)).mp hk with h | h
  · obtain ⟨e, g⟩ := fork_pair h.1 h.2
    exact ⟨j,k,e,by have := hm k; omega, Or.inl rfl⟩
  · obtain ⟨e, g⟩ := fork_pair h.1 h.2
    exact ⟨k,j,e,by have := hm j; omega, Or.inr rfl⟩

theorem doubleSafe (cl : Closed B) (bs : B s) (full : Full s d) (e : Bool) :
    B (child (child s (!d)) e) := by
  obtain ⟨bc, i, hcov, j, hj⟩ := safeCover cl bs full
  rcases cl.fork bc e with he | he
  · exact he
  have hm : ∀ k, (child s (!d) k).a ≤ (child s (!d) j).a := by
    intro k
    obtain ⟨l, h, hl, hi, rfl | rfl⟩ := hcov k
    · rw [hj]
      simp only [F.hi]
      omega
    · rw [hl,hj]
      simp only [F.hi]
      omega
  obtain ⟨l, hl, _⟩ := fork_at_max cl bc he hm
  have h := congrArg F.b (hj.symm.trans hl)
  simp only [F.hi,F.next] at h
  omega

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open RigidityTail PairedRigidityEnd Function

variable {ι : Type} {s : ι → F} {x : ℚ}

/-- The rational probe has an odd denominator. -/
theorem probe_den {p : F} (h : p.val x = -2) : OddDen x := by
  refine ⟨3^p.a, Odd.pow (by decide), -2-p.b, ?_⟩
  unfold F.val at h
  push_cast
  linarith

private theorem scaled_denom {y : ℚ} {m d : ℤ} (hd : Odd d)
    (hm : (d:ℚ)*y=(m:ℚ)) : Odd y.den ∧ y.num%2=m%2 := by
  have nd : d ≠ 0 := by have := Int.odd_iff.mp hd; omega
  have eq : y = (m:ℚ)/d := (eq_div_iff (by exact_mod_cast nd : (d:ℚ) ≠ 0)).mpr
    ((mul_comm _ _).trans hm)
  obtain ⟨c,a,b⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den m nd
  rw [←eq] at a b
  rw [b,Int.odd_mul] at hd
  refine ⟨(Int.odd_natCast _).mp hd.2,?_⟩
  rw [a, Int.mul_emod, Int.odd_iff.mp hd.1,one_mul,Int.emod_emod]

private theorem val_parity (p : F) (d : ℤ) (hd : Odd d) (m : ℤ) :
    Odd (p.val ((m:ℚ)/d)).den ∧
    (p.odd (decide (m%2=1)) = true ↔ Odd (p.val ((m:ℚ)/d)).num) := by
  have ne : (d:ℚ) ≠ 0 := by
    have e := Int.odd_iff.mp hd
    exact_mod_cast (by omega : d≠0)
  have val : (d:ℚ)*p.val ((m:ℚ)/d) = ((3^p.a*m+p.b*d : ℤ):ℚ) := by
    unfold F.val
    push_cast
    field_simp
  obtain ⟨a,b⟩ := scaled_denom hd val
  refine ⟨a,?_⟩
  simp only [F.odd,decide_eq_true_eq,F.raw,Int.odd_iff,b]
  rw [Int.add_emod (3^p.a*m), Int.mul_emod (3^p.a) m,Int.mul_emod p.b d,
      Int.odd_iff.mp hd,mul_one]
  rw [Int.add_emod (3^p.a*(if m%2=1 then 1 else 0)),
    Int.mul_emod (3^p.a) (if m%2=1 then 1 else 0)]
  have q : (if m%2=1 then (1:ℤ) else 0)%2=m%2 := by split <;> omega
  rw [q,Int.emod_emod]

/-- Generate the bits of an odd-denominator rational by maintaining a
single fixed denominator. Every cylinder is valid simultaneously on all
the affine arms. -/
theorem walk_exists (s : ι → F) (x : ℚ) (den : OddDen x) : Nonempty (Walk s x) := by
  obtain ⟨d,hd,z,hz⟩ := den
  let k : ℤ := d
  have hk : Odd k := (Int.odd_natCast _).mpr hd
  have ne : (k:ℚ) ≠ 0 := by
    have e := Int.odd_iff.mp hk
    exact_mod_cast (by omega : k ≠ 0)
  let next := fun m : ℤ => (m - if m%2=1 then k else 0)/2
  let num := fun t : ℕ => next^[t] z
  let bit := fun t => decide (num t%2=1)
  let point := fun t => (num t:ℚ)/k
  let state := fun t : ℕ => Nat.rec (motive := fun _ => ι → F) s (fun t u => child u (bit t)) t
  refine ⟨⟨state,point,bit,rfl,?_,fun t => rfl,?_,?_,?_⟩⟩
  · change (z:ℚ)/k=x
    apply (div_eq_iff ne).mpr
    rw [mul_comm]
    simpa [k] using hz.symm
  · intro t
    have q : num t = 2*num (t+1) + if bit t then k else 0 := by
      have e := Int.odd_iff.mp hk
      simp only [num,bit,decide_eq_true_eq,iterate_succ_apply']
      unfold next
      split <;> omega
    change (num t:ℚ)/k = 2*((num (t+1):ℚ)/k) + if bit t then 1 else 0
    split <;> rename_i e
    · rw [ite_eq_left e] at q
      have q' : (num t:ℚ)=2*(num (t+1):ℚ)+k := by exact_mod_cast q
      rw [q']
      field_simp
    · rw [ite_eq_right e] at q
      have q' : (num t:ℚ)=2*(num (t+1):ℚ)+0 := by exact_mod_cast q
      rw [q']
      ring
  · exact fun t i => (val_parity (state t i) k hk (num t)).2
  · exact fun t i => (val_parity (state t i) k hk (num t)).1

/-- Evaluation on the rational path commutes with the ordinary map on
rationals of odd denominator. -/
theorem Walk.evaluation (w : Walk s x) (i : ι) (t : ℕ) :
    (w.state t i).val (w.point t) = rationalStep^[t] ((s i).val x) := by
  induction t with
  | zero => rw [w.first,w.init,iterate_zero_apply]
  | succ t ih =>
    rw [w.move,iterate_succ_apply',←ih]
    unfold child
    rw [F.val_step,←w.shift t,rationalStep]
    have e := w.parity t i
    rw [Int.odd_iff] at e
    split
    · rename_i h
      rw [ite_eq_right (by rw [e.mp h]; decide)]
    · rename_i h
      have ne := mt e.mpr h
      rw [ite_eq_left (by omega)]

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open PairedRigidityStart
set_option maxHeartbeats 2000000
variable {ι : Type} {s : ι → F} {i j : ι} {x : ℚ} {B : (ι → F) → Prop}

private theorem advance (w : Walk s x) (t : ℕ) (k : ι) {e : Bool}
    (h : (w.state t k).odd (w.bit t) = e) :
    (w.state (t+1) k).a = (w.state t k).a+(if e then 1 else 0) ∧
    (w.state (t+1) k).val (w.point (t+1)) =
      if e then (3*(w.state t k).val (w.point t)+1)/2
      else (w.state t k).val (w.point t)/2 := by
  rw [w.move,child,F.val_step,←w.shift,h]
  cases e <;> simp [F.step,h]

/-- The word is independent of whether earlier children had a collision. -/
theorem Walk.word (w : Walk s x) (cover : Cover s i) (t : ℕ) (k : ι) :
    ∃ (v : List Bool) (g : Bool) (a : ℕ) (b : ℤ), v.length=t ∧ a ≤ (s i).a ∧
      grade v g a = (w.state t k).a ∧
      run v (source g a b x) = (w.state t k).val (w.point t) := by
  induction t with
  | zero =>
    rw [w.first,w.init]
    obtain ⟨l,h,p,b,rfl|rfl⟩ := cover k
    · exact ⟨[],false,(s k).a,(s k).b,rfl,b,rfl,rfl⟩
    rw [p]
    refine ⟨[],true,(s l).a,(s l).b,rfl,b,rfl,?_⟩
    simp [source,run,F.hi,F.val,pow_add]
    ring
  | succ t ih =>
    obtain ⟨v,g,a,b,l,o,u,z⟩ := ih
    have step := advance w t k rfl
    refine ⟨(w.state t k).odd (w.bit t)::v,g,a,b,by simp [l],o,?_,?_⟩
    · rw [step.1,←u]
      simp [PairedRigidityStart.grade,odds,Nat.add_assoc]
    rw [run,z,step.2]

private theorem low_path (probe : (s i).val x = -2) (w : Walk s x) (t : ℕ) :
    (w.state (t+1) i).a = (s i).a+t ∧ (w.state (t+1) i).val (w.point (t+1)) = -1 := by
  induction t with
  | zero =>
    have e : (w.state 0 i).odd (w.bit 0) = false := by
      rw [Bool.eq_false_iff,ne_eq,w.parity,w.first,w.init,probe]
      decide
    have h := advance w 0 i e
    rw [w.first,w.init,probe] at h
    norm_num at h
    exact h
  | succ t ih =>
    have e : (w.state (t+1) i).odd (w.bit (t+1)) = true := by
      rw [w.parity,ih.2]
      decide
    have h := advance w (t+1) i e
    rw [ih.1,ih.2] at h
    norm_num at h
    exact h

private theorem high_even (w : Walk s x) {t : ℕ} (b : t ≤ 3)
    (v : (w.state t j).val (w.point t) = -16/2^t) :
    (w.state t j).odd (w.bit t) = false := by
  rw [Bool.eq_false_iff,ne_eq,w.parity,v]
  rcases (show t=0 ∨ t=1 ∨ t=2 ∨ t=3 by omega) with rfl|rfl|rfl|rfl <;> decide +kernel

private theorem high_path (hi : s j = (s i).hi) (probe : (s i).val x = -2)
    (w : Walk s x) (t : ℕ) (b : t ≤ 4) :
    (w.state t j).a = (s i).a+2 ∧ (w.state t j).val (w.point t) = -16/2^t := by
  induction t with
  | zero =>
    rw [w.first,w.init,hi]
    refine ⟨rfl,?_⟩
    unfold F.val at probe
    simp [F.val,F.hi,pow_add]
    linarith
  | succ t ih =>
    obtain ⟨r,v⟩ := ih (by omega)
    obtain ⟨a,g⟩ := advance w t j (high_even w (by omega) v)
    rw [a,g,r,v,pow_succ]
    simp
    ring

private theorem next_at (p : F) (y : ℚ) : p.next.val y = 3*p.val y+1 := by
  simp [F.val,F.next,pow_succ]
  ring

theorem start (cl : Closed B) (bs : B s) (cover : Cover s i) (hi : s j = (s i).hi)
    (probe : (s i).val x = -2) (w : Walk s x) :
    B (w.state 4) ∧ (w.state 4 i).val (w.point 4) = -1 ∧
      (w.state 4 j).val (w.point 4) = -1 ∧ (w.state 4 i).a = (w.state 4 j).a + 1 := by
  have center : 3^(s i).a*x = ((-2-(s i).b : ℤ):ℚ) := by
    unfold F.val at probe
    push_cast
    linarith
  have exclude (t : ℕ) (k : ι) :
      (t ≤ 2 → (w.state t k).a=(s i).a+1 →
        3*(w.state t k).val (w.point t)+1 ≠ -16/2^t) ∧
      (t=3 → (w.state t k).a=(s i).a+3 → (w.state t k).val (w.point t) ≠ -2) := by
    obtain ⟨v,g,a,b,l,o,u,z⟩ := w.word cover t k
    simpa only [l,u,z] using no_partner center o g v b
  have alive (t : ℕ) (b : t ≤ 3) : B (w.state t) := by
    induction t with
    | zero => rwa [w.first]
    | succ t ih =>
      have pre := ih (by omega)
      rw [w.move]
      rcases cl.fork pre (w.bit t) with good|both
      · exact good
      obtain ⟨k,ne,h⟩ := both j
      obtain ⟨a,v⟩ := high_path hi probe w t (by omega)
      exfalso
      rcases (F.step_eq_iff ((cl.inj pre).ne ne)).mp h with ⟨_,q⟩|⟨r,_⟩
      · rw [high_even w (by omega) v] at q
        contradiction
      rw [r] at a v
      rw [next_at] at v
      change (w.state t k).a+1 = _ at a
      exact (exclude t k).1 (by omega) (by omega) v
  have final : B (w.state 4) := by
    have pre := alive 3 (by decide)
    rw [show 4=3+1 by decide,w.move]
    rcases cl.fork pre (w.bit 3) with good|both
    · exact good
    obtain ⟨k,ne,h⟩ := both i
    obtain ⟨a,v⟩ := low_path probe w 2
    have odd : (w.state 3 i).odd (w.bit 3) = true := by
      rw [w.parity,v]
      decide
    exfalso
    rcases (F.step_eq_iff ((cl.inj pre).ne ne)).mp h with ⟨r,_⟩|⟨r,q⟩
    · apply (exclude 3 k).2 rfl
      · rw [r]
        exact congrArg Nat.succ a
      rw [r,next_at,v]
      norm_num
    rw [r,F.odd_next,q] at odd
    contradiction
  obtain ⟨a,v⟩ := low_path probe w 3
  obtain ⟨b,u⟩ := high_path hi probe w 4 (by decide)
  exact ⟨final,v,by rw [u];norm_num,by rw [b]; exact a⟩

end CollatzConjecture.AR

namespace CollatzConjecture.AR
variable {ι : Type} {B : (ι → F) → Prop} {s : ι → F} {d : Bool}

theorem F.grade_step (p : F) (d : Bool) :
    (p.step d).a = p.a + if p.odd d then 1 else 0 := by
  unfold step
  split <;> rfl

theorem F.twinstep {p q : F} (a : q.a=p.a+1) (b : q.b=3*p.b+2)
    (h : p.odd d = false) : q.step d = (p.step d).next := by
  have raw : q.raw d = 3*p.raw d+2 := by
    unfold raw
    rw [a,b,pow_succ]
    ring
  have e : p.raw d%2≠1 := by simpa [F.odd] using h
  have z : q.odd d=false := by simp [F.odd,raw];omega
  simp [step,h,z,F.next,a,raw]
  omega

theorem first_high (cl : Closed B) (bs : B s) (full : Full s d) (i : ι)
    (o : (s i).odd d=true) :
    ∃ j, (s i).a < (s j).a ∧ (s j).a ≤ (s i).a+2 := by
  obtain ⟨j,ne,eq⟩ := full i
  rcases (F.step_eq_iff ((cl.inj bs).ne ne)).mp (show (s i).step d = (s j).step d from eq) with
    ⟨a,_⟩|⟨a,e⟩
  · exact ⟨j,by simp [a,F.next],by simp [a,F.next]⟩
  · simp [a,F.odd_next,e] at o

theorem second_high (cl : Closed B) (bs : B (child s d)) {e : Bool}
    (full : Full (child s d) e) (i : ι) (o : (s i).odd d=true) :
    ∃ j, (s i).a < (s j).a ∧ (s j).a ≤ (s i).a+2 := by
  obtain ⟨j,ne,eq⟩ := full i
  rcases (F.step_eq_iff (d:=e) ((cl.inj bs).ne ne)).mp eq with ⟨a,_⟩|⟨a,_⟩
  · have ga := congrArg F.a a
    simp only [child,F.next,F.grade_step,o,ite_true] at ga
    exact ⟨j,by split at ga <;> omega, by split at ga <;> omega⟩
  · have gb := congrArg F.b a
    simp only [child,F.next] at gb
    generalize ((s j).step d).b = z at gb
    simp only [F.step,o,ite_true] at gb
    simp [F.odd] at o
    omega

theorem alternative (cl : Closed B) (bs : B s) {i j : ι} (a : (s j).a=(s i).a+1)
    (b : (s j).b=3*(s i).b+2) (o : (s i).odd d=true) :
    (∃ e, ¬B (child (child s (!d)) e)) ∧
      (∀ k, (s k).odd d = false → ∃ l, (s k).a < (s l).a ∧ (s l).a ≤ (s k).a+2) := by
  let p := child s (!d) i
  have eq : child s (!d) j = p.next := F.twinstep a b (by simp [F.odd_not,o])
  have bits : ∃ e, p.odd e = true := by
    by_cases h : p.odd true=true
    · exact ⟨true,h⟩
    exact ⟨(!true),by rw [F.odd_not];simp [h]⟩
  obtain ⟨e,he⟩ := bits
  have hit : ¬B (child (child s (!d)) e) := by
    intro hc
    have ne : i ≠ j := by rintro rfl;omega
    apply (cl.inj hc).ne ne
    change p.step e = (child s (!d) j).step e
    rw [eq]
    apply (F.step_eq_iff (by intro hn;have t := congrArg F.a hn;simp [F.next] at t)).mpr
    exact .inl ⟨rfl,he⟩
  refine ⟨⟨e,hit⟩,fun k hk => ?_⟩
  have h : (s k).odd (!d) = true := by simp [F.odd_not,hk]
  rcases cl.fork bs (!d) with hs|hs
  · exact second_high cl hs ((cl.fork hs e).resolve_left hit) k h
  · exact first_high cl bs hs k h
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open RigidityTail
variable {ι : Type} {s : ι → F} {x : ℚ} {B : (ι → F) → Prop} {i j : ι}

theorem F.equal_center {p q : F} (a : q.a=p.a+1)
    (l : p.val x = -1) (r : q.val x = -1) : q.b=3*p.b+2 := by
  unfold F.val at l r
  rw [a,pow_succ] at r
  have h : (q.b:ℚ)=3*(p.b:ℚ)+2 := by linarith
  exact_mod_cast h

theorem Walk.neg_odd (w : Walk s x) {t : ℕ} (e : (w.state t i).val (w.point t) = -1) :
    (w.state t i).odd (w.bit t) = true := by
  apply (w.parity t i).mpr
  rw [e,Int.odd_iff]
  decide

theorem Walk.rise (w : Walk s x) (t : ℕ) (i : ι) :
    (w.state (t+1) i).a = (w.state t i).a + if (w.state t i).odd (w.bit t) then 1 else 0 := by
  rw [w.move]
  exact F.grade_step _ _

theorem Walk.odd_eq (w : Walk s x) {t : ℕ} (h : (w.state t i).odd (w.bit t) = true) :
    2*(w.state (t+1) i).val (w.point (t+1)) = 3*(w.state t i).val (w.point t)+1 := by
  rw [w.move,child,F.val_step,←w.shift t,h]
  simp;ring

variable [Finite ι] [Nonempty ι]

theorem survive (cl : Closed B) (bs : B s) (cover : Cover s i) (hi : s j = (s i).hi)
    (probe : (s i).val x = -2) (w : Walk s x) :
    ∀ t, 4 ≤ t → B (w.state t) ∧ (w.state t i).val (w.point t) = -1 ∧
      (w.state t j).val (w.point t) = -1 ∧ (w.state t i).a = (w.state t j).a + 1 := by
  intro t ht
  induction t,ht using Nat.le_induction with
  | base => exact start cl bs cover hi probe w
  | succ t _ ih =>
    obtain ⟨hb,vi,vj,a⟩ := ih
    have io := w.neg_odd vi
    have jo := w.neg_odd vj
    obtain ⟨e,fail⟩ := (alternative cl hb a (F.equal_center a vj vi) jo).1
    have ok : B (w.state (t+1)) := by
      rw [w.move]
      exact (cl.fork hb (w.bit t)).resolve_right fun full => fail (doubleSafe cl hb full e)
    refine ⟨ok,?_,?_,?_⟩
    · linarith [w.odd_eq io]
    · linarith [w.odd_eq jo]
    · rw [w.rise t i,w.rise t j,io,jo,a];rfl

theorem late (cl : Closed B) (bs : B s) (cover : Cover s i) (hi : s j = (s i).hi)
    (probe : (s i).val x = -2) (w : Walk s x) :
    ∃ t, B (w.state t) ∧ Neg (w.state t) (w.point t) ∧ Twin (w.state t) ∧
      ∀ k, (w.state t k).odd (w.bit t)=true := by
  have h := survive cl bs cover hi probe w
  let g (k : ι) (t : ℕ) := (w.state (4+t) k).a
  let v (k : ι) (t : ℕ) := (w.state (4+t) k).val (w.point (4+t))
  have step : ∀ k t, g k (t+1) ≤ g k t + 1 := by
    intro k t
    unfold g
    rw [←Nat.add_assoc,w.rise]
    split <;> omega
  have near : ∀ k t, g k (t+1) ≠ g k t + 1 →
      ∃ l, g k t < g l t ∧ g l t ≤ g k t + 2 := by
    intro k t ne
    obtain ⟨hb,vi,vj,a⟩ := h (4+t) (by omega)
    apply (alternative cl hb a (F.equal_center a vj vi) (w.neg_odd vj)).2 k
    unfold g at ne
    rw [←Nat.add_assoc,w.rise] at ne
    by_contra! no
    have o : (w.state (4+t) k).odd (w.bit (4+t)) = true := by simpa using no
    simp [o] at ne
  have den : ∀ k t, OddDen (v k t) := fun k t => oddDen_of_den (w.den (4+t) k)
  have odd : ∀ k t, g k (t+1) = g k t + 1 → 2*v k (t+1) = 3*v k t + 1 := by
    intro k t e
    unfold v
    rw [←Nat.add_assoc]
    apply w.odd_eq
    unfold g at e
    rw [←Nat.add_assoc,w.rise] at e
    split at e
    · assumption
    · omega
  obtain ⟨N,hN⟩ := RigidityTail.rigidity 2 step near den odd
  obtain ⟨hb,vi,vj,a⟩ := h (4+N) (by omega)
  have neg : Neg (w.state (4+N)) (w.point (4+N)) := fun k => (hN k N le_rfl).2
  exact ⟨4+N,hb,neg,⟨j,i,a,F.equal_center a vj vi⟩,fun k => w.neg_odd (neg k)⟩

end CollatzConjecture.AR

namespace CollatzConjecture.AR
variable {ι : Type} {s : ι → F} {B : (ι → F) → Prop} {x : ℚ}

private theorem eq_of_val_grade {p q : F} {z : ℚ} (h : p.a = q.a)
    (e : p.val z = q.val z) : p = q := by
  unfold F.val at e
  rw [h] at e
  have b : p.b = q.b := by exact_mod_cast add_left_cancel e
  cases p
  cases q
  simp_all

private theorem pow_odd_four {d : ℕ} (od : Odd d) : ∃ w : ℤ, (3 : ℤ)^d = 4*w+3 := by
  obtain ⟨n, rfl⟩ := od
  have pow2 (m : ℕ) : ∃ w : ℤ, (3 : ℤ)^(2*m) = 4*w+1 := by
    induction m with
    | zero => exact ⟨0, by norm_num⟩
    | succ m ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨9*w+2, ?_⟩
      rw [Nat.mul_succ, pow_add, hw]
      ring
  obtain ⟨w, hw⟩ := pow2 n
  exact ⟨3*w, by rw [pow_succ, hw]; ring⟩

private theorem quarter_gap {p q : F} {z : ℚ}
    (hp : p.val z = -(1:ℚ)/4) (hq : q.val z = -(1:ℚ)/4) (lt : q.a < p.a) :
    ∃ (y : ℚ) (d : ℕ), p.val y = -2 ∧ Even d ∧ 2 ≤ d ∧
      q.val y = PairedRigidityEnd.center d := by
  let d := p.a - q.a
  have rank : p.a = q.a+d := by dsimp [d]; omega
  have move (v : ℚ) : p.val v - p.val z = (3:ℚ)^d*(q.val v-q.val z) := by
    simp only [F.val,rank,pow_add]
    ring
  have scale (v : ℚ) : 4*p.val v+1 = (3:ℚ)^d*(4*q.val v+1) := by
    have h := move v
    rw [hp,hq] at h
    linear_combination 4*h
  have zi : 4*p.b+1 = (3:ℤ)^d*(4*q.b+1) := by
    have h := scale 0
    simp only [F.val, mul_zero, zero_add] at h
    exact_mod_cast h
  have de : Even d := by
    by_contra bad
    obtain ⟨w,hw⟩ := pow_odd_four (Nat.not_even_iff_odd.mp bad)
    rw [hw] at zi
    ring_nf at zi
    omega
  have pos : 0 < d := by dsimp [d]; omega
  let y : ℚ := (-2-(p.b:ℚ))/3^p.a
  have solved : p.val y = -2 := by
    dsimp [F.val,y]
    field_simp
    ring
  refine ⟨y,d,solved,de,?_,?_⟩
  · obtain ⟨a, ha⟩ := de
    omega
  · have h := scale y
    rw [solved] at h
    unfold PairedRigidityEnd.center
    field_simp
    linarith only [h]

private theorem next_val (p : F) (z : ℚ) : p.next.val z = 3*p.val z+1 := by
  simp [F.next,F.val,pow_succ]
  ring

theorem finish [Finite ι] [Nonempty ι] (cl : Closed B)
    (three : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j) (bs : B s)
    (neg : Neg s x) (twin : Twin s) (path_bit : Bool)
    (allodd : ∀ i, (s i).odd path_bit = true) :
    ∃ (r : ι → F) (i j k : ι) (y : ℚ) (d : ℕ),
      B r ∧ Cover r i ∧ r j = (r i).hi ∧ (r i).val y = -2 ∧
      Even d ∧ 2 ≤ d ∧ (r k).val y = PairedRigidityEnd.center d := by
  obtain ⟨a,b,twGrade,_⟩ := twin
  let e := !path_bit
  let t := child s e
  have ev (i : ι) : (s i).odd e = false := by simp [e,F.odd_not,allodd]
  have bt : B t := by
    apply (cl.fork bs e).resolve_right
    intro full
    obtain ⟨l,hl,he⟩ := full a
    obtain h | h := (F.step_eq_iff (fun hh => hl (cl.inj bs hh))).mp he
    · simpa [ev] using h.2
    · simpa [ev] using h.2
  let z₁ := (x-(if e then 1 else 0))/2
  have shift₁ : 2*z₁+(if e then 1 else 0) = x := by dsimp [z₁]; ring
  have half (i : ι) : (t i).val z₁ = -(1:ℚ)/2 := by
    change ((s i).step e).val z₁ = _
    rw [F.val_step,shift₁,neg i,ev]
    norm_num
  have grade (i : ι) : (t i).a = (s i).a := by simp [t,child,F.step,ev]
  have nextPair : t b = (t a).next := by
    apply eq_of_val_grade (z := z₁)
    · change (t b).a = (t a).a+1
      rwa [grade,grade]
    · rw [next_val, half, half]
      norm_num
  have ab : a ≠ b := by intro eq; subst b; omega
  obtain ⟨f,hf⟩ : ∃ f : Bool, (t a).odd f = true := by
    cases h : (t a).odd false
    · exact ⟨true, by simpa [h] using F.odd_not (t a) false⟩
    · exact ⟨false,h⟩
  have col : child t f a = child t f b :=
    (F.step_eq_iff (fun h => ab (cl.inj bt h))).mpr (.inl ⟨nextPair,hf⟩)
  have full : Full t f := (cl.fork bt f).resolve_left (fun h => ab (cl.inj h col))
  obtain ⟨br,i,cov,j,pair⟩ := safeCover cl bt full
  let r := child t (!f)
  change B r at br
  let z₂ := (z₁-(if !f then 1 else 0))/2
  have shift₂ : 2*z₂+(if !f then 1 else 0) = z₁ := by dsimp [z₂]; ring
  have quarter (v : ι) : (r v).val z₂ = -(1:ℚ)/4 := by
    change ((t v).step (!f)).val z₂ = _
    rw [F.val_step,shift₂,half]
    split <;> norm_num
  obtain ⟨v,vi,vj⟩ := three i j
  obtain ⟨k,l,top,le,which⟩ := cov v
  change r l = (r k).hi at top
  change r j = (r i).hi at pair
  change (r k).a ≤ (r i).a at le
  have kn : k ≠ i := by
    intro eq
    have lj : l = j := cl.inj br (top.trans (by rw [eq,pair]))
    rcases which with vk | vl
    · exact vi (vk.trans eq)
    · exact vj (vl.trans lj)
  have lt : (r k).a < (r i).a := lt_of_le_of_ne le (fun he =>
    kn (cl.inj br (eq_of_val_grade he ((quarter k).trans (quarter i).symm))))
  obtain ⟨y,d,solved,de,bd,target⟩ := quarter_gap (quarter i) (quarter k) lt
  exact ⟨r,i,j,k,y,d,br,cov,pair,solved,de,bd,target⟩
end CollatzConjecture.AR

namespace CollatzConjecture.AR

open CollatzConjecture.DeterministicAffineMerger
open AffineMergerLength (T)

private def F.mval (p : F) (x : ℤ) : ℤ := 3^p.a*x + p.b

private theorem F.mval_step (p : F) (d : Bool) (x : ℤ) :
    (p.step d).mval x = T (p.mval (2*x + if d then 1 else 0)) := by
  have hr : p.mval (2*x + if d then 1 else 0) = 2*(3^p.a*x) + p.raw d := by
    unfold F.mval F.raw
    ring
  rw [hr]
  unfold F.step
  split
  · rename_i h
    simp only [F.odd, decide_eq_true_eq] at h
    rw [T_of_odd (by omega)]
    simp only [F.mval, pow_succ]
    rw [show (3:ℤ)^p.a * 3 * x = 3 * (3^p.a*x) by ring]
    omega
  · rename_i h
    simp only [F.odd, decide_eq_true_eq] at h
    rw [T_of_even (by omega)]
    simp only [F.mval]
    omega

private theorem F.merger_of_le {p q : F} (h : p.a ≤ q.a) :
    ∃ (t : ℕ) (r : ℤ), ∀ n : ℤ,
      T^[t] (p.mval (r+2^t*n)) = T^[t] (q.mval (r+2^t*n)) := by
  let k := q.a-p.a
  let c := q.b - 3^k*p.b
  have hb (x : ℤ) : q.mval x = 3^k*p.mval x + c := by
    unfold F.mval c
    rw [show q.a = k+p.a by exact (Nat.sub_add_cancel h).symm, pow_add]
    ring
  obtain ⟨t,_,b,ht⟩ := det_merger k c
  obtain ⟨u,v,hu⟩ : IsCoprime ((3:ℤ)^p.a) (2^t) :=
    IsCoprime.pow ⟨1,-1,by norm_num⟩
  refine ⟨t, u*(b-p.b), fun n => ?_⟩
  have hy : p.mval (u*(b-p.b)+2^t*n) = b + 2^t*(3^p.a*n-v*(b-p.b)) := by
    unfold F.mval
    linear_combination (b-p.b)*hu
  rw [hb,hy]
  exact (ht _).symm

private theorem F.merger (p q : F) :
    ∃ (t : ℕ) (r : ℤ), ∀ n : ℤ,
      T^[t] (p.mval (r+2^t*n)) = T^[t] (q.mval (r+2^t*n)) := by
  rcases le_total p.a q.a with h | h
  · exact F.merger_of_le h
  · obtain ⟨t,r,e⟩ := F.merger_of_le h
    exact ⟨t,r,fun n => (e n).symm⟩

private theorem F.mval_ext {p q : F} {r : ℤ}
    (h : ∀ n : ℤ, p.mval (r+n) = q.mval (r+n)) : p = q := by
  have hb := h (-r)
  have ha := h (1-r)
  simp [F.mval] at hb
  rw [show r+(1-r) = 1 by ring] at ha
  simp [F.mval,hb] at ha
  cases p; cases q
  simp_all

variable {ι : Type} {B : (ι → F) → Prop} {s : ι → F}

private theorem someFull_aux (cl : Closed B) (bs : B s) (i j : ι) (ne : i ≠ j)
    (t : ℕ) (r : ℤ)
    (hit : ∀ n : ℤ, T^[t] ((s i).mval (r+2^t*n)) = T^[t] ((s j).mval (r+2^t*n))) :
    ∃ (u : ι → F) (d : Bool), B u ∧ Full u d := by
  induction t generalizing r s with
  | zero =>
    simp only [pow_zero, one_mul, Function.iterate_zero_apply] at hit
    exact False.elim (ne (cl.inj bs (F.mval_ext hit)))
  | succ t ih =>
    obtain ⟨d,b,hb⟩ : ∃ (d : Bool) (b : ℤ), r = 2*b + if d then 1 else 0 := by
      by_cases h : r%2=0
      · exact ⟨false, r/2, by simp; omega⟩
      · exact ⟨true, r/2, by simp; omega⟩
    rcases cl.fork bs d with h | h
    · apply ih h b
      intro n
      have he : r+2^(t+1)*n = 2*(b+2^t*n) + if d then 1 else 0 := by
        rw [hb]; ring
      have hn := hit n
      rw [he,Function.iterate_succ_apply,Function.iterate_succ_apply] at hn
      simpa only [child,F.mval_step] using hn
    · exact ⟨s,d,bs,h⟩

theorem someFull [Finite ι] [Nonempty ι] (cl : Closed B) (bs : B s)
    (i j : ι) (ne : i ≠ j) : ∃ (r : ι → F) (d : Bool), B r ∧ Full r d := by
  obtain ⟨t,r,hit⟩ := F.merger (s i) (s j)
  exact someFull_aux cl bs i j ne t r hit

end CollatzConjecture.AR

namespace CollatzConjecture.AR
variable {ι : Type} [Finite ι] [Nonempty ι]
  {B : (ι → F) → Prop} {s : ι → F}

theorem no_full_tree (cl : Closed B) (three : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j)
    (bs : B s) : False := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j,ne,_⟩ := three i i
  obtain ⟨r,e,br,full⟩ := someFull cl bs j i ne
  obtain ⟨bc,h,cover,l,hi⟩ := safeCover cl br full
  let c := child r (!e)
  let x : ℚ := (-2-(c h).b)/3^(c h).a
  have probe : (c h).val x = -2 := by
    unfold F.val x
    field_simp
    ring
  obtain ⟨w⟩ := walk_exists c x (probe_den probe)
  obtain ⟨t,bt,neg,twin,odd⟩ := late cl bc cover hi probe w
  obtain ⟨u,a,b,k,y,d,bu,cov,pair,startAt,ev,large,endAt⟩ :=
    finish cl three bt neg twin (w.bit t) odd
  obtain ⟨z⟩ := walk_exists u y (probe_den startAt)
  obtain ⟨v,_,allneg,_⟩ := late cl bu cov pair startAt z
  have endneg := allneg k
  rw [z.evaluation,endAt] at endneg
  exact PairedRigidityEnd.center_avoids_neg_one ev large v endneg

/-- A finite path which only visits distinct tuples before the final step. -/
inductive Before (s : ι → F) : (ι → F) → Prop where
  | start (inj : Function.Injective s) : Before s s
  | more {r : ι → F} (pre : Before s r) (d : Bool)
      (inj : Function.Injective (child r d)) : Before s (child r d)

/-- For every tuple of at least three distinct pure ternary forms
there is a binary path on which the first merger leaves a singleton. -/
theorem singleton (three : ∀ i j : ι, ∃ k, k ≠ i ∧ k ≠ j)
    (inj : Function.Injective s) :
    ∃ r d, Before s r ∧ ¬Function.Injective (child r d) ∧
      ∃ i, ∀ j, i ≠ j → child r d i ≠ child r d j := by
  by_contra! fail
  apply no_full_tree (B:=Before s) _ three (.start inj)
  constructor
  · intro r hr
    cases hr with
    | start a => exact a
    | more _ _ a => exact a
  · intro r hr d
    by_cases h : Function.Injective (child r d)
    · exact .inl (.more hr d h)
    · exact .inr (fail r d hr h)

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter
variable {K : Type*} [Field K] {v : F → ℕ → K} {L : Filter ℕ}
set_option maxHeartbeats 1300000

def argument (p : F) (n : ℕ) : ℕ := ((3:ℤ)^p.a*(n:ℤ) + p.b).toNat

def binary (f : ℕ → Bool) (p : F) (n : ℕ) : K := if f (argument p n) then 1 else 0

/-- Only the parent start needs to be positive. -/
theorem binary_step (f : ℕ → Bool) (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (p : F) (d : Bool) :
    ∀ᶠ n : ℕ in atTop, binary (K:=K) f (p.step d) n =
      binary f p (2*n+(if d then 1 else 0)) := by
  filter_upwards [eventually_ge_atTop ((p.raw d).natAbs+1)] with n hn
  have low : (n:ℤ) ≤ 3^p.a*n := by
    have h : (1:ℤ) ≤ 3^p.a := one_le_pow₀ (by decide)
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)
  have e : argument p (2*n+(if d then 1 else 0)) =
      (2*((3:ℤ)^p.a*n)+p.raw d).toNat := by
    cases d <;> simp [argument,F.raw] <;> congr 1 <;> ring
  have pos : 0 < argument p (2*n+(if d then 1 else 0)) := by rw [e];omega
  have st : argument (p.step d) n = shortcutStep (argument p (2*n+(if d then 1 else 0))) := by
    rw [e]
    unfold F.step
    split <;> rename_i q <;> simp only [F.odd,decide_eq_true_eq] at q
    · rw [shortcutStep_of_mod_two_eq_one (by omega)]
      simp only [argument,pow_succ',mul_assoc]
      omega
    rw [shortcutStep_of_mod_two_eq_zero (by omega)]
    simp only [argument]
    omega
  unfold binary
  rw [st,←inv _ pos]

private theorem next_ne (p : F) : p ≠ p.next := by
  intro e
  have u := congrArg F.a e
  simp [F.next] at u

theorem common_zero (sep : ∀ p q : F, p ≠ q → ∃ᶠ n in L, v p n = 1 ∧ v q n = 0)
    (top : L ≤ atTop)
    (pull : ∀ d : Bool, Tendsto (fun n : ℕ => 2*n+(if d then 1 else 0)) L L)
    (step : ∀ p d, ∀ᶠ n in atTop, v (F.step p d) n = v p (2*n+(if d then 1 else 0)))
    (p q : F) : ∃ᶠ n in L, v p n = 0 ∧ v q n = 0 := by
  let Bad := fun s : Bool → F => ∀ᶠ n in L, ¬(v (s true) n = 0 ∧ v (s false) n = 0)
  have inject {s : Bool → F} (b : Bad s) : Function.Injective s := by
    have diff : s true ≠ s false := by
      intro e
      obtain ⟨n,⟨_,z⟩,no⟩ :=
        ((sep _ _ (next_ne (s true)).symm).and_eventually b).exists
      exact no ⟨z,e ▸ z⟩
    intro i j h
    cases i <;> cases j <;> first | rfl | exact (diff h).elim | exact (diff h.symm).elim
  have descend {s : Bool → F} (b : Bad s) (d : Bool) : Bad (child s d) := by
    unfold Bad
    filter_upwards [(pull d).eventually b,(step (s true) d).filter_mono top,
      (step (s false) d).filter_mono top] with n h y z
    simpa only [child,y,z] using h
  have cl : Closed Bad := ⟨inject,fun b d => .inl (descend b d)⟩
  by_contra no
  have beginBad : Bad (fun d => if d then p else q) := by
    simpa [Bad] using not_frequently.mp no
  obtain ⟨s,d,b,both⟩ := someFull (s:=fun d : Bool => if d then p else q) cl beginBad true false (by decide)
  obtain ⟨j,ne,h⟩ := both true
  exact ne (inject (descend b d) h)

/-- Ordered separation alone excludes linear dependence (no constant). -/
theorem small_linear (sep : ∀ p q : F, p ≠ q → ∃ᶠ n in L, v p n = 1 ∧ v q n = 0)
    (ι : Type) [Fintype ι] [Nonempty ι] (s : ι → F) (a : ι → K)
    (size : Fintype.card ι ≤ 2) (inj : Function.Injective s) (nz : ∀ i, a i ≠ 0) :
    ¬(∀ᶠ n in L, ∑ i, a i * v (s i) n = 0) := by
  classical
  intro rel
  have low := Fintype.card_pos (α:=ι)
  rcases (show (Finset.univ : Finset ι).card = 1 ∨
      (Finset.univ : Finset ι).card = 2 by rw [Finset.card_univ];omega) with one|two
  · obtain ⟨i,e⟩ := Finset.card_eq_one.mp one
    obtain ⟨n,⟨o,_⟩,h⟩ := ((sep _ _ (next_ne (s i))).and_eventually rel).exists
    rw [e,Finset.sum_singleton,o,mul_one] at h
    exact nz i h
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp two
  obtain ⟨n,⟨o,z⟩,h⟩ := ((sep _ _ (inj.ne ne)).and_eventually rel).exists
  rw [e,Finset.sum_pair ne,o,z,mul_one,mul_zero,add_zero] at h
  exact nz i h

/-- Drop-in small-support hypothesis for rank_closed. -/
theorem small (sep : ∀ p q : F, p ≠ q → ∃ᶠ n in L, v p n = 1 ∧ v q n = 0)
    (top : L ≤ atTop)
    (pull : ∀ d : Bool, Tendsto (fun n : ℕ => 2*n+(if d then 1 else 0)) L L)
    (step : ∀ p d, ∀ᶠ n in atTop, v (F.step p d) n = v p (2*n+(if d then 1 else 0)))
    (ι : Type) [Fintype ι] [Nonempty ι] (s : ι → F) (a : ι → K) (c : K)
    (size : Fintype.card ι ≤ 2) (inj : Function.Injective s) (nz : ∀ i, a i ≠ 0) :
    ¬(∀ᶠ n in L, c + ∑ i, a i * v (s i) n = 0) := by
  classical
  intro rel
  have z : c=0 := by
    have low := Fintype.card_pos (α:=ι)
    rcases (show (Finset.univ : Finset ι).card = 1 ∨
        (Finset.univ : Finset ι).card = 2 by rw [Finset.card_univ];omega) with one|two
    · obtain ⟨i,e⟩ := Finset.card_eq_one.mp one
      obtain ⟨n,⟨o,_⟩,h⟩ := ((common_zero sep top pull step (s i) (s i)).and_eventually rel).exists
      rwa [e,Finset.sum_singleton,o,mul_zero,add_zero] at h
    obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp two
    obtain ⟨n,⟨o,z⟩,h⟩ := ((common_zero sep top pull step (s i) (s j)).and_eventually rel).exists
    rwa [e,Finset.sum_pair ne,o,z,mul_zero,mul_zero,add_zero,add_zero] at h
  apply small_linear sep ι s a size inj nz
  simpa only [z,zero_add] using rel

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter Function

variable {K : Type*} [Field K] {v : F → ℕ → K} {L : Filter ℕ}

private def hasRelation (L : Filter ℕ) (v : F → ℕ → K) (c : K) (m : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (s : ι → F) (a : ι → K),
    Fintype.card ι = m ∧ Injective s ∧ (∀ i, a i ≠ 0) ∧
      ∀ᶠ n in L, c + ∑ i, a i * v (s i) n = 0

/-- Combine the coefficients on each fibre, removing the zero totals.
A singleton fibre with nonzero coefficient guarantees nonempty support. -/
private theorem compress {ι : Type} [Fintype ι] {s : ι → F} {a : ι → K}
    {c : K} {i : ι} (nz : a i ≠ 0) (single : ∀ j, s i = s j → i = j)
    (rel : ∀ᶠ n in L, c + ∑ j, a j * v (s j) n = 0) :
    ∃ m ≤ (Finset.univ.image s).card, hasRelation L v c m := by
  classical
  let tot := fun p : F => ∑ j with s j = p, a j
  let S := Finset.univ.image s
  let A := S.filter fun p => tot p ≠ 0
  have one : tot (s i) = a i := by
    have h : (Finset.univ.filter fun j => s j = s i) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun e => (single j e.symm).symm, fun e => congrArg s e⟩
    simp [tot,h]
  have member : s i ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem s (Finset.mem_univ i), one ▸ nz⟩
  refine ⟨A.card,Finset.card_le_card (Finset.filter_subset _ _),
    ↥A,inferInstance,⟨⟨_,member⟩⟩,Subtype.val,fun p => tot p.val,
    Fintype.card_coe A,Subtype.val_injective,fun p => (Finset.mem_filter.mp p.property).2,?_⟩
  filter_upwards [rel] with n hn
  have agg : (∑ p ∈ S, tot p * v p n) = ∑ j, a j * v (s j) n := by
    have h : ∀ j ∈ (Finset.univ : Finset ι), s j ∈ S :=
      fun j hj => Finset.mem_image_of_mem _ hj
    rw [← Finset.sum_fiberwise_of_maps_to h (fun j => a j * v (s j) n)]
    apply Finset.sum_congr rfl
    intro p _
    unfold tot
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  have keep : (∑ p ∈ A, tot p * v p n) = ∑ p ∈ S, tot p * v p n := by
    apply Finset.sum_filter_of_ne
    intro p _ h e
    exact h (by rw [e,zero_mul])
  rw [Finset.sum_coe_sort A (fun p => tot p * v p n),keep,agg]
  exact hn

private theorem three {ι : Type} [Fintype ι] (h : ¬ Fintype.card ι ≤ 2) (i j : ι) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  by_contra! no
  have sub : Finset.univ ⊆ ({i,j} : Finset ι) := by
    intro k _
    by_cases e : k = i
    · simp [e]
    · simp [no k e]
  apply h
  rw [← Finset.card_univ]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le i {j}).trans (by simp))

/-- A single nontrivial affine dependence on distinct forms gives a
nonempty closed family of injective states on at least three indices. -/
theorem rank_closed (top : L ≤ atTop)
    (stable : ∀ d : Bool, Tendsto (fun n : ℕ => 2*n+(if d then 1 else 0)) L L)
    (step : ∀ p d, ∀ᶠ n in atTop, v (F.step p d) n = v p (2*n+(if d then 1 else 0)))
    (small : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (s : ι → F) (a : ι → K) (c : K),
      Fintype.card ι ≤ 2 → Injective s → (∀ i, a i ≠ 0) →
        ¬(∀ᶠ n in L, c + ∑ i, a i * v (s i) n = 0))
    {ι : Type} [Fintype ι] {s : ι → F} {a : ι → K} {c : K} (inj : Injective s)
    (nz : ∃ i, a i ≠ 0) (rel : ∀ᶠ n in L, c + ∑ i, a i * v (s i) n = 0) :
    ∃ (J : Type) (_ : Fintype J) (B : (J → F) → Prop) (r : J → F),
      Nonempty J ∧ (∀ i j : J, ∃ k, k ≠ i ∧ k ≠ j) ∧ Closed B ∧ B r := by
  classical
  obtain ⟨i,hi⟩ := nz
  obtain ⟨m,_,hm⟩ := compress hi (fun _ e => inj e) rel
  have ex : ∃ n, hasRelation L v c n := ⟨m,hm⟩
  obtain ⟨J,inst,ne,r,b,card,ir,nb,dep⟩ := Nat.find_spec ex
  let B := fun q : J → F => Injective q ∧ ∀ᶠ n in L, c + ∑ j, b j * v (q j) n = 0
  have size : ¬ Fintype.card J ≤ 2 := fun h => small J r b c h ir nb dep
  refine ⟨J,inst,B,r,ne,three size,⟨fun h => h.1,?_⟩,ir,dep⟩
  intro q h d
  have child_dep : ∀ᶠ n in L, c + ∑ j, b j * v (child q d j) n = 0 := by
    have moves : ∀ᶠ n in L, ∀ j, v (child q d j) n = v (q j) (2*n+(if d then 1 else 0)) :=
      eventually_all.mpr (fun j => (step (q j) d).filter_mono top)
    filter_upwards [(stable d).eventually h.2,moves] with n hn e
    simpa only [e] using hn
  by_cases good : Injective (child q d)
  · exact .inl ⟨good,child_dep⟩
  right
  intro k
  by_contra! no
  have single : ∀ j, child q d k = child q d j → k = j :=
    fun j e => by_contra (fun n => no j n e)
  obtain ⟨z,hz,rz⟩ := compress (nb k) single child_dep
  have bound := Nat.find_min' ex rz
  have le : (Finset.univ.image (child q d)).card ≤ (Finset.univ : Finset J).card :=
    Finset.card_image_le
  have eq : (Finset.univ.image (child q d)).card = (Finset.univ : Finset J).card := by
    rw [Finset.card_univ,card] at le ⊢
    omega
  have image_inj := Finset.card_image_iff.mp eq
  exact good (fun _ _ e => image_inj (Finset.mem_univ _) (Finset.mem_univ _) e)
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter
variable {K : Type*} [Field K] {v : F → ℕ → K} {L : Filter ℕ}

/-- Full affine rank from just the two-column orientations. -/
theorem full_rank
    (sep : ∀ p q : F, p ≠ q → ∃ᶠ n in L, v p n = 1 ∧ v q n = 0)
    (top : L ≤ atTop)
    (pull : ∀ d : Bool, Tendsto (fun n : ℕ => 2*n+(if d then 1 else 0)) L L)
    (step : ∀ p d, ∀ᶠ n in atTop, v (F.step p d) n = v p (2*n+(if d then 1 else 0)))
    {ι : Type} [Fintype ι] {s : ι → F} {a : ι → K} {c : K}
    (inj : Function.Injective s) (nz : ∃ i, a i ≠ 0) :
    ∃ᶠ n in L, c + ∑ i, a i * v (s i) n ≠ 0 := by
  intro h
  simp only [not_not] at h
  obtain ⟨J,inst,B,r,non,three,cl,bs⟩ :=
    rank_closed top pull step (small sep top pull step) inj nz h
  exact no_full_tree cl three bs

theorem missing_orientation (f : ℕ → Bool) (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (top : L ≤ atTop)
    (pull : ∀ d : Bool, Tendsto (fun n : ℕ => 2*n+(if d then 1 else 0)) L L)
    {ι : Type} [Fintype ι] {s : ι → F} {a : ι → K} {c : K}
    (inj : Function.Injective s) (nz : ∃ i, a i ≠ 0)
    (rel : ∀ᶠ n in L, c + ∑ i, a i * binary f (s i) n = 0) :
    ∃ p q : F, p ≠ q ∧ ∀ᶠ n in L, ¬(f (argument p n) = true ∧ f (argument q n) = false) := by
  by_contra h
  have sep : ∀ p q : F, p ≠ q → ∃ᶠ n in L,
      binary (K:=K) f p n = 1 ∧ binary (K:=K) f q n = 0 := by
    intro p q ne
    have hf : ∃ᶠ n in L, f (argument p n)=true ∧ f (argument q n)=false :=
      fun miss => h ⟨p,q,ne,miss⟩
    exact hf.mono (fun n hn => by simp [binary,hn.1,hn.2])
  obtain ⟨_,n,h₀⟩ := ((full_rank (c:=c) sep top pull (binary_step f inv) inj nz).and_eventually rel).exists
  exact n h₀

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter

/-- The form reached by applying one shortcut step for each factor of two in the slope. -/
def col : ℕ → ℤ → F
  | 0, r => ⟨0, r⟩
  | k+1, r => (col k r).step false

@[simp] theorem col_zero (r : ℤ) : col 0 r = ⟨0, r⟩ := rfl

private theorem bit_step (f : ℕ → Bool) (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (p : F) : ∀ᶠ n : ℕ in atTop, f (argument p (2*n)) = f (argument (p.step false) n) := by
  filter_upwards [binary_step (K := ℚ) f inv p false] with n hn
  simp only [Bool.false_eq_true, ite_false, add_zero, binary] at hn
  cases h₁ : f (argument p (2*n)) <;> cases h₂ : f (argument (p.step false) n) <;>
    simp_all

theorem col_eval_int (f : ℕ → Bool) (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (k : ℕ) (r : ℤ) : ∀ᶠ n : ℕ in atTop,
      f (((2:ℤ)^k*(n:ℤ)+r).toNat) = f (argument (col k r) n) := by
  induction k with
  | zero => simp [argument,col]
  | succ k ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp ih
    filter_upwards [eventually_ge_atTop N,bit_step f inv (col k r)] with n hn step
    have h := hN (2*n) (by omega)
    simp only [Nat.cast_mul,Nat.cast_ofNat] at h
    rw [pow_succ,mul_assoc]
    exact h.trans step

theorem col_eval (f : ℕ → Bool) (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (k r : ℕ) : ∀ᶠ n : ℕ in atTop, f (2^k*n+r) = f (argument (col k r) n) := by
  filter_upwards [col_eval_int f inv k (r:ℤ)] with n hn
  have e : (2:ℤ)^k*n+r = ((2^k*n+r : ℕ):ℤ) := by push_cast; rfl
  simpa only [e,Int.toNat_natCast] using hn

theorem argument_eventually_pos (p : F) : ∀ᶠ n : ℕ in atTop, 0 < argument p n := by
  filter_upwards [eventually_ge_atTop (p.b.natAbs+1)] with n hn
  have h : (1:ℤ) ≤ 3^p.a := one_le_pow₀ (by decide)
  have lo : (n:ℤ) ≤ 3^p.a*n := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h (Int.natCast_nonneg n)
  unfold argument
  omega

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter
open scoped Classical

noncomputable def gaps (S : Set ℕ) (k : ℕ) : Finset ℕ :=
  (Finset.Ico (2^k) (2*2^k)).filter fun n => n ∉ S

theorem mem_gaps {S : Set ℕ} {k n : ℕ} :
    n ∈ gaps S k ↔ (2^k ≤ n ∧ n < 2*2^k) ∧ n ∉ S := by
  simp only [gaps,Finset.mem_filter,Finset.mem_Ico]

private theorem gaps_inter (S T : Set ℕ) (k : ℕ) :
    (gaps (S ∩ T) k).card ≤ (gaps S k).card + (gaps T k).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro n
  simp only [mem_gaps,Set.mem_inter_iff,Finset.mem_union]
  tauto

/-- Membership means the complementary count is o(2^k/k^b) for every b. -/
def sparse : Filter ℕ where
  sets := {S | ∀ b c : ℕ, ∀ᶠ k : ℕ in atTop, c*k^b*(gaps S k).card ≤ 2^k}
  univ_sets := by
    intro b c
    exact Eventually.of_forall (fun k => by simp [gaps])
  sets_of_superset := by
    intro S T h st b c
    filter_upwards [h b c] with k hk
    apply le_trans _ hk
    apply Nat.mul_le_mul_left
    apply Finset.card_le_card
    intro n hn
    obtain ⟨a,b⟩ := mem_gaps.mp hn
    exact mem_gaps.mpr ⟨a,fun sn => b (st sn)⟩
  inter_sets := by
    intro S T h g b c
    filter_upwards [h b (2*c),g b (2*c)] with k hs ht
    apply le_trans (Nat.mul_le_mul_left _ (gaps_inter S T k))
    rw [Nat.mul_add]
    rw [mul_assoc,mul_assoc] at hs ht
    rw [mul_assoc,mul_assoc c]
    omega

theorem mem_sparse {S : Set ℕ} :
    S ∈ sparse ↔ ∀ b c : ℕ, ∀ᶠ k : ℕ in atTop, c*k^b*(gaps S k).card ≤ 2^k :=
  Iff.rfl

theorem sparse_top : sparse ≤ atTop := by
  intro S h
  obtain ⟨N,hN⟩ := mem_atTop_sets.mp h
  apply mem_sparse.mpr
  intro b c
  filter_upwards [eventually_ge_atTop N] with k hk
  have em : gaps S k = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro n hn
    obtain ⟨⟨a,_⟩,z⟩ := mem_gaps.mp hn
    exact z (hN n (le_trans hk (le_trans Nat.lt_two_pow_self.le a)))
  simp [em]

private theorem shift_gaps (d : Bool) (S : Set ℕ) (k : ℕ) :
    (gaps ((fun n : ℕ => 2*n+(if d then 1 else 0)) ⁻¹' S) k).card ≤
    (gaps S (k+1)).card := by
  apply Finset.card_le_card_of_injOn (fun n => 2*n+(if d then 1 else 0))
  · intro n hn
    obtain ⟨⟨a,b⟩,c⟩ := mem_gaps.mp hn
    apply mem_gaps.mpr
    refine ⟨?_,c⟩
    rw [pow_succ']
    split <;> dsimp only <;> omega
  · intro i _ j _ h
    dsimp only at h
    omega

theorem sparse_stable (d : Bool) :
    Tendsto (fun n : ℕ => 2*n+(if d then 1 else 0)) sparse sparse := by
  apply tendsto_def.mpr
  intro S h
  apply mem_sparse.mpr
  intro b c
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mem_sparse.mp h b (2*c))
  filter_upwards [eventually_ge_atTop N] with k hk
  have a := hN (k+1) (by omega)
  rw [pow_succ',mul_assoc,mul_assoc] at a
  apply le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.le_succ k) b)) (shift_gaps d S k))
  rw [mul_assoc]
  exact Nat.le_of_mul_le_mul_left a (by decide)

theorem sparse_bound {S : Set ℕ} (h : S ∈ sparse) (b : ℕ) :
    ∃ N ≥ 2, ∀ k : ℕ, N ≤ k → k^b*(gaps S k).card ≤ 2^k := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (mem_sparse.mp h b 1)
  refine ⟨max N 2,le_max_right _ _,fun k hk => ?_⟩
  simpa using hN k (le_trans (le_max_left N 2) hk)

/-- Equivalently, for each exponent one may allow an arbitrary fixed
constant in the bound on sufficiently late octaves. -/
theorem sparse_of_bound {S : Set ℕ}
    (h : ∀ b : ℕ, ∃ C : ℕ, ∀ᶠ k : ℕ in atTop, k^b*(gaps S k).card ≤ C*2^k) :
    S ∈ sparse := by
  apply mem_sparse.mpr
  intro b c
  obtain ⟨C,hC⟩ := h (b+1)
  filter_upwards [hC,eventually_ge_atTop (c*C+1)] with k hk low
  apply Nat.le_of_mul_le_mul_left (c:=k) _ (by omega)
  calc
    _ = c*(k^(b+1)*(gaps S k).card) := by rw [pow_succ]; ring
    _ ≤ c*(C*2^k) := Nat.mul_le_mul_left _ hk
    _ ≤ k*2^k := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter

private theorem gaps_avoid (P : ℕ → Prop) [DecidablePred P] (k : ℕ) :
    gaps {n | ¬P n} k = (Finset.Ico (2^k) (2*2^k)).filter P := by
  ext n
  simp only [mem_gaps,Set.mem_ofPred_eq,not_not,Finset.mem_filter,Finset.mem_Ico]

theorem sparse_log {P : ℕ → Prop} [DecidablePred P]
    (h : ¬(∃ᶠ n in sparse, P n)) (B : ℕ) :
    ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
      (((Finset.Ico (2^k) (2*2^k)).filter P).card : ℝ) ≤
        (2^k : ℝ)/(Real.log ((2^k : ℕ) : ℝ))^B := by
  have av : {n | ¬P n} ∈ sparse := not_not.mp h
  obtain ⟨k₀,h₀,ha⟩ := sparse_bound av B
  refine ⟨k₀,h₀,fun k hk => ?_⟩
  have pos : 0 < (k:ℝ)*Real.log 2 :=
    mul_pos (by exact_mod_cast (show 0 < k by omega)) (Real.log_pos (by norm_num))
  have up : (k:ℝ)*Real.log 2 ≤ k :=
    mul_le_of_le_one_right (by positivity)
      (by linarith [Real.log_le_sub_one_of_pos (show 0 < (2:ℝ) by norm_num)])
  rw [←gaps_avoid, Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
  apply (le_div_iff₀ (pow_pos pos B)).mpr
  rw [mul_comm]
  apply le_trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ pos.le up B) (by positivity))
  exact_mod_cast ha k hk

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter
open scoped Classical
noncomputable section

private def smallMiss (s : Set ℕ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X →
    (((Finset.Icc 1 X).filter (fun n => n ∉ s)).card : ℝ) ≤ C * (X:ℝ) ^ (1-ε)

private theorem smallMiss_nonneg {s : Set ℕ} (h : smallMiss s) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
    (((Finset.Icc 1 X).filter (fun n => n ∉ s)).card : ℝ) ≤ C * (X:ℝ) ^ (1-ε) := by
  obtain ⟨ε, hε, C, hC⟩ := h
  exact ⟨ε,hε,max C 0,le_max_right _ _,fun X hX =>
    (hC X hX).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩

private theorem smallMiss_inter {s t : Set ℕ} (hs : smallMiss s) (ht : smallMiss t) :
    smallMiss (s ∩ t) := by
  obtain ⟨ε, hε, C, hC, h₁⟩ := smallMiss_nonneg hs
  obtain ⟨δ, hδ, D, hD, h₂⟩ := smallMiss_nonneg ht
  refine ⟨min ε δ, lt_min hε hδ, C+D, ?_⟩
  intro X hX
  have hX' : 1 ≤ (X:ℝ) := by exact_mod_cast hX
  have inc : ((Finset.Icc 1 X).filter (fun n => n ∉ s ∩ t)) ⊆
      ((Finset.Icc 1 X).filter (fun n => n ∉ s)) ∪
      ((Finset.Icc 1 X).filter (fun n => n ∉ t)) := by
    intro n hn
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
    apply Finset.mem_union.mpr
    by_cases h : n ∈ s
    · exact Or.inr (Finset.mem_filter.mpr ⟨hn, fun ht => hn' ⟨h,ht⟩⟩)
    · exact Or.inl (Finset.mem_filter.mpr ⟨hn,h⟩)
  have bound := Nat.cast_le (α := ℝ) |>.mpr
    ((Finset.card_le_card inc).trans (Finset.card_union_le _ _))
  rw [Nat.cast_add] at bound
  rw [add_mul]
  convert bound.trans (add_le_add
    ((h₁ X hX).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX' (sub_le_sub_left (min_le_left ε δ) 1)) hC))
    ((h₂ X hX).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hX' (sub_le_sub_left (min_le_right ε δ) 1)) hD))) using 1
  congr 3

def L : Filter ℕ where
  sets := {s | smallMiss s}
  univ_sets := by
    refine ⟨1, one_pos, 0, ?_⟩
    intro X hX
    simp
  sets_of_superset := by
    intro s t hs hst
    obtain ⟨ε, hε, C, hC⟩ := hs
    refine ⟨ε,hε,C,?_⟩
    intro X hX
    apply le_trans _ (hC X hX)
    apply Nat.cast_le.mpr
    apply Finset.card_le_card
    intro n hn
    obtain ⟨hn, hn'⟩ := Finset.mem_filter.mp hn
    exact Finset.mem_filter.mpr ⟨hn, fun h => hn' (hst h)⟩
  inter_sets := smallMiss_inter

instance L_neBot : L.NeBot := by
  rw [neBot_iff]
  intro h
  have hem : (∅ : Set ℕ) ∈ L := by rw [h]; simp
  obtain ⟨ε,hε,C,hC,hh⟩ := smallMiss_nonneg hem
  obtain ⟨X,hX⟩ := exists_nat_gt (C ^ ε⁻¹)
  have xp : 0 < (X:ℝ) := lt_of_le_of_lt (by positivity) hX
  have hbound := hh X (by exact_mod_cast (Nat.cast_pos.mp xp))
  simp [Nat.card_Icc] at hbound
  have gt := Real.rpow_lt_rpow (by positivity) hX hε
  rw [← Real.rpow_mul hC, inv_mul_cancel₀ hε.ne', Real.rpow_one] at gt
  have bad := mul_lt_mul_of_pos_right gt (Real.rpow_pos_of_pos xp (1-ε))
  rw [← Real.rpow_add xp, add_sub_cancel, Real.rpow_one] at bad
  exact (not_lt_of_ge hbound) bad

end
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open AffineCriterion Filter

def hartForm (p : F) : AffineForm := ⟨3^p.a,p.b,by positivity⟩

theorem hart_norm (p : F) : (hartForm p).norm = hartForm p := by
  have h : (hartForm p).a % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
  conv_lhs => unfold AffineForm.norm
  rw [dite_eq_right (by omega)]

theorem hart_distinct {p q : F} (ne : p≠q) : (hartForm p).norm ≠ (hartForm q).norm := by
  rw [hart_norm,hart_norm]
  intro e
  have g : (3:ℕ)^p.a = 3^q.a := congrArg AffineForm.a e
  have v : p.a=q.a := Nat.pow_right_injective (by decide : 2 ≤ 3) g
  have b : p.b=q.b := congrArg AffineForm.b e
  cases p
  cases q
  simp_all

theorem hart_eval (p : F) (n : ℕ) : (hartForm p).evalNat n = argument p n := by
  change (((3^p.a:ℕ):ℤ)*(n:ℤ)+p.b).toNat = ((3:ℤ)^p.a*(n:ℤ)+p.b).toNat
  rw [Nat.cast_pow,Nat.cast_ofNat]

theorem missing_rare {p q : F}
    (h : ∀ᶠ n in sparse, ¬(reachesOneBool (argument p n) = true ∧
      reachesOneBool (argument q n) = false)) (b : ℕ) :
    RareOrientDyadic reachesOneBool (hartForm p) (hartForm q) true false b := by
  have gone : ¬(∃ᶠ n in sparse, reachesOneBool ((hartForm p).evalNat n) = true ∧
      reachesOneBool ((hartForm q).evalNat n) = false) :=
    fun hit => hit (by simpa only [hart_eval] using h)
  exact sparse_log gone b

theorem inv : ∀ n, 0 < n → reachesOneBool n = reachesOneBool (shortcutStep n) :=
  fun n hn => (reachesOneBool_finDefect n hn).symm

theorem open_steps_of_affine_dependence
    (hpred : PositiveUnitPredecessorMass) {K : Type*} [Field K]
    {ι : Type} [Fintype ι] {s : ι → F} {a : ι → K} {c : K}
    (inj : Function.Injective s) (nz : ∃ i, a i ≠ 0)
    (rel : ∀ᶠ n in sparse, c + ∑ i, a i * binary reachesOneBool (s i) n = 0) :
    NoNontrivialCycle ∧ NoDivergentOrbit := by
  obtain ⟨p,q,ne,h⟩ := missing_orientation reachesOneBool inv sparse_top sparse_stable inj nz rel
  obtain ⟨b,applyHart,_⟩ :=
    collatz_of_affine_rare_orientation hpred (hartForm p) (hartForm q) (hart_distinct ne)
  exact applyHart (missing_rare h b)
end CollatzConjecture.AR
