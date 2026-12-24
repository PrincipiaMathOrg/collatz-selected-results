import SelectedResults.Proofs.SignedMergers.AffinePair
import SelectedResults.Proofs.SignedMergers.PairSurvival
import SelectedResults.Proofs.SignedMergers.WordPotential

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.PreparedDyadicPhases`
`Collatz.Community.Ledger.PreparedQuotientPhase`
`Collatz.Community.Ledger.SymbolicFiniteFailureNow`
`Collatz.Community.Ledger.SymbolicFiniteWordMassNow`
`Collatz.Community.Ledger.SymbolicPreparedFailureMassNow`
`Collatz.Community.Ledger.PreparedAffineLinear`
`Collatz.Community.Ledger.PreparedActualTailNow`
-/

section
namespace CollatzConjecture.PreparedDyadicPhases
set_option maxRecDepth 8000
set_option maxHeartbeats 4000000

private theorem pow_even (m : ℕ) : (2:ℕ)^(m+1)=2*2^m := by
  rw [pow_succ]
  ring

/-- Lifting the order of any base with exact 2-adic valuation three
of its difference from one. -/
theorem dyadic_power (A z : ℕ) (hA : A=1+8*z) (hz : z%2=1) (m : ℕ) :
    ∃ w : ℕ, w%2=1 ∧ A^(2^m)=1+2^(m+3)*w := by
  induction m with
  | zero => exact ⟨z,hz,by simpa using hA⟩
  | succ m ih =>
    obtain ⟨w,hw,he⟩ := ih
    refine ⟨w+2^(m+2)*w*w,?_,?_⟩
    · have h : (2:ℕ)^(m+2)*w*w=2*(2^(m+1)*w*w) := by
        rw [show m+2=m+1+1 by omega,pow_even]
        ring
      rw [h]
      omega
    · rw [pow_succ (2:ℕ) m,pow_mul,he]
      rw [show m+1+3=(m+3)+1 by omega,pow_even]
      rw [show m+3=(m+2)+1 by omega,pow_even]
      ring

theorem periodic_power (A P M z : ℕ) (h : A^P=1+M*z) (v : ℕ) :
    ∃ w : ℕ, A^(P*v)=1+M*w := by
  induction v with
  | zero => exact ⟨0,by simp⟩
  | succ v ih =>
    obtain ⟨w,hw⟩ := ih
    refine ⟨w+z+M*w*z,?_⟩
    rw [Nat.mul_succ,pow_add,hw,h]
    ring

end CollatzConjecture.PreparedDyadicPhases
end

section
namespace CollatzConjecture.PreparedQuotientPhase
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

private theorem odd_power (A : ℤ) (ha : A%2=1) (k : ℕ) :
    A^k%2=1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,Int.mul_emod,ih,ha];decide

/-- A quotient by the exact fixed dyadic prefix changes its next bit
when the corresponding parameter bit is toggled. No trajectory
search, exponent truncation or random-distribution hypothesis. -/
theorem quotient_delta (A z X m : ℕ) (C : ℤ) (f : ℕ → ℤ)
    (hA : A=1+8*z) (hz : z%2=1) (hX : X%2=1)
    (hf : ∀ v : ℕ, (2:ℤ)^(m+3)*f v=(X:ℤ)*(A:ℤ)^(2^m*v)+C)
    (i v : ℕ) :
    ∃ u : ℤ, u%2=1 ∧ f (v+2^i)=f v+2^i*u := by
  obtain ⟨w,hw,hp⟩ := PreparedDyadicPhases.dyadic_power A z hA hz (m+i)
  have hp' : (A:ℤ)^(2^(m+i))=1+2^(m+i+3)*(w:ℤ) := by exact_mod_cast hp
  have hA' : (A:ℤ)%2=1 := by
    have h : A%2=1 := by omega
    exact_mod_cast h
  have hX' : (X:ℤ)%2=1 := by exact_mod_cast hX
  have hw' : (w:ℤ)%2=1 := by exact_mod_cast hw
  let u : ℤ := (X:ℤ)*(A:ℤ)^(2^m*v)*(w:ℤ)
  refine ⟨u,?_,?_⟩
  · dsimp [u]
    have hprod : ((X:ℤ)*(A:ℤ)^(2^m*v))%2=1 := by
      rw [Int.mul_emod,hX',odd_power _ hA']
      decide
    rw [Int.mul_emod,hprod,hw']
    decide
  · have h1 := hf (v+2^i)
    have h2 := hf v
    rw [show (2:ℕ)^m*(v+2^i)=2^m*v+2^(m+i) by rw [Nat.mul_add,pow_add],
      pow_add (A:ℤ) (2^m*v) (2^(m+i)),hp'] at h1
    have hp2 : (2:ℤ)^(m+i+3)=2^(m+3)*2^i := by
      rw [←pow_add]
      congr 1 <;> omega
    rw [hp2] at h1
    have h3 : (2:ℤ)^(m+3)*f (v+2^i)=(2:ℤ)^(m+3)*(f v+2^i*u) := by
      dsimp [u]
      linear_combination h1-h2
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) h3

/-- Iterated bitwise inversion of any integer-valued map with this
exact dyadic difference condition. -/
theorem lift_base (f : ℕ → ℤ)
    (delta : ∀ i v : ℕ, ∃ u : ℤ, u%2=1 ∧ f (v+2^i)=f v+2^i*u)
    (r : ℤ) (H : ℕ) :
    ∃ s : ℕ, ∃ k : ℤ, s<2^H ∧ f s=r+2^H*k := by
  induction H with
  | zero => exact ⟨0,f 0-r,by decide,by norm_num <;> ring⟩
  | succ H ih =>
    obtain ⟨s,k,hs,hk⟩ := ih
    by_cases he : k%2=0
    · refine ⟨s,k/2,by rw [pow_succ];omega,?_⟩
      have hh : 2*(k/2)=k := by omega
      rw [hk,pow_succ,show (2:ℤ)^H*2*(k/2)=2^H*(2*(k/2)) by ring,hh]
    · obtain ⟨u,hu,hdu⟩ := delta H s
      refine ⟨s+2^H,(k+u)/2,by rw [pow_succ];omega,?_⟩
      have hh : 2*((k+u)/2)=k+u := by omega
      rw [hdu,hk,pow_succ,show (2:ℤ)^H*2*((k+u)/2)=2^H*(2*((k+u)/2)) by ring,hh]
      ring

end CollatzConjecture.PreparedQuotientPhase
end

section
namespace CollatzConjecture.SymbolicFiniteFailureNow
open Function SymbolicAffineFairBits
open SymbolicAffineMerger (step)
set_option maxHeartbeats 6000000
set_option maxRecDepth 5000

theorem absorbed_meeting (s : State) (x : ℤ) (w : List Bool)
    (hf : follows s x w) (h : trace s w=(0,0)) :
    step^[w.length] x=step^[w.length] (other s x) := by
  have hp := terminal_pair s x w hf
  rw [h] at hp
  simp only [other,pow_zero,one_mul,add_zero] at hp
  rcases hp with ⟨h1,h2⟩|⟨h1,h2⟩ <;> exact h1.trans h2.symm

def Delta (f : ℕ → ℤ) : Prop :=
  ∀ i v : ℕ, ∃ u : ℤ, u%2=1 ∧ f (v+2^i)=f v+2^i*u

theorem delta_stride (f : ℕ → ℤ) (delta : Delta f) (H v n : ℕ) :
    ∃ u : ℤ, u%2=(n:ℤ)%2 ∧ f (v+2^H*n)=f v+2^H*u := by
  induction n with
  | zero => exact ⟨0,by simp,by simp⟩
  | succ n ih =>
    obtain ⟨u,hu,hfu⟩ := ih
    obtain ⟨z,hz,hfz⟩ := delta H (v+2^H*n)
    refine ⟨u+z,?_,?_⟩
    · push_cast
      omega
    · rw [Nat.mul_succ,←Nat.add_assoc,hfz,hfu]
      ring

private theorem delta_small (f : ℕ → ℤ) (delta : Delta f) (H : ℕ) (a b : ℕ)
    (ha : a<2^H) (hb : b<2^H) (h : ∃ z : ℤ, f a=f b+2^H*z) : a=b := by
  induction H generalizing a b with
  | zero => simp at ha hb; omega
  | succ H ih =>
    let M : ℕ := 2^H
    have hM : 0<M := by dsimp [M];positivity
    have ha0 : a%M<M := Nat.mod_lt _ hM
    have hb0 : b%M<M := Nat.mod_lt _ hM
    have ha1 : a%M+M*(a/M)=a := Nat.mod_add_div a M
    have hb1 : b%M+M*(b/M)=b := Nat.mod_add_div b M
    obtain ⟨u,hu,hfu⟩ := delta_stride f delta H (a%M) (a/M)
    obtain ⟨v,hv,hfv⟩ := delta_stride f delta H (b%M) (b/M)
    change f (a%M+M*(a/M))=f (a%M)+2^H*u at hfu
    change f (b%M+M*(b/M))=f (b%M)+2^H*v at hfv
    rw [ha1] at hfu
    rw [hb1] at hfv
    obtain ⟨z,hz⟩ := h
    rw [pow_succ] at hz
    have hab : a%M=b%M := ih _ _ ha0 hb0 ⟨v+2*z-u,by
      linear_combination hz-hfu+hfv⟩
    rw [hab] at hfu
    have he : (2:ℤ)^H*(u-v-2*z)=0 := by linear_combination hz-hfu+hfv
    have hh : u-v-2*z=0 := (mul_eq_zero.mp he).resolve_left (by positivity)
    have hp : ((a/M:ℕ):ℤ)%2=((b/M:ℕ):ℤ)%2 := by omega
    have ha2 : a/M<2 := (Nat.div_lt_iff_lt_mul hM).2 (by simpa [M,pow_succ,Nat.mul_comm] using ha)
    have hb2 : b/M<2 := (Nat.div_lt_iff_lt_mul hM).2 (by simpa [M,pow_succ,Nat.mul_comm] using hb)
    have haI : ((a/M:ℕ):ℤ)<2 := by exact_mod_cast ha2
    have hbI : ((b/M:ℕ):ℤ)<2 := by exact_mod_cast hb2
    have hab2 : a/M=b/M := by
      rw [Int.emod_eq_of_lt (Int.ofNat_nonneg _) haI,Int.emod_eq_of_lt (Int.ofNat_nonneg _) hbI] at hp
      exact_mod_cast hp
    calc
      a = a%M+M*(a/M) := ha1.symm
      _ = b%M+M*(b/M) := by rw [hab,hab2]
      _ = b := hb1

theorem delta_residue_iff (f : ℕ → ℤ) (delta : Delta f) (H a b : ℕ) :
    (∃ z : ℤ, f a=f b+2^H*z) ↔ a%2^H=b%2^H := by
  let M : ℕ := 2^H
  have hM : 0<M := by dsimp [M];positivity
  have ha1 : a%M+M*(a/M)=a := Nat.mod_add_div a M
  have hb1 : b%M+M*(b/M)=b := Nat.mod_add_div b M
  obtain ⟨u,hu,hfu⟩ := delta_stride f delta H (a%M) (a/M)
  obtain ⟨v,hv,hfv⟩ := delta_stride f delta H (b%M) (b/M)
  change f (a%M+M*(a/M))=f (a%M)+2^H*u at hfu
  change f (b%M+M*(b/M))=f (b%M)+2^H*v at hfv
  rw [ha1] at hfu
  rw [hb1] at hfv
  change _ ↔ a%M=b%M
  constructor
  · rintro ⟨z,hz⟩
    exact delta_small f delta H _ _ (Nat.mod_lt _ hM) (Nat.mod_lt _ hM)
      ⟨v+z-u,by linear_combination hz-hfu+hfv⟩
  · intro hr
    refine ⟨u-v,?_⟩
    rw [hr] at hfu
    linear_combination hfu-hfv

theorem odd_stride (f : ℕ → ℤ) (delta : Delta f) (v N : ℕ) (hN : N%2=1) :
    Delta (fun i => f (v+N*i)) := by
  intro H i
  obtain ⟨u,hu,hfu⟩ := delta_stride f delta H (v+N*i) N
  have hN' : (N:ℤ)%2=1 := by exact_mod_cast hN
  refine ⟨u,hu.trans hN',?_⟩
  change f (v+N*(i+2^H))=f (v+N*i)+2^H*u
  rw [show v+N*(i+2^H)=v+N*i+2^H*N by ring]
  exact hfu

end CollatzConjecture.SymbolicFiniteFailureNow
end

section
namespace CollatzConjecture.SymbolicFiniteWordMassNow
open SymbolicAffineFairBits SymbolicSurvivalDirectNow Classical
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000

def words : ℕ → Finset (List Bool)
  | 0 => {[]}
  | H+1 => (words H).image (List.cons false) ∪ (words H).image (List.cons true)

theorem mem_words (H : ℕ) (w : List Bool) : w∈words H ↔ w.length=H := by
  induction H generalizing w with
  | zero => simp [words]
  | succ H ih =>
    cases w with
    | nil => simp [words]
    | cons b w => cases b <;> simp [words,ih]

private theorem disj_heads (A B : Finset (List Bool)) :
    Disjoint (A.image (List.cons false)) (B.image (List.cons true)) := by
  apply Finset.disjoint_left.mpr
  intro w hw hv
  obtain ⟨u,_,rfl⟩ := Finset.mem_image.mp hw
  obtain ⟨v,_,he⟩ := Finset.mem_image.mp hv
  simp at he

private theorem card_cons (A : Finset (List Bool)) (b : Bool) :
    (A.image (List.cons b)).card=A.card := by
  apply Finset.card_image_of_injective
  intro u v h
  simpa using h

theorem words_card (H : ℕ) : (words H).card=2^H := by
  induction H with
  | zero => simp [words]
  | succ H ih =>
    rw [words,Finset.card_union_of_disjoint (disj_heads _ _),card_cons,card_cons,ih,pow_succ]
    omega

def badWords (s : State) (H : ℕ) : Finset (List Bool) :=
  (words H).filter (fun w => trace s w≠(0,0))

theorem mem_bad (s : State) (H : ℕ) (w : List Bool) :
    w∈badWords s H ↔ w.length=H ∧ trace s w≠(0,0) := by
  simp [badWords,mem_words]

@[simp] theorem absorb_next (b : Bool) : next (0,0) b=(0,0) := by
  cases b <;> norm_num [next]

theorem absorb_trace (w : List Bool) : trace (0,0) w=(0,0) := by
  induction w with
  | nil => rfl
  | cons b w ih => simpa [trace] using ih

theorem bad_absorb (H : ℕ) : badWords (0,0) H=∅ := by
  ext w
  simp [mem_bad,absorb_trace]

theorem bad_succ (s : State) (H : ℕ) :
    badWords s (H+1)= (badWords (next s false) H).image (List.cons false) ∪
      (badWords (next s true) H).image (List.cons true) := by
  ext w
  cases w with
  | nil => simp [mem_bad]
  | cons b w => cases b <;> simp [mem_bad,trace]

theorem bad_mass (H : ℕ) (s : State) :
    ((badWords s H).card:ℝ)/(2:ℝ)^H=surv absorb H s := by
  induction H generalizing s with
  | zero =>
    by_cases h : s=(0,0)
    · subst s; simp [bad_absorb,surv,absorb]
    · have he : badWords s 0={[]} := by
        ext w
        cases w <;> simp [mem_bad,trace,h]
      rw [he]
      simp [surv,absorb,h]
  | succ H ih =>
    by_cases h : s=(0,0)
    · subst s; simp [bad_absorb,surv,absorb]
    · have hn : ¬absorb s := h
      rw [bad_succ,Finset.card_union_of_disjoint (disj_heads _ _),card_cons,card_cons]
      push_cast
      rw [pow_succ,add_div]
      simp only [surv,hn,ite_false]
      rw [←ih (next s false),←ih (next s true)]
      field_simp [show (2:ℝ)^H≠0 by positivity] <;> ring

theorem bad_card_le (s : State) (H : ℕ) : (badWords s H).card≤2^H := by
  rw [←words_card H]
  exact Finset.card_le_card (Finset.filter_subset _ _)

end
end CollatzConjecture.SymbolicFiniteWordMassNow
end

section
namespace CollatzConjecture.SymbolicPreparedFailureMassNow
open Function SymbolicAffineFairBits SymbolicFiniteFailureNow SymbolicFiniteWordMassNow
open SymbolicSurvivalDirectNow Classical
open SymbolicAffineMerger (step)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 6000

theorem exact_phase (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) :
    ∃ a : ℕ, a < 2^w.length ∧ ∀ i : ℕ, follows s (f i) w ↔ i%2^w.length=a := by
  obtain ⟨r,hr⟩ := word_cylinder s w
  obtain ⟨a,k,ha,hk⟩ := PreparedQuotientPhase.lift_base f delta r w.length
  refine ⟨a,ha,?_⟩
  intro i
  rw [hr]
  constructor
  · rintro ⟨z,hz⟩
    have he := (delta_residue_iff f delta w.length i a).1
      ⟨z-k,by linear_combination hz-hk⟩
    simpa only [Nat.mod_eq_of_lt ha] using he
  · intro he
    have he' : i%2^w.length=a%2^w.length := by rwa [Nat.mod_eq_of_lt ha]
    obtain ⟨z,hz⟩ := (delta_residue_iff f delta w.length i a).2 he'
    exact ⟨k+z,by linear_combination hz+hk⟩

def phase (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) : ℕ :=
  Classical.choose (exact_phase f delta s w)

theorem phase_lt (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) :
    phase f delta s w < 2^w.length :=
  (Classical.choose_spec (exact_phase f delta s w)).1

theorem phase_iff (f : ℕ → ℤ) (delta : Delta f) (s : State) (w : List Bool) (i : ℕ) :
    follows s (f i) w ↔ i%2^w.length=phase f delta s w :=
  (Classical.choose_spec (exact_phase f delta s w)).2 i

theorem phase_inj (f : ℕ → ℤ) (delta : Delta f) (s : State) (v w : List Bool)
    (hlen : v.length=w.length) (h : phase f delta s v=phase f delta s w) : v=w := by
  have hv := (phase_iff f delta s v (phase f delta s v)).2
    (Nat.mod_eq_of_lt (phase_lt f delta s v))
  have hw := (phase_iff f delta s w (phase f delta s v)).2 (by
    rw [←hlen,Nat.mod_eq_of_lt (phase_lt f delta s v),h])
  exact word_unique s _ v w hlen hv hw

def badPhases (f : ℕ → ℤ) (delta : Delta f) (s : State) (H : ℕ) : Finset ℕ :=
  (badWords s H).image (phase f delta s)

theorem badPhases_card (f : ℕ → ℤ) (delta : Delta f) (s : State) (H : ℕ) :
    (badPhases f delta s H).card=(badWords s H).card := by
  unfold badPhases
  apply Finset.card_image_of_injOn
  intro v hv w hw he
  exact phase_inj f delta s v w (((mem_bad s H v).1 hv).1.trans ((mem_bad s H w).1 hw).1.symm) he

theorem badPhases_lt (f : ℕ → ℤ) (delta : Delta f) (s : State) (H r : ℕ)
    (hr : r∈badPhases f delta s H) : r < 2^H := by
  obtain ⟨w,hw,rfl⟩ := Finset.mem_image.mp hr
  have hh := phase_lt f delta s w
  rwa [((mem_bad s H w).1 hw).1] at hh

def syms (R : Finset ℕ) (M X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => i%M∈R)

def failures (f : ℕ → ℤ) (s : State) (H X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => step^[H] (f i)≠step^[H] (other s (f i)))

private theorem sym_iff (f : ℕ → ℤ) (delta : Delta f) (s : State) (H i : ℕ) :
    i%2^H∈badPhases f delta s H ↔
      ∃ w : List Bool, w∈badWords s H ∧ follows s (f i) w := by
  unfold badPhases
  constructor
  · intro h
    obtain ⟨w,hw,he⟩ := Finset.mem_image.mp h
    refine ⟨w,hw,(phase_iff f delta s w i).2 ?_⟩
    rw [((mem_bad s H w).1 hw).1]
    exact he.symm
  · rintro ⟨w,hw,hf⟩
    have hh := (phase_iff f delta s w i).1 hf
    rw [((mem_bad s H w).1 hw).1] at hh
    exact Finset.mem_image.mpr ⟨w,hw,hh.symm⟩

theorem failures_subset (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) :
    failures f s H X⊆syms (badPhases f delta s H) (2^H) X := by
  intro i hi
  obtain ⟨hir,hin⟩ := Finset.mem_filter.mp hi
  obtain ⟨w,hw,hf⟩ := word_exists s (f i) H
  have hbad : trace s w≠(0,0) := by
    intro ha
    apply hin
    simpa only [hw] using absorbed_meeting s (f i) w hf ha
  exact Finset.mem_filter.mpr ⟨hir,(sym_iff f delta s H i).2 ⟨w,(mem_bad s H w).2 ⟨hw,hbad⟩,hf⟩⟩

private theorem mod_add_mul (M r j : ℕ) (hr : r < M) : (r+M*j)%M=r := by
  rw [Nat.add_mod]
  simp [Nat.mod_eq_of_lt hr]

theorem syms_bounds (R : Finset ℕ) (M X : ℕ) (hM : 0 < M) (hR : ∀ r∈R, r < M) :
    R.card*(X/M) ≤ (syms R M X).card ∧
    (syms R M X).card ≤ R.card*(X/M+1) := by
  constructor
  · let P := R.product (Finset.range (X/M))
    let g : ℕ×ℕ → ℕ := fun p => p.1+M*p.2
    have hs : P.image g⊆syms R M X := by
      intro x hx
      obtain ⟨⟨r,j⟩,hp,rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hr,hj⟩ := Finset.mem_product.mp hp
      have hj' := Finset.mem_range.mp hj
      have hr' := hR r hr
      have hlt : r+M*j < M*(X/M) := calc
        r+M*j < M+M*j := Nat.add_lt_add_right hr' _
        _=M*(j+1) := by ring
        _≤M*(X/M) := Nat.mul_le_mul_left _ (by omega)
      have hle : M*(X/M) ≤ X := by have he := Nat.mod_add_div X M; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hlt.trans_le hle),by
        change (r+M*j)%M∈R
        rwa [mod_add_mul M r j hr']⟩
    have hinj : Set.InjOn g P := by
      intro a ha b hb he
      obtain ⟨haR,_⟩ := Finset.mem_product.mp ha
      obtain ⟨hbR,_⟩ := Finset.mem_product.mp hb
      change a.1+M*a.2=b.1+M*b.2 at he
      have he0 := congrArg (fun x : ℕ => x%M) he
      rw [mod_add_mul M a.1 a.2 (hR _ haR),mod_add_mul M b.1 b.2 (hR _ hbR)] at he0
      apply Prod.ext he0
      rw [he0] at he
      exact mul_left_cancel₀ (Nat.ne_of_gt hM) (Nat.add_left_cancel he)
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injOn hinj] at hc
    change (R.product (Finset.range (X/M))).card ≤ (syms R M X).card at hc
    have hp := Finset.card_product R (Finset.range (X/M))
    change (R.product (Finset.range (X/M))).card = R.card*(Finset.range (X/M)).card at hp
    rw [Finset.card_range] at hp
    rw [hp] at hc
    exact hc
  · let P := R.product (Finset.range (X/M+1))
    let g : ℕ → ℕ×ℕ := fun i => (i%M,i/M)
    have hs : (syms R M X).image g⊆P := by
      intro p hp
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hp
      obtain ⟨hir,him⟩ := Finset.mem_filter.mp hi
      apply Finset.mem_product.mpr
      exact ⟨him,Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.le_of_lt (Finset.mem_range.mp hir))))⟩
    have hinj : Injective g := by
      intro i j he
      have h0 := congrArg Prod.fst he
      have h1 := congrArg Prod.snd he
      change i%M=j%M at h0
      change i/M=j/M at h1
      calc
        i=i%M+M*(i/M) := (Nat.mod_add_div i M).symm
        _=j%M+M*(j/M) := by rw [h0,h1]
        _=j := Nat.mod_add_div j M
    have hc := Finset.card_le_card hs
    rw [Finset.card_image_of_injective _ hinj] at hc
    change (syms R M X).card ≤ (R.product (Finset.range (X/M+1))).card at hc
    have hp := Finset.card_product R (Finset.range (X/M+1))
    change (R.product (Finset.range (X/M+1))).card = R.card*(Finset.range (X/M+1)).card at hp
    rw [Finset.card_range] at hp
    rw [hp] at hc
    exact hc

theorem actual_count_upper (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) :
    (failures f s H X).card ≤ (badWords s H).card*(X/2^H+1) := by
  have h := (syms_bounds (badPhases f delta s H) (2^H) X (by positivity)
    (badPhases_lt f delta s H)).2
  rw [badPhases_card] at h
  exact (Finset.card_le_card (failures_subset f delta s H X)).trans h

theorem actual_mass_exact_upper (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) (hX : 0 < X) :
    ((failures f s H X).card:ℝ)/(X:ℝ) ≤ surv absorb H s+((badWords s H).card:ℝ)/(X:ℝ) := by
  let M : ℕ := 2^H
  let k : ℕ := (badWords s H).card
  have hM : 0 < M := by dsimp [M]; positivity
  have hMR : (0:ℝ) < (M:ℝ) := by exact_mod_cast hM
  have hXR : (0:ℝ) < (X:ℝ) := by exact_mod_cast hX
  have hpow : (M:ℝ)=(2:ℝ)^H := by simp [M]
  have hc := actual_count_upper f delta s H X
  change (failures f s H X).card ≤ k*(X/M+1) at hc
  have hcR : ((failures f s H X).card:ℝ) ≤ (k:ℝ)*(((X/M:ℕ):ℝ)+1) := by exact_mod_cast hc
  have hdiv : M*(X/M) ≤ X := by have h := Nat.mod_add_div X M; omega
  have hdivR : (M:ℝ)*((X/M:ℕ):ℝ) ≤ X := by exact_mod_cast hdiv
  have hd : ((X/M:ℕ):ℝ) ≤ (X:ℝ)/(M:ℝ) := by
    apply (le_div_iff₀ hMR).2
    linarith
  rw [←bad_mass H s,←hpow]
  change ((failures f s H X).card:ℝ)/(X:ℝ) ≤ (k:ℝ)/(M:ℝ)+(k:ℝ)/(X:ℝ)
  apply (div_le_iff₀ hXR).2
  have h := mul_le_mul_of_nonneg_left hd (show (0:ℝ) ≤ k by positivity)
  have e : ((k:ℝ)/(M:ℝ)+(k:ℝ)/(X:ℝ))*(X:ℝ)=(k:ℝ)*((X:ℝ)/(M:ℝ))+k := by
    field_simp [ne_of_gt hMR,ne_of_gt hXR] <;> ring
  rw [e]
  linarith

theorem actual_mass_upper (f : ℕ → ℤ) (delta : Delta f) (s : State) (H X : ℕ) (hX : 0 < X) :
    ((failures f s H X).card:ℝ)/(X:ℝ) ≤ surv absorb H s+(2:ℝ)^H/(X:ℝ) := by
  have hk : ((badWords s H).card:ℝ) ≤ (2:ℝ)^H := by exact_mod_cast bad_card_le s H
  have hp := div_le_div_of_nonneg_right hk (show (0:ℝ) ≤ X by positivity)
  linarith [actual_mass_exact_upper f delta s H X hX]

end
end CollatzConjecture.SymbolicPreparedFailureMassNow
end

section
namespace CollatzConjecture.PreparedAffineLinear
open Function
open CollatzConjecture.PreparedDyadicPhases (periodic_power)
open CollatzConjecture.PreparedMersenneClockSync (exp_le)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

/-- The affine prefix with the actual exponent and carry window. -/
theorem prefix_bounded (A z b D m : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hD : D≤3^b) (hd : D≤17) :
    ∃ p : ℕ, ∃ C : ℤ, b≤p ∧ p≤b+m+3 ∧
      -17*(3:ℤ)^(m+3)≤C ∧ C≤3^(m+3) ∧ ∀ v : ℕ,
      (2:ℤ)^(m+3)*(shortcutStep^[m+3] (3^b*A^(2^m*v)-D) : ℤ)
        =3^p*(A:ℤ)^(2^m*v)+C := by
  let L := m+3
  let x := (3:ℕ)^b-D
  let o := shortcutOddCount L x
  let C := (2:ℤ)^L*(shortcutStep^[L] x:ℤ)-3^(b+o)
  have ho : o≤L := shortcutOddCount_le L x
  obtain ⟨ll,lu⟩ := PreparedMersenneClockSync.scaled_bounds b D L L
    (shortcutStep^[L] x) hD le_rfl rfl
  simp only [Nat.sub_self,pow_zero,one_mul] at ll lu
  change 2^L*shortcutStep^[L] x≤(3:ℕ)^(b+o)+3^L at ll
  change (3:ℕ)^(b+o)≤2^L*shortcutStep^[L] x+D*3^L at lu
  have hdu := Nat.mul_le_mul_right ((3:ℕ)^L) hd
  have hlow : (3:ℕ)^(b+o)≤2^L*shortcutStep^[L] x+17*3^L := by omega
  have hlow' : (3:ℤ)^(b+o)≤2^L*(shortcutStep^[L] x:ℤ)+17*3^L := by exact_mod_cast hlow
  have hhi' : (2:ℤ)^L*(shortcutStep^[L] x:ℤ)≤3^(b+o)+3^L := by exact_mod_cast ll
  refine ⟨b+o,C,by omega,by dsimp [L] at ho;omega,?_,?_,?_⟩
  · change -17*(3:ℤ)^L≤C
    dsimp only [C];omega
  · change C≤(3:ℤ)^L
    dsimp only [C];omega
  intro v
  obtain ⟨u,_,hu⟩ := PreparedDyadicPhases.dyadic_power A z hA hz m
  obtain ⟨w,hw⟩ := periodic_power A (2^m) (2^L) u hu v
  have hstart : (3:ℕ)^b*A^(2^m*v)-D=x+2^L*(3^b*w) := by
    rw [hw,Nat.mul_add,Nat.mul_one,show 3^b*(2^L*w)=2^L*(3^b*w) by ring]
    dsimp [x]
    omega
  change (2:ℤ)^L*(shortcutStep^[L] (3^b*A^(2^m*v)-D):ℤ)
    =3^(b+o)*(A:ℤ)^(2^m*v)+C
  rw [hstart,shortcutIterate_add_two_pow_mul]
  have hw' : (A:ℤ)^(2^m*v)=1+2^L*(w:ℤ) := by exact_mod_cast hw
  push_cast
  change (2:ℤ)^L*((shortcutStep^[L] x:ℤ)+3^o*(3^b*(w:ℤ)))=_
  rw [hw',pow_add (3:ℤ) b o]
  dsimp only [C]
  rw [pow_add (3:ℤ) b o]
  ring

end CollatzConjecture.PreparedAffineLinear
end

section
namespace CollatzConjecture.PreparedActualTailNow
open Function SymbolicAffineFairBits SymbolicAffinePotential
open SymbolicSurvivalDirectNow SymbolicFiniteFailureNow
open SymbolicCompactTrialNow
open CollatzConjecture.PreparedAffineLinear (prefix_bounded)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def budget (m J : ℕ) : ℝ :=
  19*((m+3+J:ℕ):ℝ)+(17/128:ℝ)*(Real.sqrt (18*(3/2:ℝ)^(m+3))+9186)+(127+K)/p

def physicalFailures (f g : ℕ → ℕ) (H X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => shortcutStep^[H] (f i) ≠ shortcutStep^[H] (g i))

theorem physicalFailures_comm (f g : ℕ → ℕ) (H X : ℕ) :
    physicalFailures f g H X=physicalFailures g f H X := by
  ext i
  simp [physicalFailures,ne_comm]

private theorem oriented (A z m p₀ q J v N H X : ℕ) (hA : A=1+8*z) (hz : z%2=1)
    (hN : N%2=1) (hpq : p₀ ≤ q) (hgap : q-p₀ ≤ m+3+J)
    (f g : ℕ → ℕ) (C D : ℤ)
    (hClo : -17*(3:ℤ)^(m+3) ≤ C) (hChi : C ≤ 3^(m+3))
    (hDlo : -17*(3:ℤ)^(m+3) ≤ D) (hDhi : D ≤ 3^(m+3))
    (hf : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=3^p₀*(A:ℤ)^(2^m*i)+C)
    (hg : ∀ i : ℕ, (2:ℤ)^(m+3)*(g i:ℤ)=3^q*(A:ℤ)^(2^m*i)+D)
    (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => f (v+N*i)) (fun i => g (v+N*i)) H X).card:ℝ)/(X:ℝ)
      ≤ budget m J / Real.sqrt (H:ℝ) + (2:ℝ)^H/(X:ℝ) := by
  let k := q-p₀
  let e : ℤ := (g 0:ℤ)-3^k*(f 0:ℤ)
  have hpow : (3:ℤ)^q=3^p₀*3^k := by
    rw [←pow_add,show p₀+k=q by dsimp [k];omega]
  have hconstant : (2:ℤ)^(m+3)*e=D-3^k*C := by
    have h0 := hf 0
    have h1 := hg 0
    rw [hpow] at h1
    dsimp [e]
    linear_combination h1-3^k*h0
  have hrel : ∀ i : ℕ, (g i:ℤ)=3^k*(f i:ℤ)+e := by
    intro i
    have h0 := hf i
    have h1 := hg i
    rw [hpow] at h1
    have hh : (2:ℤ)^(m+3)*(g i:ℤ)=(2:ℤ)^(m+3)*(3^k*(f i:ℤ)+e) := by
      linear_combination h1-3^k*h0-hconstant
    exact mul_left_cancel₀ (by positivity : (2:ℤ)^(m+3)≠0) hh
  let L := m+3
  let Q : ℝ := (3:ℝ)^k
  let S : ℝ := (3:ℝ)^L
  let P : ℝ := (2:ℝ)^L
  have qp : 0 < Q := by dsimp [Q]; positivity
  have sp : 0 < S := by dsimp [S]; positivity
  have pp : 0 < P := by dsimp [P]; positivity
  have q1 : 1 ≤ Q := by dsimp [Q]; exact one_le_pow₀ (by norm_num)
  have qs : S ≤ Q*S := by
    have h := mul_le_mul_of_nonneg_right q1 sp.le
    simpa only [one_mul] using h
  have cLower : -17*S ≤ (C:ℝ) := by dsimp [S,L];exact_mod_cast hClo
  have cUpper : (C:ℝ) ≤ S := by dsimp [S,L];exact_mod_cast hChi
  have dLower : -17*S ≤ (D:ℝ) := by dsimp [S,L];exact_mod_cast hDlo
  have dUpper : (D:ℝ) ≤ S := by dsimp [S,L];exact_mod_cast hDhi
  have prod1 := mul_le_mul_of_nonneg_left cUpper qp.le
  have prod2 := mul_le_mul_of_nonneg_left cLower qp.le
  have prod2' : -17*(Q*S) ≤ Q*(C:ℝ) := by
    calc
      _ = Q*(-17*S) := by ring
      _ ≤ _ := prod2
  have dlo : -18*(Q*S) ≤ (D:ℝ)-Q*(C:ℝ) := by linarith
  have dhi : (D:ℝ)-Q*(C:ℝ) ≤ 18*(Q*S) := by linarith
  have hconst : P*(e:ℝ)=(D:ℝ)-Q*(C:ℝ) := by
    dsimp [P,Q,L]
    exact_mod_cast hconstant
  have ha : |P*(e:ℝ)| ≤ 18*(Q*S) := abs_le.mpr ⟨by rw [hconst];linarith [dlo],by rw [hconst];exact dhi⟩
  rw [abs_mul,abs_of_pos pp] at ha
  have hscaled : |(e:ℝ)| ≤ (18*(Q*S))/P := by
    apply (le_div_iff₀ pp).2
    linarith
  let s : State := (k,e)
  have hV : V s ≤ Real.sqrt (18*(3/2:ℝ)^L) := by
    unfold V carry
    change Real.sqrt |(e:ℝ)/Q| ≤ Real.sqrt _
    apply Real.sqrt_le_sqrt
    rw [abs_div,abs_of_pos qp]
    calc
      _ ≤ ((18*(Q*S))/P)/Q := div_le_div_of_nonneg_right hscaled qp.le
      _ = 18*(S/P) := by field_simp [pp.ne',qp.ne'] <;> ring
      _ = _ := by dsimp [S,P]; rw [div_pow]
  have hkR : (k:ℝ) ≤ ((m+3+J:ℕ):ℝ) := by exact_mod_cast hgap
  have hbudget : SymbolicMergerTailNow.C s ≤ budget m J := by
    unfold SymbolicMergerTailNow.C budget
    change 19*(k:ℝ)+(17/128:ℝ)*(V s+9186)+(127+K)/p ≤ _
    dsimp [L] at hV
    linarith
  have ho : (3:ℕ)^p₀%2=1 := Nat.odd_iff.mp (Odd.pow (by decide : Odd (3:ℕ)))
  have hcast : ∀ i : ℕ, (2:ℤ)^(m+3)*(f i:ℤ)=((3:ℕ)^p₀:ℤ)*(A:ℤ)^(2^m*i)+C := by
    intro i
    push_cast
    exact hf i
  let F : ℕ → ℤ := fun i => f (v+N*i)
  have delta : Delta F :=
    odd_stride (fun i => (f i:ℤ)) (PreparedQuotientPhase.quotient_delta A z (3^p₀) m C
      (fun i => (f i:ℤ)) hA hz ho hcast) v N hN
  have hstep : ∀ n : ℕ, SymbolicAffineMerger.step n=(shortcutStep n:ℤ) :=
    natCast_shortcutStep_of_mod_two (g := SymbolicAffineMerger.step) (fun _ => rfl)
  have hset : physicalFailures (fun i => f (v+N*i)) (fun i => g (v+N*i)) H X =
      SymbolicPreparedFailureMassNow.failures F s H X := by
    ext i
    have hr : other s (F i)=(g (v+N*i):ℤ) := by
      change 3^k*(f (v+N*i):ℤ)+e=(g (v+N*i):ℤ)
      exact (hrel _).symm
    simp only [physicalFailures,SymbolicPreparedFailureMassNow.failures,Finset.mem_filter]
    change _ ∧ _ ↔ _ ∧ SymbolicAffineMerger.step^[H] (f (v+N*i):ℤ) ≠ SymbolicAffineMerger.step^[H] (other s (F i))
    rw [hr,natCast_shortcutIterate hstep,natCast_shortcutIterate hstep] <;> simp
  rw [hset]
  have hmass := SymbolicPreparedFailureMassNow.actual_mass_upper F delta s H X hX
  have ht := SymbolicMergerTailNow.upper s H hH
  have hb := div_le_div_of_nonneg_right hbudget (Real.sqrt_nonneg (H:ℝ))
  linarith

/-- Uniform count bound for the two prepared Mersenne families on an arbitrary odd stride.
No random natural-number trajectory assumption. The exponent-gap enters linearly,
but the normalized carry radius is independent of that gap. -/
theorem prepared_tail (A z b c D E m J v N H X : ℕ)
    (hA : A=1+8*z) (hz : z%2=1) (hD : D ≤ 3^b) (hE : E ≤ 3^c)
    (hd : D ≤ 17) (he : E ≤ 17) (hbc : b ≤ c+J) (hcb : c ≤ b+J)
    (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => 3^b*A^(2^m*(v+N*i))-D)
        (fun i => 3^c*A^(2^m*(v+N*i))-E) (m+3+H) X).card:ℝ)/(X:ℝ)
      ≤ budget m J / Real.sqrt (H:ℝ) + (2:ℝ)^H/(X:ℝ) := by
  obtain ⟨p₀,C,hp1,hp2,hcl,hcu,hf⟩ := prefix_bounded A z b D m hA hz hD hd
  obtain ⟨q,F,hq1,hq2,hfl,hfu,hg⟩ := prefix_bounded A z c E m hA hz hE he
  let f := fun i : ℕ => shortcutStep^[m+3] (3^b*A^(2^m*i)-D)
  let g := fun i : ℕ => shortcutStep^[m+3] (3^c*A^(2^m*i)-E)
  have hset : physicalFailures (fun i => 3^b*A^(2^m*(v+N*i))-D)
        (fun i => 3^c*A^(2^m*(v+N*i))-E) (m+3+H) X =
      physicalFailures (fun i => f (v+N*i)) (fun i => g (v+N*i)) H X := by
    ext i
    simp only [physicalFailures,Finset.mem_filter]
    rw [show m+3+H=H+(m+3) by omega]
    simp [iterate_add_apply,f,g]
  rw [hset]
  rcases le_total p₀ q with h|h
  · exact oriented A z m p₀ q J v N H X hA hz hN h (by omega)
      f g C F hcl hcu hfl hfu hf hg hH hX
  · rw [physicalFailures_comm]
    exact oriented A z m q p₀ J v N H X hA hz hN h (by omega)
      g f F C hfl hfu hcl hcu hg hf hH hX

theorem budget_linear (m J : ℕ) : budget m J=budget m 0+19*(J:ℝ) := by
  unfold budget
  push_cast
  ring

end
end CollatzConjecture.PreparedActualTailNow
end
