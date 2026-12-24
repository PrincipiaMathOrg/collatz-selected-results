import SelectedResults.Proofs.Shared.Shortcut

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.PreparedMersenneClockSync`
`Collatz.Community.Ledger.SymbolicAffineMerger`
`Collatz.Community.Ledger.SymbolicMergerClocks`
`Collatz.Community.Ledger.SymbolicMergerValuation`
-/

section
namespace CollatzConjecture.PreparedMersenneClockSync
open Function
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

private theorem base_le {a b : ℕ} (h : a ≤ b) (q : ℕ) : a^q ≤ b^q := by
  induction q with
  | zero => simp
  | succ q ih => rw [pow_succ,pow_succ]; exact Nat.mul_le_mul ih h

theorem exp_le (a m n : ℕ) (ha : 0<a) (h : m ≤ n) : a^m ≤ a^n := by
  rw [show n=m+(n-m) by omega,pow_add]
  have hp : 1 ≤ a^(n-m) := by
    have hh : 0<a^(n-m) := by positivity
    omega
  simpa only [mul_one] using Nat.mul_le_mul_left (a^m) hp

private theorem pow_scale (H M : ℕ) (hm : H≤M) :
    (2:ℕ)^(M-H)*2^H=2^M := by
  rw [←pow_add]
  congr 1
  omega

private theorem three_scale (H M : ℕ) (hm : H≤M) :
    (2:ℕ)^(M-H)*3^H≤3^M := calc
  _ ≤ (3:ℕ)^(M-H)*3^H := Nat.mul_le_mul_right _ (base_le (by decide) _)
  _ = _ := by rw [←pow_add,show M-H+H=M by omega]

/-- Carry sandwich at a common denominator. The leading term is the
actual odd-count coefficient; the fixed defect is kept on the other side. -/
theorem scaled_bounds (b d H M z : ℕ) (hd : d≤3^b) (hm : H≤M)
    (hit : shortcutStep^[H] (3^b-d)=z) :
    let o := shortcutOddCount H (3^b-d)
    let p := (2:ℕ)^(M-H)
    2^M*z≤p*3^(b+o)+3^M ∧ p*3^(b+o)≤2^M*z+d*3^M := by
  let x := (3:ℕ)^b-d
  let o := shortcutOddCount H x
  let p := (2:ℕ)^(M-H)
  have ho : o≤H := shortcutOddCount_le H x
  have hx : x+d=3^b := by dsimp [x];omega
  have lead : 3^o*x+3^o*d=(3:ℕ)^(b+o) := by
    rw [←Nat.mul_add,hx,pow_add]
    ring
  have lo := shortcutSlope_mul_le_shortcutIterate H x
  have hi := (shortcutIterate_add_one_bounds H x).2
  rw [shortcutSlope_eq_three_pow] at lo hi
  change shortcutStep^[H] x=z at hit
  rw [hit] at lo hi
  change (3:ℕ)^o*x≤2^H*z at lo
  change (2:ℕ)^H*(z+1)≤3^o*x+3^H at hi
  have hlead : (3:ℕ)^o*x≤3^(b+o) := by
    rw [←lead]
    exact Nat.le_add_right _ _
  have l1 : 2^H*z≤(3:ℕ)^(b+o)+3^H := calc
    _ ≤ 2^H*(z+1) := Nat.mul_le_mul_left _ (by omega)
    _ ≤ 3^o*x+3^H := hi
    _ ≤ _ := Nat.add_le_add_right hlead _
  have l2 : (3:ℕ)^(b+o)≤2^H*z+d*3^o := by
    rw [←lead]
    calc
      _ ≤ 2^H*z+3^o*d := Nat.add_le_add_right lo _
      _ = _ := by ring
  have l2' : (3:ℕ)^(b+o)≤2^H*z+d*3^H :=
    l2.trans (Nat.add_le_add_left (Nat.mul_le_mul_left d (exp_le 3 _ _ (by decide) ho)) _)
  have ps : p*2^H=2^M := pow_scale H M hm
  have pt : p*3^H≤3^M := three_scale H M hm
  change 2^M*z≤p*3^(b+o)+3^M ∧ p*3^(b+o)≤2^M*z+d*3^M
  constructor
  · calc
      _ = p*(2^H*z) := by rw [←ps];ring
      _ ≤ p*(3^(b+o)+3^H) := Nat.mul_le_mul_left _ l1
      _ = p*3^(b+o)+p*3^H := by ring
      _ ≤ _ := Nat.add_le_add_left pt _
  · calc
      _ ≤ p*(2^H*z+d*3^H) := Nat.mul_le_mul_left _ l2'
      _ = (p*2^H)*z+d*(p*3^H) := by ring
      _ ≤ _ := by rw [ps];exact Nat.add_le_add_left (Nat.mul_le_mul_left d pt) _

end CollatzConjecture.PreparedMersenneClockSync
end

section
namespace CollatzConjecture.SymbolicAffineMerger
open Function
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

/-- The shortcut on signed integers, used only to find a finite parity
cylinder. Its restriction to naturals is the project's shortcut. -/
def step (x : ℤ) : ℤ := if x%2=0 then x/2 else (3*x+1)/2

theorem step_even (z : ℤ) : step (2*z)=z := by
  have h : (2*z)%2=0 := by omega
  simp only [step,h,if_true]
  omega

theorem step_odd (z : ℤ) : step (2*z+1)=3*z+2 := by
  have h : (2*z+1)%2≠0 := by omega
  simp only [step,h,if_false]
  omega

theorem odd_pow (q : ℕ) : (3:ℤ)^q%2=1 := by
  induction q with
  | zero => decide
  | succ q ih =>
    rw [pow_succ,Int.mul_emod,ih]
    decide

theorem bezout (H : ℕ) : ∃ u v : ℤ, 3*u+2^H*v=1 := by
  induction H with
  | zero => exact ⟨0,1,by norm_num⟩
  | succ H ih =>
    obtain ⟨u,v,h⟩ := ih
    by_cases hv : v%2=0
    · refine ⟨u,v/2,?_⟩
      have hv' : 2*(v/2)=v := by omega
      rw [pow_succ,show (2:ℤ)^H*2*(v/2)=2^H*(2*(v/2)) by ring,hv']
      exact h
    · refine ⟨u+2^H,(v-3)/2,?_⟩
      have hv' : 2*((v-3)/2)=v-3 := by omega
      rw [pow_succ,show (2:ℤ)^H*2*((v-3)/2)=2^H*(2*((v-3)/2)) by ring,hv']
      calc
        _ = 3*u+2^H*v := by ring
        _ = _ := h

end CollatzConjecture.SymbolicAffineMerger
end

section
namespace CollatzConjecture.SymbolicMergerClocks
open Function
open SymbolicAffineMerger (step)
open CollatzConjecture.SymbolicAffineMerger (step_even step_odd odd_pow bezout)
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

/-- Exact rather than existential common clock, for the quantitative
valuation strategy in n-8ca2c9556c. -/
def At (q : ℕ) (e : ℤ) (H : ℕ) : Prop :=
  ∃ r : ℤ, ∀ z : ℤ,
    step^[H] (r+2^H*z)=step^[H] (3^q*(r+2^H*z)+e)

private theorem prepend (q q' : ℕ) (e e' p a b : ℤ) (H : ℕ)
    (ha : a=1 ∨ a=3)
    (hs : ∀ z : ℤ, step (2*z+p)=a*z+b ∧
      step (3^q*(2*z+p)+e)=3^q'*(a*z+b)+e') :
    At q' e' H → At q e (H+1) := by
  rintro ⟨r,hit⟩
  obtain ⟨u,v,huv⟩ : ∃ u v : ℤ, a*u+2^H*v=1 := by
    rcases ha with h|h
    · exact ⟨1,0,by simp [h]⟩
    · rw [h];exact bezout H
  let z₀ := (r-b)*u
  refine ⟨2*z₀+p,?_⟩
  intro z
  have hx : 2*z₀+p+2^(H+1)*z=2*(z₀+2^H*z)+p := by rw [pow_succ];ring
  have hy : a*(z₀+2^H*z)+b=r+2^H*(a*z-(r-b)*v) := by
    calc
      _ = (r-b)*(a*u+2^H*v)+b+2^H*(a*z-(r-b)*v) := by dsimp [z₀];ring
      _ = _ := by rw [huv];ring
  rw [hx,iterate_succ_apply,iterate_succ_apply,(hs _).1,(hs _).2,hy]
  exact hit _

theorem zero : At 0 0 0 := ⟨0,by simp⟩

theorem double (q H : ℕ) (e : ℤ) : At q e H → At q (2*e) (H+1) := by
  apply prepend q q (2*e) e 0 1 0 H (Or.inl rfl)
  intro z
  constructor
  · simpa using step_even z
  · rw [show 3^q*(2*z+0)+2*e=2*(3^q*z+e) by ring,step_even]
    ring

theorem many_even (q H k : ℕ) (e : ℤ) :
    At q e H → At q (2^k*e) (H+k) := by
  intro h
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [pow_succ,show (2:ℤ)^k*2*e=2*(2^k*e) by ring,Nat.add_succ]
    exact double q (H+k) _ ih

theorem lower_q (q H : ℕ) (e : ℤ) :
    At q e H → At (q+1) (3^q+2*e) (H+1) := by
  apply prepend (q+1) q (3^q+2*e) e 1 3 2 H (Or.inr rfl)
  intro z
  constructor
  · exact step_odd z
  · rw [pow_succ,show 3^q*3*(2*z+1)+(3^q+2*e)=2*(3^q*(3*z+2)+e) by ring,step_even]

theorem offset_odd (H : ℕ) (e : ℤ) :
    At 1 (3*e+2) H → At 0 (2*e+1) (H+1) := by
  apply prepend 0 1 (2*e+1) (3*e+2) 0 1 0 H (Or.inl rfl)
  intro z
  constructor
  · simpa using step_even z
  · rw [show (3:ℤ)^0*(2*z+0)+(2*e+1)=2*(z+e)+1 by ring,step_odd]
    norm_num <;> ring

theorem reverse (H : ℕ) (e : ℤ) : At 0 e H → At 0 (-e) H := by
  rintro ⟨r,hit⟩
  refine ⟨r+e,?_⟩
  intro z
  have h := (hit z).symm
  simp only [pow_zero,one_mul] at h ⊢
  convert h using 2 <;> ring

/-- Exact dyadic factorization for a positive integer. -/
private theorem factor_two (n : ℕ) (hn : 0<n) :
    ∃ k u : ℕ, u%2=1 ∧ n=2^k*u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n%2=0
    · obtain ⟨k,u,hu,hf⟩ := ih (n/2) (by omega) (by omega)
      refine ⟨k+1,u,hu,?_⟩
      calc
        n = 2*(n/2) := by omega
        _ = 2*(2^k*u) := by rw [hf]
        _ = 2^(k+1)*u := by rw [pow_succ];ring
    · exact ⟨0,n,by omega,by simp⟩

/-- The nonterminal odd cleanup block pays for the complete block
in the fifth-power potential. P is the block's exact power of 2. -/
private theorem odd_product (P w n : ℕ) (hp : 4≤P)
    (h : P*w≤3*n) : P*w^5≤n^5 := by
  have hpow : (P*w)^5≤(3*n)^5 := Nat.pow_le_pow_left h 5
  rw [mul_pow,mul_pow] at hpow
  have h243 : 3^5≤P^4 := by
    have h4 : (4:ℕ)^4≤P^4 := Nat.pow_le_pow_left hp 4
    omega
  have h1 : 3^5*n^5≤P^4*n^5 := Nat.mul_le_mul_right _ h243
  have h2 : P^4*(P*w^5)≤P^4*n^5 := by
    calc
      _ = P^5*w^5 := by ring
      _ ≤ 3^5*n^5 := hpow
      _ ≤ _ := h1
  by_contra hh
  have hl := Nat.mul_lt_mul_of_pos_left (show n^5<P*w^5 by omega)
    (show 0<P^4 by positivity)
  omega

/-- Unit slope: for every positive integer offset, construct a
whole dyadic cylinder of merger at H with 2^H ≤ 8*n^5.
This stronger multiplicative statement is what telescopes. -/
theorem cleanup_nat (n : ℕ) (hn : 0<n) :
    ∃ H : ℕ, At 0 (n:ℤ) H ∧ 2^H≤8*n^5 := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n%2=0
    · let w := n/2
      have hw : n=2*w := by dsimp [w];omega
      have hwpos : 0<w := by omega
      obtain ⟨H,hH,hcost⟩ := ih w (by omega) hwpos
      refine ⟨H+1,?_,?_⟩
      · have e : (n:ℤ)=2*(w:ℤ) := by exact_mod_cast hw
        rw [e]
        exact double 0 H _ hH
      · rw [pow_succ]
        calc
          2^H*2 ≤ (8*w^5)*2 := Nat.mul_le_mul_right _ hcost
          _ ≤ 8*n^5 := by rw [hw,mul_pow];norm_num <;> omega
    · let e := n/2
      have hn' : n=2*e+1 := by dsimp [e];omega
      obtain ⟨k,u,hu,hf⟩ := factor_two (3*e+2) (by omega)
      let w := u/2
      have uw : u=2*w+1 := by dsimp [w];omega
      let P : ℕ := 2^(k+2)
      have hP : P=4*2^k := by dsimp [P];rw [pow_add];ring
      have hP4 : 4≤P := by
        rw [hP]
        have hh : 0<(2:ℕ)^k := by positivity
        have h : 1≤(2:ℕ)^k := by omega
        omega
      have hbalance : P*w+2*(2^k)=3*n+1 := by
        calc
          P*w+2*(2^k) = 2*(2^k*u) := by rw [hP,uw];ring
          _ = 2*(3*e+2) := by rw [←hf]
          _ = 3*n+1 := by rw [hn'];ring
      have hpos : 0<(2:ℕ)^k := by positivity
      have hsmall : P*w≤3*n := by omega
      have hlt : w<n := by
        by_contra h
        have hm := Nat.mul_le_mul hP4 (show n≤w by omega)
        omega
      have prep (H : ℕ) (h : At 0 (w:ℤ) H) : At 0 (n:ℤ) (H+k+2) := by
        have h1 := lower_q 0 H (w:ℤ) h
        have e1 : (3:ℤ)^0+2*(w:ℤ)=(u:ℤ) := by norm_num;omega
        rw [e1] at h1
        have h2 := many_even 1 (H+1) k (u:ℤ) h1
        have e2 : (2:ℤ)^k*(u:ℤ)=3*(e:ℤ)+2 := by exact_mod_cast hf.symm
        rw [e2] at h2
        have h3 := offset_odd (H+1+k) (e:ℤ) h2
        have e3 : 2*(e:ℤ)+1=(n:ℤ) := by omega
        rw [e3] at h3
        convert h3 using 1 <;> omega
      by_cases hw : w=0
      · refine ⟨0+k+2,prep 0 (by simpa [hw] using zero),?_⟩
        have h1 : P≤8*n := by rw [hw] at hbalance;omega
        have h2 : n≤n^5 := by
          have hp0 : 0<n^4 := by positivity
          have hp : 1≤n^4 := by omega
          calc
            n = n*1 := by simp
            _ ≤ n*n^4 := Nat.mul_le_mul_left _ hp
            _ = n^5 := by ring
        simpa only [Nat.zero_add,P] using h1.trans (Nat.mul_le_mul_left 8 h2)
      · obtain ⟨H,hH,hcost⟩ := ih w hlt (by omega)
        refine ⟨H+k+2,prep H hH,?_⟩
        have hblock := odd_product P w n hP4 hsmall
        calc
          2^(H+k+2) = 2^H*P := by rw [show H+k+2=H+(k+2) by omega,pow_add]
          _ ≤ (8*w^5)*P := Nat.mul_le_mul_right _ hcost
          _ = 8*(P*w^5) := by ring
          _ ≤ 8*n^5 := Nat.mul_le_mul_left _ hblock

/-- Signed cleanup inherits the positive bound, with zero taking
no ticks. The clock discount is purely constructive and uniform
on an entire dyadic cylinder. -/
theorem cleanup_signed (e : ℤ) :
    ∃ H : ℕ, At 0 e H ∧ (e=0 → H=0) ∧
      (e≠0 → 2^H≤8*e.natAbs^5) := by
  cases e with
  | ofNat n =>
    by_cases hz : n=0
    · subst n
      exact ⟨0,zero,by simp,by simp⟩
    · obtain ⟨H,hH,hcost⟩ := cleanup_nat n (by omega)
      refine ⟨H,hH,?_,fun _ => hcost⟩
      intro he
      have he' : (n:ℤ)=0 := he
      have hn0 : n=0 := by exact_mod_cast he'
      exact (hz hn0).elim
  | negSucc n =>
    obtain ⟨H,hH,hcost⟩ := cleanup_nat (n+1) (by omega)
    have h : Int.negSucc n=-((n+1:ℕ):ℤ) := by rfl
    refine ⟨H,?_,by omega,fun _ => hcost⟩
    rw [h]
    exact reverse H _ hH

/-- The logarithmic clock bound for the zero relative slope. -/
theorem cleanup_bits (e : ℤ) (K : ℕ) (h : e.natAbs<2^K) :
    ∃ H : ℕ, At 0 e H ∧ H≤5*K+2 := by
  obtain ⟨H,hH,hzero,hcost⟩ := cleanup_signed e
  refine ⟨H,hH,?_⟩
  by_cases hz : e=0
  · rw [hzero hz]
    omega
  · have hp : e.natAbs^5<((2:ℕ)^K)^5 := by
      exact Nat.pow_lt_pow_left h (by decide)
    have hlt : (2:ℕ)^H<2^(5*K+3) := by
      calc
        _ ≤ 8*e.natAbs^5 := hcost hz
        _ < 8*((2:ℕ)^K)^5 := Nat.mul_lt_mul_of_pos_left hp (by decide)
        _ = _ := by
          rw [show 5*K+3=K*5+3 by omega,pow_add,pow_mul]
          norm_num <;> ring
    by_contra hh
    have hle := Nat.pow_le_pow_right (by decide : 1≤(2:ℕ)) (show 5*K+3≤H by omega)
    omega

end CollatzConjecture.SymbolicMergerClocks
end

section
namespace CollatzConjecture.SymbolicMergerValuation
open SymbolicMergerClocks
set_option maxRecDepth 6000
set_option maxHeartbeats 5000000

/-- The finite dyadic valuation of a positive natural, with value
zero at zero (which is never used as a positive exponent). -/
def nu (n : ℕ) : ℕ :=
  if n=0 then 0 else if n%2=1 then 0 else 1+nu (n/2)
termination_by n
decreasing_by omega

def tau (n : ℕ) : ℕ := if n%2=0 then 2+nu n else 1

private theorem nu_odd (n : ℕ) (h : n%2=1) : nu n=0 := by
  rw [nu]
  have hn : n≠0 := by omega
  simp [hn,h]

private theorem nu_even (n : ℕ) (hp : 0<n) (he : n%2=0) :
    nu n=1+nu (n/2) := by
  rw [nu]
  have hn : n≠0 := by omega
  simp [hn,he]

private theorem three_even (k : ℕ) : (3:ℤ)^(2*k)%8=1 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)=2*k+2 by omega,pow_add,Int.mul_emod,ih]
    decide

private theorem three_odd (k : ℕ) : (3:ℤ)^(2*k+1)%8=3 := by
  rw [pow_add,Int.mul_emod,three_even]
  decide

/-- Exact (not merely lower) two-adic valuation of 3^n-1. -/
theorem ternary_valuation (n : ℕ) (hn : 0<n) :
    ∃ u : ℤ, u%2=1 ∧ (3:ℤ)^n-1=2^(tau n)*u := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : n%2=0
    · let k := n/2
      have hk : n=2*k := by dsimp [k];omega
      have kp : 0<k := by omega
      have kl : k<n := by omega
      obtain ⟨u,hu,hf⟩ := ih k kl kp
      have hnu : nu n=1+nu k := nu_even n hn he
      have hprod : (3:ℤ)^n-1=((3:ℤ)^k-1)*((3:ℤ)^k+1) := by
        rw [show n=k+k by omega,pow_add]
        ring
      by_cases hke : k%2=0
      · have hm : (3:ℤ)^k%8=1 := by
          rw [show k=2*(k/2) by omega]
          exact three_even (k/2)
        let w : ℤ := ((3:ℤ)^k+1)/2
        have hw : (3:ℤ)^k+1=2*w := by dsimp [w];omega
        have hwo : w%2=1 := by dsimp [w];omega
        have ht : tau n=tau k+1 := by simp [tau,he,hke,hnu];omega
        refine ⟨u*w,by rw [Int.mul_emod,hu,hwo];decide,?_⟩
        rw [hprod,hf,hw,ht,pow_succ]
        ring
      · have hko : k%2=1 := by omega
        have hm : (3:ℤ)^k%8=3 := by
          rw [show k=2*(k/2)+1 by omega]
          exact three_odd (k/2)
        let w : ℤ := ((3:ℤ)^k+1)/4
        have hw : (3:ℤ)^k+1=4*w := by dsimp [w];omega
        have hwo : w%2=1 := by dsimp [w];omega
        have ht : tau n=tau k+2 := by
          simp [tau,he,hke,hnu,nu_odd k hko]
        refine ⟨u*w,by rw [Int.mul_emod,hu,hwo];decide,?_⟩
        rw [hprod,hf,hw,ht,pow_add]
        norm_num <;> ring
    · have hm : (3:ℤ)^n%8=3 := by
        rw [show n=2*(n/2)+1 by omega]
        exact three_odd (n/2)
      let u : ℤ := ((3:ℤ)^n-1)/2
      have hu : u%2=1 := by dsimp [u];omega
      have hf : (3:ℤ)^n-1=2*u := by dsimp [u];omega
      exact ⟨u,hu,by simpa [tau,he] using hf⟩

/-- This recursive sum is floor(n/2)+floor(n/4)+..., without
factorials or an external analytic estimate. -/
def floorSum (n : ℕ) : ℕ :=
  if n=0 then 0 else n/2+floorSum (n/2)
termination_by n
decreasing_by omega

private theorem floor_pos (n : ℕ) (h : 0<n) :
    floorSum n=n/2+floorSum (n/2) := by
  rw [floorSum]
  have hn : n≠0 := by omega
  simp [hn]

theorem floorSum_le (n : ℕ) : floorSum n≤n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=0
    · subst n;rw [floorSum];simp
    · rw [floor_pos n (by omega)]
      have hh := ih (n/2) (by omega)
      omega

/-- Consecutive increments are the exact dyadic valuations. -/
theorem floor_increment (n : ℕ) (hn : 0<n) :
    floorSum n=floorSum (n-1)+nu n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n=1
    · subst n
      rw [floor_pos 1 (by decide),nu_odd 1 (by decide)]
      norm_num
    · have hp : 0<n-1 := by omega
      rw [floor_pos n hn,floor_pos (n-1) hp]
      by_cases he : n%2=0
      · rw [nu_even n hn he,show (n-1)/2=n/2-1 by omega]
        have hk := ih (n/2) (by omega) (by omega)
        omega
      · rw [nu_odd n (by omega),show (n-1)/2=n/2 by omega]
        omega

/-- Total number of ticks budgeted for reducing q to zero. -/
def budget (n : ℕ) : ℕ := 2*n+n/2+floorSum n

theorem budget_step (n : ℕ) (hn : 0<n) :
    budget n=budget (n-1)+(tau n+1) := by
  unfold budget tau
  have h := floor_increment n hn
  by_cases he : n%2=0
  · simp only [he,if_true]
    omega
  · simp only [he,if_false]
    have hu := nu_odd n (by omega)
    omega

theorem budget_le (n : ℕ) : budget n≤3*n+n/2 := by
  unfold budget
  have h := floorSum_le n
  omega

end CollatzConjecture.SymbolicMergerValuation
end
