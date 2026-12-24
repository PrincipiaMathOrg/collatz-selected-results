import Mathlib.Data.Nat.ModEq
import SelectedResults.Proofs.Shared.Shortcut
import SelectedResults.Proofs.SignedMergers.AffinePair
import SelectedResults.Proofs.SignedMergers.IntegerRelay
import SelectedResults.Proofs.SignedMergers.ProgressionTail

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.PureReadyMerger26`
`Collatz.Community.Ledger.PureUpperMersenneEntry`
`Collatz.Community.Ledger.PureMersenneUpperDonor`
`Collatz.Community.Ledger.PreparedPureUpperDonor`
`Collatz.Community.Ledger.PureSparseJointDonors`
`Collatz.Community.Ledger.PurePreparedLowerAnyClock`
`Collatz.Community.Ledger.PurePreparedAllDepthLinear`
-/

section
namespace CollatzConjecture.PureReadyMerger26
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B L)
open CollatzConjecture.PureIntegerRelayTail (affine sameLabel power_split)

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

theorem lower_prepared (t : ℕ) : shortcutStep^[5] (B t)=shortcutStep (L t 4) := by
  let w := (2:ℕ)^(a t-5)
  have hw : 0<w := by unfold w; positivity
  have hp : (2:ℕ)^a t=2^5*w := power_split (by unfold a; omega)
  have hj : (2:ℕ)^(a t-4)=2*w := by
    unfold w
    rw [← pow_succ']
    congr 1
    unfold a; omega
  have x : B t=20+2^5*(1*(w-1)) := by unfold B; rw [hp]; omega
  have y : L t 4=1+2^1*(1*(w-1)) := by unfold L; rw [hj]; omega
  have lo := affine 5 20 1 2 3 (by decide +kernel) (by decide +kernel) (w-1)
  have hi := affine 1 1 1 2 3 (by decide +kernel) (by decide +kernel) (w-1)
  change shortcutStep^[5] (B t)=shortcutStep^[1] (L t 4)
  rw [x,y,lo,hi]

end CollatzConjecture.PureReadyMerger26
end

section
namespace CollatzConjecture.PureUpperMersenneEntry
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open CollatzConjecture.PureIntegerRelayTail (affine sameLabel)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

def b (t : ℕ) := 517+42*t

/-- Definitional changes, not imported unfold equations: those equations may
already have been registered by another ledger file. -/
theorem upper_exit (t : ℕ) :
    shortcutStep^[a t] (9*B t-1)=3^(b t)-17 := by
  have h := (MixedBundleTrajectory.endpoints (73+6*t) 1 (by decide)).2
  change shortcutStep^[11*(73+6*t)+9] (9*((2:ℕ)^(11*(73+6*t)+9)*1-12)-1)=3^(7*(73+6*t)+6)*1-17 at h
  simp only [Nat.mul_one] at h
  rw [show 11*(73+6*t)+9=812+66*t by omega,
    show 7*(73+6*t)+6=517+42*t by omega] at h
  exact h

end CollatzConjecture.PureUpperMersenneEntry
end

section
namespace CollatzConjecture.PureMersenneUpperDonor
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b upper_exit)
open UniversalIntegerRelay (M K D f C donor)
open CollatzConjecture.PureIntegerRelayTail (affine)
open CollatzConjecture.CommonRankNegativeCentre (run)
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- Adjacent prepared odd/even Mersenne exponents coalesce after two ticks. -/
theorem adjacent_two (h : ℕ) (odd : h%2=1) :
    shortcutStep^[2] (3^h-1)=shortcutStep^[2] (3^(h+1)-1) := by
  have he : h=2*(h/2)+1 := by omega
  have cyc : (3:ℕ)^2 ≡ 1 [MOD 4] := by decide
  have m : (3:ℕ)^h ≡ 3 [MOD 4] := by
    conv_lhs => rw [he,pow_succ,pow_mul]
    simpa only [one_pow,one_mul] using (cyc.pow (h/2)).mul_right 3
  change (3:ℕ)^h%4=3 at m
  let z := (3:ℕ)^h/4
  have hz : (3:ℕ)^h=3+4*z := by
    have hm := Nat.mod_add_div ((3:ℕ)^h) 4
    change (3:ℕ)^h%4+4*z=3^h at hm
    omega
  have e0 : (3:ℕ)^h-1=2+2^2*(1*z) := by rw [hz]; omega
  have e1 : (3:ℕ)^(h+1)-1=8+2^2*(3*z) := by rw [pow_succ,hz]; omega
  rw [e0,e1,affine 2 2 1 2 3 (by decide +kernel) (by decide +kernel) z,
    affine 2 8 3 2 3 (by decide +kernel) (by decide +kernel) z]

theorem adjacent (H h : ℕ) (ht : 2≤H) (odd : h%2=1) :
    shortcutStep^[H] (3^h-1)=shortcutStep^[H] (3^(h+1)-1) := by
  rw [show H=H-2+2 by omega]
  simp only [iterate_add_apply]
  rw [adjacent_two h odd]

private theorem even_phases (e : ℕ) (even : e%2=0) :
    e%6=0 ∨ e%6=2 ∨ e%6=4 := by omega

private theorem even_K (e : ℕ) (even : e%2=0) : K e≤196608 := by
  change (match e%6 with
    | 0 => 8192 | 1 => 786432 | 2 => 196608
    | 3 => 786432 | 4 => 196608 | _ => 1024) ≤ 196608
  rcases even_phases e even with h|h|h <;> rw [h] <;> decide

private theorem positive_D (e : ℕ) (even : e%2=0) : 0<D e := by
  change 0 < (match e%6 with
    | 0 => 325 | 1 => 2741 | 2 => 1541
    | 3 => 2741 | 4 => 1541 | _ => 142)
  rcases even_phases e even with h|h|h <;> rw [h] <;> decide

private theorem even_f (e : ℕ) (even : e%2=0) : f e=81000 := by
  change (match e%6 with
    | 0 => 81000 | 1 => 81000 | 2 => 81000
    | 3 => 81000 | 4 => 81000 | _ => 243000)=81000
  rcases even_phases e even with h|h|h <;> rw [h] <;> decide

theorem even_fee (e : ℕ) (he : 64≤e) (even : e%2=0) :
    0<C e ∧ C e%9=1 ∧ EvenCoverActualParent.W (C e)=81000*C e := by
  obtain ⟨pos,unit,fee,_,_,_,_,_,_⟩ := donor e he
  rw [even_f e even] at fee
  exact ⟨pos,unit,fee⟩

/-- The explicit universal relay donor is at the original full W1 tariff,
with strict dyadic shrink independent of the contact clock. -/
theorem even_shrink (t e : ℕ) (he : 64≤e) (even : e%2=0)
    (room : e+18≤a t) :
    2^(a t-e-18)*C e<B t := by
  let d := a t-e-18
  have hd : d+e+18=a t := by dsimp [d]; omega
  have hp : 0<C e := (even_fee e he even).1
  have less : C e<K e*2^e := by
    have z := positive_D e even
    change 0<K e*2^e-D e at hp
    change K e*2^e-D e<K e*2^e
    omega
  have k := Nat.mul_le_mul_right (2^e) (even_K e even)
  have hmul : 2^d*C e<2^d*(196608*2^e) :=
    Nat.mul_lt_mul_of_pos_left (less.trans_le k) (Nat.two_pow_pos d)
  have powEq : (2:ℕ)^d*2^e=2^(a t-18) := by
    rw [←pow_add]
    congr 1
    omega
  have slope : (2:ℕ)^d*(196608*2^e)=3*2^(a t-2) := by
    rw [show (2:ℕ)^d*(196608*2^e)=196608*(2^d*2^e) by ring,powEq,
      show (196608:ℕ)=3*2^16 by decide, mul_assoc,←pow_add]
    rw [show 16+(a t-18)=a t-2 by omega]
  have powB : 4*(2:ℕ)^(a t-2)=2^a t := by
    rw [show (4:ℕ)=2^2 by decide,←pow_add]
    congr 1
    change 2+(812+66*t-2)=812+66*t
    omega
  have head : (2:ℕ)^4≤(2:ℕ)^(a t-2) :=
    Nat.pow_le_pow_right (by decide) (by change 4≤812+66*t-2; omega)
  rw [slope] at hmul
  change 2^d*C e<(2:ℕ)^a t-12
  omega

end CollatzConjecture.PureMersenneUpperDonor
end

section
namespace CollatzConjecture.PreparedPureUpperDonor
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open PureUpperMersenneEntry (b upper_exit)
open UniversalIntegerRelay (M K D C)
open PureMersenneUpperDonor (adjacent even_fee even_shrink)
open CollatzConjecture.PureIntegerRelayTail (C0 C2 C4 atom0 atom2 atom4 mod6 power_split)
open CollatzConjecture.CommonRankNegativeCentre (run)
set_option maxRecDepth 30000
set_option maxHeartbeats 12000000

/-- The even phases of the earlier checked universal donor, now retaining
the explicit contact clocks (instead of dropping them to existentials). -/
theorem even_clock (e : ℕ) (he : 64≤e) (even : e%2=0) :
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) := by
  let w := (2:ℕ)^(e-64)
  have hA : (2:ℕ)^e=2^64*w := power_split he
  have phases : e%6=0 ∨ e%6=2 ∨ e%6=4 := by omega
  rcases phases with ph|ph|ph
  · have hr : w%9=4 := by
      unfold w
      rw [mod6,show (e-64)%6=2 by omega]
      decide
    let v := w/9
    have hw : w=4+9*v := by unfold v;omega
    have eq : C e=C0 v := by
      change K e*2^e-D e=604462909807314587352763+1360041547066457821544448*v
      have kEq : K e=8192 := by
        change (match e%6 with
          | 0 => 8192 | 1 => 786432 | 2 => 196608
          | 3 => 786432 | 4 => 196608 | _ => 1024)=8192
        rw [ph]; decide
      have dEq : D e=325 := by
        change (match e%6 with
          | 0 => 325 | 1 => 2741 | 2 => 1541
          | 3 => 2741 | 4 => 1541 | _ => 142)=325
        rw [ph]; decide
      rw [kEq,dEq,hA,hw]
      omega
    obtain ⟨_,_,_,lo,_⟩ := atom0 v
    dsimp only
    simp only [ph,ite_true]
    rw [eq]
    change shortcutStep^[21] (C0 v)=shortcutStep^[8] (2^e-1)
    rw [hA,hw]
    exact lo
  · have hr : w%9=7 := by
      unfold w
      rw [mod6,show (e-64)%6=4 by omega]
      decide
    let v := w/9
    have hw : w=7+9*v := by unfold v;omega
    have eq : C e=C2 v := by
      change K e*2^e-D e=25387442211907212668828155+32640997129594987717066752*v
      have kEq : K e=196608 := by
        change (match e%6 with
          | 0 => 8192 | 1 => 786432 | 2 => 196608
          | 3 => 786432 | 4 => 196608 | _ => 1024)=196608
        rw [ph]; decide
      have dEq : D e=1541 := by
        change (match e%6 with
          | 0 => 325 | 1 => 2741 | 2 => 1541
          | 3 => 2741 | 4 => 1541 | _ => 142)=1541
        rw [ph]; decide
      rw [kEq,dEq,hA,hw]
      omega
    obtain ⟨_,_,_,lo,_⟩ := atom2 v
    dsimp only
    simp only [ph,show (2:ℕ)≠0 by decide,ite_false]
    rw [eq]
    change shortcutStep^[28] (C2 v)=shortcutStep^[12] (2^e-1)
    rw [hA,hw]
    exact lo
  · have hr : w%9=1 := by
      unfold w
      rw [mod6,show (e-64)%6=0 by omega]
      decide
    let v := w/9
    have hw : w=1+9*v := by unfold v;omega
    have eq : C e=C4 v := by
      change K e*2^e-D e=3626777458843887524116987+32640997129594987717066752*v
      have kEq : K e=196608 := by
        change (match e%6 with
          | 0 => 8192 | 1 => 786432 | 2 => 196608
          | 3 => 786432 | 4 => 196608 | _ => 1024)=196608
        rw [ph]; decide
      have dEq : D e=1541 := by
        change (match e%6 with
          | 0 => 325 | 1 => 2741 | 2 => 1541
          | 3 => 2741 | 4 => 1541 | _ => 142)=1541
        rw [ph]; decide
      rw [kEq,dEq,hA,hw]
      omega
    obtain ⟨_,_,_,lo,_⟩ := atom4 v
    dsimp only
    simp only [ph,show (4:ℕ)≠0 by decide,ite_false]
    rw [eq]
    change shortcutStep^[28] (C4 v)=shortcutStep^[12] (2^e-1)
    rw [hA,hw]
    exact lo

end CollatzConjecture.PreparedPureUpperDonor
end

section
namespace CollatzConjecture.PureSparseJointDonors
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B parent_fee)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (M C K D)

open CollatzConjecture.PureIntegerRelayTail (affine)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

theorem donor_floor (e : ℕ) (he : 64≤e) : 2^e≤C e := by
  have bounds : 1024≤K e ∧ D e≤2741 := by
    have cases : e%6=0 ∨ e%6=1 ∨ e%6=2 ∨ e%6=3 ∨ e%6=4 ∨ e%6=5 := by omega
    rcases cases with h|h|h|h|h|h <;> norm_num [K,D,h]
  have head : 4≤(2:ℕ)^e := (by decide : 4≤(2:ℕ)^2).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  have prod := Nat.mul_le_mul_right ((2:ℕ)^e) bounds.1
  change 2^e≤K e*2^e-D e
  omega

end CollatzConjecture.PureSparseJointDonors
end

section
namespace CollatzConjecture.PurePreparedLowerAnyClock
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open UniversalIntegerRelay (M C)
open PureMersenneUpperDonor (adjacent even_fee even_shrink)
open CollatzConjecture.CommonRankNegativeCentre (run)
set_option maxRecDepth 30000
set_option maxHeartbeats 10000000

abbrev W := EvenCoverActualParent.W

private theorem tower (e : ℕ) : shortcutStep^[e] (M e)=3^e-1 := by
  change shortcutStep^[e] (2^e-1)=3^e-1
  simpa only [Nat.mul_one] using run e 1 (by decide)

theorem lower_exit (t : ℕ) : shortcutStep^[a t] (B t)=3^(a t-4)-1 := by
  let g := a t-4
  have bp : shortcutStep^[5] (B t)=shortcutStep^[1] (M g) :=
    PureReadyMerger26.lower_prepared t
  calc
    _ = shortcutStep^[a t-5] (shortcutStep^[5] (B t)) := by
      rw [←iterate_add_apply,show a t-5+5=a t by unfold a;omega]
    _ = shortcutStep^[a t-5] (shortcutStep^[1] (M g)) :=
      congrArg (shortcutStep^[a t-5]) bp
    _ = shortcutStep^[g] (M g) := by
      rw [←iterate_add_apply,show a t-5+1=g by dsimp [g];unfold a;omega]
    _ = _ := tower g

/-- Short physical donor conversion for any actual prepared parent.
The common donor delay p_l is subtracted before the contact;
even h needs no extra adjacency ticks. -/
theorem any_clock_prepared (t X z h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (prepared : shortcutStep^[a t] X=z)
    (hit : shortcutStep^[H] z=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let δ := if h%2=0 then 0 else 2-J
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ cl+e+J+δ-pl≤a t+J+δ-4 ∧
      shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] X := by
  let e := h+h%2
  let δ := if h%2=0 then 0 else 2-J
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  change 64≤e at he
  change e+18+d≤a t at room
  have even : e%2=0 := by dsimp [e];omega
  obtain ⟨pos,unit,fee⟩ := even_fee e he even
  have sh := even_shrink t e he even (by omega : e+18≤a t)
  have shrink : 2^d*C e<B t :=
    (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega : d≤a t-e-18))).trans_lt sh
  have hpl : pl≤12 := by dsimp [pl];split_ifs <;> decide
  have overhead : cl≤pl+16 := by dsimp [cl,pl];split_ifs <;> decide
  have hit' : shortcutStep^[H+δ] z=shortcutStep^[J+δ] (3^h-1) := by
    rw [Nat.add_comm H δ,Nat.add_comm J δ]
    simp only [iterate_add_apply,hit]
  have prep : shortcutStep^[H+δ] z=shortcutStep^[J+δ] (3^e-1) := by
    by_cases eh : h%2=0
    · simpa only [e,eh,add_zero] using hit'
    · have oh : h%2=1 := by omega
      have ht : 2≤J+δ := by dsimp [δ];rw [ite_eq_right eh];omega
      have es : e=h+1 := by dsimp [e];omega
      rw [es]
      exact hit'.trans (adjacent (J+δ) h ht oh)
  have bridge : shortcutStep^[e+J+δ] (M e)=shortcutStep^[a t+H+δ] X := by
    calc
      _ = shortcutStep^[J+δ] (shortcutStep^[e] (M e)) := by
        rw [←iterate_add_apply,show e+J+δ=J+δ+e by omega]
      _ = shortcutStep^[J+δ] (3^e-1) := congrArg (shortcutStep^[J+δ]) (tower e)
      _ = shortcutStep^[H+δ] z := prep.symm
      _ = shortcutStep^[H+δ] (shortcutStep^[a t] X) :=
        congrArg (shortcutStep^[H+δ]) prepared.symm
      _ = _ := by rw [←iterate_add_apply,show H+δ+a t=a t+H+δ by omega]
  have lc : shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) :=
    PreparedPureUpperDonor.even_clock e he even
  have contact : shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] X := by
    calc
      _ = shortcutStep^[e+J+δ-pl] (shortcutStep^[cl] (C e)) := by
        rw [←iterate_add_apply,show cl+e+J+δ-pl=e+J+δ-pl+cl by omega]
      _ = shortcutStep^[e+J+δ-pl] (shortcutStep^[pl] (M e)) :=
        congrArg (shortcutStep^[e+J+δ-pl]) lc
      _ = shortcutStep^[e+J+δ] (M e) := by
        rw [←iterate_add_apply,show e+J+δ-pl+pl=e+J+δ by omega]
      _ = _ := bridge
  have clk : cl+e+J+δ-pl≤a t+J+δ-4 := by omega
  exact ⟨pos,unit,fee,shrink,clk,contact⟩

/-- An actual lower prepared merger at arbitrary independent clocks
buys a physical smaller exact-W1 donor. Odd target exponents are
rounded up using the two-tick adjacency; even targets need no extra
ticks at all. The donor preparation delay is subtracted, not added
to the parent's actual clock. -/
theorem any_clock_lower (t h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (hit : shortcutStep^[H] (3^(a t-4)-1)=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let δ := if h%2=0 then 0 else 2-J
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ cl+e+J+δ-pl≤a t+J+δ-4 ∧
      shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] (B t) :=
  any_clock_prepared t (B t) (3^(a t-4)-1) h H J d hd he room (lower_exit t) hit

/-- Compared with the original prepared-upper construction, the actual
parent clock loses p_l redundant ticks and the donor loses p_l ticks.
When H=J≥2 this gives the parent clock exactly a+H. -/
theorem any_clock_upper_short (t h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (hit : shortcutStep^[H] (3^(PureUpperMersenneEntry.b t)-17)=shortcutStep^[J] (3^h-1)) :
    let e := h+h%2
    let δ := if h%2=0 then 0 else 2-J
    let cl := if e%6=0 then 21 else 28
    let pl := if e%6=0 then 8 else 12
    0<C e ∧ C e%9=1 ∧ W (C e)=81000*C e ∧
      2^d*C e<B t ∧ cl+e+J+δ-pl≤a t+J+δ-4 ∧
      shortcutStep^[cl+e+J+δ-pl] (C e)=shortcutStep^[a t+H+δ] (9*B t-1) :=
  any_clock_prepared t (9*B t-1) (3^(PureUpperMersenneEntry.b t)-17)
    h H J d hd he room (PureUpperMersenneEntry.upper_exit t) hit

/-- Any physically converted donor supports the prepared parent label
under any strictly larger matching wallet. -/
theorem any_clock_prepared_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t U z h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (prepared : shortcutStep^[a t] U=z)
    (hit : shortcutStep^[H] z=shortcutStep^[J] (3^h-1))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X) (cash : W (C (h+h%2))<W X) :
    P U ↔ P 1 := by
  obtain ⟨_,_,_,_,_,contact⟩ := any_clock_prepared t U z h H J d hd he room prepared hit
  let e := h+h%2
  have even : e%2=0 := by dsimp [e];omega
  let cl := if e%6=0 then 21 else 28
  let pl := if e%6=0 then 8 else 12
  have lc : shortcutStep^[cl] (C e)=shortcutStep^[pl] (M e) :=
    PreparedPureUpperDonor.even_clock e he even
  exact (invariantLabel_of_meet inv contact).symm.trans
    ((invariantLabel_of_meet inv lc).trans
      (UniversalIntegerRelay.tail inv below e (by dsimp [e];omega) (fun _ => cash)))

/-- This lower donor can be purchased under any matching wallet above
its own exact tariff, independently of the relation between H and J. -/
theorem any_clock_label {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t h H J d : ℕ) (hd : 2≤d)
    (he : 64≤h+h%2) (room : h+h%2+18+d≤a t)
    (hit : shortcutStep^[H] (3^(a t-4)-1)=shortcutStep^[J] (3^h-1))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X) (cash : W (C (h+h%2))<W X) :
    P (B t) ↔ P 1 :=
  any_clock_prepared_label inv t (B t) (3^(a t-4)-1) h H J d hd he room
    (lower_exit t) hit below cash

open CollatzConjecture.PureSparseJointDonors (donor_floor)

/-- Arbitrary independent actual prepared mergers suffice for a nested
two-donor receipt when their rounded exponents have the indicated room.
This requires existence of the two contacts, not merely grade proximity. -/
theorem any_clock_joint {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (t hL hU HL JL HU JU : ℕ) (lowFloor : 64≤hL+hL%2) (upFloor : 64≤hU+hU%2)
    (gap : hU+hU%2+18≤hL+hL%2) (room : hL+hL%2+20≤a t)
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[JL] (3^hL-1))
    (hi : shortcutStep^[HU] (3^(PureUpperMersenneEntry.b t)-17)=shortcutStep^[JU] (3^hU-1))
    (below : TriplingAgreementBelowWith W P (B t)) :
    W (C (hU+hU%2))<W (C (hL+hL%2)) ∧ W (C (hL+hL%2))<W (B t) ∧
    (P (B t) ↔ P (9*B t-1)) := by
  let eL := hL+hL%2
  let eU := hU+hU%2
  let dU := a t-eL
  let l := C eL
  let u := C eU
  change 64≤eL at lowFloor
  change 64≤eU at upFloor
  change eU+18≤eL at gap
  change eL+20≤a t at room
  have hdu : 2≤dU := by dsimp [dU];omega
  have roomU : eU+18+dU≤a t := by dsimp [dU];omega
  obtain ⟨_,_,lf,ls,_,_⟩ := any_clock_lower t hL HL JL 2 (by decide) lowFloor (by omega) lo
  obtain ⟨_,_,uf,us,_,_⟩ := any_clock_upper_short t hU HU JU dU hdu upFloor roomU hi
  change W l=81000*l at lf
  change W u=81000*u at uf
  change 4*l<B t at ls
  change 2^dU*u<B t at us
  have ll : W l<W (B t) := by
    have feeB : W (B t)=81000*B t := PureIntegerRelayTail.parent_fee t
    rw [lf,feeB]
    omega
  have floor : (2:ℕ)^eL≤l := donor_floor eL lowFloor
  have pw : (2:ℕ)^dU*2^eL=2^a t := by rw [←pow_add,show dU+eL=a t by dsimp [dU];omega]
  have big : (2:ℕ)^a t≤2^dU*l := by rw [←pw];exact Nat.mul_le_mul_left _ floor
  have bb : B t≤2^dU*l := by
    change 2^a t-12≤2^dU*l
    exact (Nat.sub_le _ _).trans big
  have less : 2^dU*u<2^dU*l := us.trans_le bb
  have ult : u<l := by
    by_contra! hbad
    exact (not_le_of_gt less) (Nat.mul_le_mul_left _ hbad)
  have ul : W u<W l := by rw [uf,lf];omega
  have ownL : TriplingAgreementBelowWith W P l := by
    intro x hx hu hw
    exact below x hx hu (hw.trans ll)
  have lowLabel := any_clock_label inv t hL HL JL 2 (by decide) lowFloor (by omega) lo below ll
  have upLabel := any_clock_prepared_label inv t (9*B t-1)
    (3^(PureUpperMersenneEntry.b t)-17) hU HU JU dU hdu upFloor roomU
    (PureUpperMersenneEntry.upper_exit t) hi ownL ul
  exact ⟨ul,ll,lowLabel.trans upLabel.symm⟩

open PureUpperMersenneEntry (b)

end CollatzConjecture.PurePreparedLowerAnyClock
end

section
namespace CollatzConjecture.PurePreparedAllDepthLinear
open Function TriplingNineStackedThree
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open UniversalIntegerRelay (C)

set_option maxRecDepth 8000
set_option maxHeartbeats 5000000

abbrev W := EvenCoverActualParent.W

/-- The same actual donor pair, with a common physical parent clock exactly
a+M+3 and donor clocks at most a+M-1. The label is conditional on
the strict matching wallet as in the nonquantitative result. -/
def ClockReady (d M t : ℕ) : Prop :=
  ∃ l u : ℕ, 0<l ∧ 0<u ∧ l%9=1 ∧ u%9=1 ∧
    W l=81000*l ∧ W u=81000*u ∧ 2^d*l<B t ∧ 2^d*u<B t ∧
    W u<W l ∧ W l<W (B t) ∧
    (∃ I : ℕ, I≤a t+M-1 ∧
      shortcutStep^[I] l=shortcutStep^[a t+M+3] (B t)) ∧
    (∃ I : ℕ, I≤a t+M-1 ∧
      shortcutStep^[I] u=shortcutStep^[a t+M+3] (9*B t-1)) ∧
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
        TriplingAgreementBelowWith W P (B t) → (P (B t) ↔ P (9*B t-1))

open UniversalIntegerRelay (M donor cheaper)
open PureIntegerRelayTail (sameLabel)

/-- Exactly the comparisons at h, h-7, h-14, ... while the exponent is ≥ 64. -/
def Listed (P : ℕ → Prop) (h : ℕ) : Prop :=
  ∀ j : ℕ, 64 + 7*j ≤ h → (P (C (h-7*j)) ↔ P (9*C (h-7*j)-1))

def ListedReady (n d M t : ℕ) : Prop :=
  ∃ l u : ℕ, 0 < u ∧ u < l ∧ l % 9 = 1 ∧ u % 9 = 1 ∧ 2^d*l < B t ∧
    l = C (a t - n) ∧ u = C (b t + 1) ∧ W u < W l ∧ W l < W (B t) ∧
    (∃ I : ℕ, I ≤ a t + M - 1 ∧
      shortcutStep^[I] l = shortcutStep^[a t+M+3] (B t)) ∧
    (∃ I : ℕ, I ≤ a t + M - 1 ∧
      shortcutStep^[I] u = shortcutStep^[a t+M+3] (9*B t-1)) ∧
    ∀ P : ℕ → Prop, (∀ x, P x ↔ P (shortcutStep x)) →
      Listed P (a t - n) → Listed P (b t+1) → (P (B t) ↔ P (9*B t-1))

/-- Every member of a list has rank at most the initial rank. -/
theorem list_ranks (h j : ℕ) (hj : 64+7*j ≤ h) : W (C (h-7*j)) ≤ W (C h) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [show h-7*(j+1) = h-7*j-7 by omega]
    exact (cheaper (h-7*j) (by omega)).le.trans (ih (by omega))

theorem from_list {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (h : ℕ) (hh : 57 ≤ h) (qs : Listed P h) : P (M h) ↔ P 1 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases stop : h < 64
    · have z : shortcutStep^[h+490] (M h) = 1 := by
        interval_cases h <;> decide +kernel
      exact sameLabel inv (j:=0) (b:=1) z
    · obtain ⟨_,_,_,cl,pl,cu,pu,lo,hi⟩ := donor h (by omega)
      have first : P (C h) ↔ P (9*C h-1) := by simpa using qs 0 (by omega)
      have edge := (sameLabel inv lo).symm.trans (first.trans (sameLabel inv hi))
      apply edge.trans
      apply ih (h-7) (by omega) (by omega)
      intro j hj
      rw [show h-7-7*j = h-7*(j+1) by omega]
      exact qs (j+1) (by omega)

private theorem to_one {P : ℕ → Prop} (inv : ∀ x, P x ↔ P (shortcutStep x))
    (e : ℕ) (he : 64 ≤ e) (qs : Listed P e) : P (C e) ↔ P 1 := by
  obtain ⟨_,_,_,cl,pl,cu,pu,lo,_⟩ := donor e he
  exact (sameLabel inv lo).trans (from_list inv e (by omega) qs)

theorem buy_both (d n t M HL HU : ℕ) (hd : 2≤d) (hn : n%2=0) (hn' : d+18≤n)
    (ht : n+d+64≤t) (hHL : HL≤M+3) (hHU : HU=M+3)
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[HL] (3^(a t-n)-1))
    (hi : shortcutStep^[HU] (3^(b t)-17)=shortcutStep^[HU] (3^(b t)-1)) :
    ClockReady d M t ∧ ListedReady n d M t := by
  let hL := a t-n
  let hU := b t
  let eL := hL+hL%2
  let eU := hU+hU%2
  have eL' : eL=hL := by dsimp [eL,hL,a];omega
  have eU' : eU=hU+1 := by dsimp [eU,hU,b];omega
  have lowFloor : 64≤eL := by rw [eL'];dsimp [hL,a];omega
  have upFloor : 64≤eU := by rw [eU'];dsimp [hU,b];omega
  have lowRoom : eL+18+d≤a t := by rw [eL'];dsimp [hL,a];omega
  have upRoom : eU+18+d≤a t := by rw [eU'];dsimp [hU,b,a];omega
  have gap : eU+18≤eL := by rw [eU',eL'];dsimp [hU,hL,a,b];omega
  have room : eL+20≤a t := by omega
  obtain ⟨lp,lu,lf,ls,lcost,lc⟩ :=
    PurePreparedLowerAnyClock.any_clock_lower t hL HL HL d hd lowFloor lowRoom lo
  obtain ⟨up,uu,uf,us,ucost,uc⟩ :=
    PurePreparedLowerAnyClock.any_clock_upper_short t hU HU HU d hd upFloor upRoom hi
  have hj (P : ℕ → Prop) (inv : ∀ x, P x ↔ P (shortcutStep x))
      (below : TriplingAgreementBelowWith W P (B t)) :
      W (C eU)<W (C eL) ∧ W (C eL)<W (B t) ∧ (P (B t) ↔ P (9*B t-1)) :=
    PurePreparedLowerAnyClock.any_clock_joint inv t hL hU HL HL HU HU
      lowFloor upFloor gap room lo hi below
  obtain ⟨wUL,wLB,_⟩ := hj (fun _ => True) (fun _ => Iff.rfl) (by intro x hx hu hw; rfl)
  let δL := if hL%2=0 then 0 else 2-HL
  let IL := (if eL%6=0 then 21 else 28)+eL+HL+δL-(if eL%6=0 then 8 else 12)
  let δU := if hU%2=0 then 0 else 2-HU
  let IU := (if eU%6=0 then 21 else 28)+eU+HU+δU-(if eU%6=0 then 8 else 12)
  have hδL : δL=0 := by
    have h : hL%2=0 := by dsimp [eL] at eL';omega
    simp [δL,h]
  have hδU : δU=0 := by simp [δU,show 2-HU=0 by omega]
  have lcost' : IL≤a t+HL+δL-4 := lcost
  have ucost' : IU≤a t+HU+δU-4 := ucost
  let extra := M+3-HL
  have lc' : shortcutStep^[IL] (C eL)=shortcutStep^[a t+HL+δL] (B t) := lc
  have lpad : shortcutStep^[extra+IL] (C eL)=shortcutStep^[a t+M+3] (B t) := by
    have eq : a t+M+3=extra+(a t+HL+δL) := by dsimp [extra];omega
    rw [eq,iterate_add_apply,iterate_add_apply,lc']
  have uc' : shortcutStep^[IU] (C eU)=shortcutStep^[a t+HU+δU] (9*B t-1) := uc
  have uexact : shortcutStep^[IU] (C eU)=shortcutStep^[a t+M+3] (9*B t-1) := by
    rw [show a t+M+3=a t+HU+δU by omega]
    exact uc'
  constructor
  · exact ⟨C eL,C eU,lp,up,lu,uu,lf,uf,ls,us,wUL,wLB,
      ⟨extra+IL,by dsimp [extra];omega,lpad⟩,
      ⟨IU,by omega,uexact⟩,
      fun P inv below => (hj P inv below).2.2⟩
  have smaller : C eU < C eL := by
    have uf' : W (C eU) = 81000*C eU := uf
    have lf' : W (C eL) = 81000*C eL := lf
    rw [uf',lf'] at wUL
    omega
  have el : eL = a t - n := eL'
  have eu : eU = b t + 1 := eU'
  refine ⟨C eL,C eU,up,smaller,lu,uu,ls,congrArg C el,congrArg C eu,wUL,wLB,
    ⟨extra+IL,by dsimp [extra];omega,lpad⟩,⟨IU,by omega,uexact⟩,?_⟩
  intro P inv ql qu
  rw [← el] at ql
  rw [← eu] at qu
  have left := (sameLabel inv lpad).symm.trans (to_one inv eL lowFloor ql)
  have right := (sameLabel inv uexact).symm.trans (to_one inv eU upFloor qu)
  exact left.trans right.symm


theorem buy (d n t M HL HU : ℕ) (hd : 2≤d) (hn : n%2=0) (hn' : d+18≤n)
    (ht : n+d+64≤t) (hHL : HL≤M+3) (hHU : HU=M+3)
    (lo : shortcutStep^[HL] (3^(a t-4)-1)=shortcutStep^[HL] (3^(a t-n)-1))
    (hi : shortcutStep^[HU] (3^(b t)-17)=shortcutStep^[HU] (3^(b t)-1)) :
    ClockReady d M t :=
  (buy_both d n t M HL HU hd hn hn' ht hHL hHU lo hi).1

end CollatzConjecture.PurePreparedAllDepthLinear
end
