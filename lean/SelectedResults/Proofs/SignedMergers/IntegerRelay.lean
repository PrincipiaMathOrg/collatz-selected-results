import Mathlib
import SelectedResults.Proofs.Shared.Collatz
import SelectedResults.Proofs.Shared.Shortcut
import SelectedResults.Proofs.SignedMergers.ComparisonRank

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.CommonRankNegativeCentre`
`Collatz.Community.Ledger.CommonRankMixedCentre`
`Collatz.Community.Ledger.MixedBundleTrajectory`
`Collatz.Community.Ledger.MersenneFiveWords`
`Collatz.Community.Ledger.MersenneAdjacentPrice`
`Collatz.Community.Ledger.PureIntegerRelayTail`
`Collatz.Community.Ledger.UniversalIntegerRelay`
-/

section
namespace CollatzConjecture.CommonRankNegativeCentre
open Function

theorem run (k u : ℕ) (pu : 0<u) : shortcutStep^[k] (2^k*u-1)=3^k*u-1 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have pos : 0<2^k*u := Nat.mul_pos (Nat.two_pow_pos _) pu
    have step : shortcutStep (2^(k+1)*u-1) = 2^k*(3*u)-1 := by
      have e : 2^(k+1)*u=2*(2^k*u) := by rw [pow_succ];ring
      have f : 2^k*(3*u)=3*(2^k*u) := by ring
      rw [e,f];simp only [shortcutStep,Nat.even_iff]
      split <;> omega
    rw [iterate_succ_apply,step,ih _ (by omega),pow_succ]
    congr 1;ring

end CollatzConjecture.CommonRankNegativeCentre
end

section
namespace CollatzConjecture.CommonRankMixedCentre
open Function
open CollatzConjecture.CommonRankNegativeCentre (run)

private theorem eleven (u : ℕ) (pos : 0<u) : shortcutStep^[11] (2048*u-17)=2187*u-17 := by
  have f : 2048*u-17=2031+2^11*(u-1) := by omega
  rw [f,shortcutIterate_add_pow,show shortcutStep^[11] 2031=2170 by decide,show shortcutSlope 11 2031=2187 by decide]
  omega

theorem blocks (k u : ℕ) (pos : 17 ≤ u) :
    shortcutStep^[11*k] (2^(11*k)*u-17)=2187^k*u-17 := by
  induction k generalizing u with
  | zero => simp
  | succ k ih =>
    have pp : 0 < 2^(11*k)*u := Nat.mul_pos (Nat.two_pow_pos _) (by omega)
    rw [Nat.mul_succ,iterate_add_apply,pow_add (2:ℕ)]
    have form : 2^(11*k)*2^11*u=2048*(2^(11*k)*u) := by ring
    rw [form,eleven _ pp,show 2187*(2^(11*k)*u)=2^(11*k)*(2187*u) by ring,ih _ (by omega),pow_succ]
    congr 1;ring

end CollatzConjecture.CommonRankMixedCentre
end

section
namespace CollatzConjecture.MixedBundleTrajectory
open Function
open CollatzConjecture.CommonRankNegativeCentre (run)
open CollatzConjecture.CommonRankMixedCentre (blocks)

def a (k : ℕ) := 11*k+9
def B (k v : ℕ) := 2^(a k)*v-12

private theorem factor (k v j : ℕ) (le : j ≤ a k) :
    2^(a k)*v=2^j*(2^(a k-j)*v) := by rw [←Nat.mul_assoc,←pow_add,Nat.add_sub_of_le le]

private theorem lo5 (k v : ℕ) (pv : 0 < v) :
    shortcutStep^[5] (B k v)=3*(2^(a k-5)*v)-1 := by
  let u:=2^(a k-5)*v
  have p : 0 < u := Nat.mul_pos (Nat.two_pow_pos _) pv
  have h:=factor k v 5 (by unfold a;omega)
  change 2^(a k)*v=32*u at h
  have eq : B k v=20+2^5*(u-1) := by unfold B;omega
  rw [eq,shortcutIterate_add_pow,show shortcutStep^[5] 20=2 by decide,show shortcutSlope 5 20=3 by decide]
  change 2+3*(u-1)=3*u-1;omega

private theorem low (k v j : ℕ) (pv : 0 < v) (lo : 5 ≤ j) (hi : j ≤ a k) :
    let u:=3*(2^(a k-j)*v)
    shortcutStep^[j] (B k v)=3^(j-5)*u-1 ∧ shortcutStep^[5] (B k v) ≤ shortcutStep^[j] (B k v) := by
  let u:=3*(2^(a k-j)*v)
  have pos : 0 < u := by dsimp [u];positivity
  have pw : (2:ℕ)^(a k-5)=2^(j-5)*2^(a k-j) := by rw [←pow_add];exact congrArg (fun e : ℕ=>2^e) (by omega)
  have f : 3*(2^(a k-5)*v)=2^(j-5)*u := by rw [pw];dsimp [u];ring
  have out : shortcutStep^[j] (B k v)=3^(j-5)*u-1 := by
    conv_lhs => rw [show j=(j-5)+5 by omega,iterate_add_apply,lo5 _ _ pv,f,run _ _ pos]
  refine ⟨out,?_⟩
  have inc:=Nat.mul_le_mul_right u (Nat.pow_le_pow_left (by decide : (2:ℕ) ≤ 3) (j-5))
  rw [lo5 _ _ pv,f,out];omega

theorem endpoints (k v : ℕ) (pv : 0 < v) :
    shortcutStep^[a k] (B k v)=3^(11*k+5)*v-1 ∧
    shortcutStep^[a k] (9*B k v-1)=3^(7*k+6)*v-17 := by
  constructor
  · have h:=(low k v (a k) pv (by unfold a;omega) le_rfl).1
    simp only [Nat.sub_self,pow_zero,one_mul] at h
    rw [h,show 11*k+5=(a k-5)+1 by unfold a;omega,pow_succ (3:ℕ) (a k-5),Nat.mul_assoc]
  · let u:=2^(a k-9)*v
    have pu : 0 < u := Nat.mul_pos (Nat.two_pow_pos _) pv
    have f:=factor k v 9 (by unfold a;omega)
    change 2^(a k)*v=512*u at f
    have form : 9*B k v-1=4499+2^9*(9*(u-1)) := by unfold B;omega
    have head : shortcutStep^[9] (9*B k v-1)=729*u-17 := by
      rw [form,shortcutIterate_add_pow,show shortcutStep^[9] 4499=712 by decide,show shortcutSlope 9 4499=81 by decide];omega
    have scale : 729*u=2^(11*k)*(729*v) := by dsimp [u];rw [show a k-9=11*k by unfold a;omega];ring
    change shortcutStep^[11*k+9] _=_
    rw [iterate_add_apply,head,scale,blocks _ _ (by omega),pow_add (3:ℕ) (7*k) 6,pow_mul (3:ℕ) 7 k]
    congr 1
    change 2187^k*(729*v)=2187^k*729*v
    ring

end CollatzConjecture.MixedBundleTrajectory
end

section
namespace CollatzConjecture.MersenneFiveWords
open Function
open CollatzConjecture.CommonRankNegativeCentre (run)
set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

def normal (x : ℕ) : Prop :=
  (x%288=244 ∧ ¬2^19 ∣ 56+72*(x/288) ∧ x/288%12≠9) ∨
  (x%144=91 ∧ ¬2^23 ∣ 3*x-1 ∧ x/144%8≠5)

end CollatzConjecture.MersenneFiveWords
end

section
namespace CollatzConjecture.MersenneAdjacentPrice
open Function MersenneFiveWords TriplingNineStackedThree EvenCoverActualParent
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000

theorem exact_fee {x : ℕ} (hx : normal x) : W x=81000*x := by
  have bot : Bottom x := by
    rcases hx with h|h
    · exact Or.inl h.1
    · exact Or.inr (Or.inl h.1)
  have rk:=ThreeOriginalPrices.rank_bottom x bot
  have mult : residueMultiplier x=81 := by
    unfold residueMultiplier weight224
    rcases hx with ⟨row,_,phase⟩|⟨row,_,phase⟩
    · rw [ite_eq_left row,ite_eq_right phase]
    · rw [ite_eq_right (by omega : x%288≠244),ite_eq_left row,ite_eq_right phase]
  have ext : ThreeExtendedSkipRank.W x=81*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rcases hx with ⟨row,low,_⟩|⟨row,low,_⟩ <;>
        rintro (off|⟨bad,hi,_⟩|⟨bad,hi⟩|⟨bad,hi⟩) <;> first | exact off bot | exact low hi | omega),
      ite_eq_right (by rcases hx with h|h <;> rintro ⟨bad,_,_⟩ <;> have :=h.1 <;> omega)]
    unfold residueRank;rw [mult,rk]
  have ns : ¬(x%288=244 ∧ 2^39 ∣ 56+72*(x/288)) := by
    rintro ⟨row,d⟩
    rcases hx with h|h
    · exact h.2.1 ((by decide : (2:ℕ)^19∣2^39).trans d)
    · have :=h.1;omega
  unfold W ThreeLow224RankWindow.W
  rw [ite_eq_right ns];split <;> rw [ext] <;> ring

end CollatzConjecture.MersenneAdjacentPrice
end

section
namespace CollatzConjecture.PureIntegerRelayTail
open Function TriplingNineStackedThree
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem affine (h a d r s : ℕ)
    (base : shortcutStep^[h] a = r) (slope : 3^shortcutOddCount h a*d = s)
    (n : ℕ) : shortcutStep^[h] (a+2^h*(d*n)) = r+s*n := by
  rw [shortcutIterate_add_two_pow_mul, base, ← mul_assoc, slope]

theorem sameLabel {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {h j a b : ℕ} (meet : shortcutStep^[h] a = shortcutStep^[j] b) : P a ↔ P b := by
  have path (r x : ℕ) : P x ↔ P (shortcutStep^[r] x) := by
    induction r with
    | zero => rfl
    | succ k ih => rw [iterate_succ_apply']; exact ih.trans (inv _)
  have p := path h a
  rw [meet] at p
  exact p.trans (path j b).symm

private theorem price314 (x : ℕ) (row : x%288=82)
    (phase : (x/288)%4≠3) (lo : ¬2^22 ∣ 46+162*(x/288))
    (hi : 8 ∣ 46+162*(x/288)) : EvenCoverActualParent.W x=243000*x := by
  have bot : Bottom x := Or.inr (Or.inr row)
  have ext : ThreeExtendedSkipRank.W x=243*x := by
    unfold ThreeExtendedSkipRank.W
    rw [ite_eq_right (by
      rintro (off|⟨bad,_,_⟩|⟨bad,_⟩|⟨_,d⟩)
      · exact off bot
      · omega
      · omega
      · exact lo d),ite_eq_right (by rintro ⟨_,_,bad⟩; exact bad hi)]
    have ix : x=82+288*(x/288) := by omega
    have pr := residueRank_314 (x/288)
    rw [ite_eq_right phase, ←ix] at pr
    exact pr
  unfold EvenCoverActualParent.W ThreeLow224RankWindow.W
  rw [ite_eq_right (by rintro ⟨bad,_⟩; omega)]
  split <;> rw [ext] <;> ring

theorem mod6 (e : ℕ) : (2:ℕ)^e %9=2^(e%6)%9 := by
  have h : (2:ℕ)^6 ≡ 1 [MOD 9] := by decide
  have hm := h.pow (e/6)
  have ee : e=e%6+6*(e/6) := by omega
  have z : (2:ℕ)^e ≡ 2^(e%6) [MOD 9] := by
    conv_lhs => rw [ee,pow_add,pow_mul]
    simpa only [one_pow,mul_one] using hm.mul_left (2^(e%6))
  exact z

def a (t : ℕ) := 812+66*t
def B (t : ℕ) := 2^a t-12
def L (t n : ℕ) := 2^(a t-n)-1

theorem power_split {y z : ℕ} (h : z≤y) :
    (2:ℕ)^y=2^z*2^(y-z) := by rw [←pow_add,Nat.add_sub_of_le h]

theorem parent_fee (t : ℕ) : EvenCoverActualParent.W (B t)=81000*B t := by
  let w := (2:ℕ)^(a t-64)
  have hw : w%9=7 := by
    unfold w
    rw [mod6,show (a t-64)%6=4 by unfold a;omega]
    decide
  have he : w=7+9*(w/9) := by omega
  have hA : (2:ℕ)^a t=2^64*w := power_split (by unfold a;omega)
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal B
  rw [hA,he]
  left; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

def C0 (v : ℕ) := 604462909807314587352763+1360041547066457821544448*v
theorem atom0 (v : ℕ) :
    0<C0 v ∧ C0 v%9=1 ∧ EvenCoverActualParent.W (C0 v)=81000*C0 v ∧
    shortcutStep^[21] (C0 v)=shortcutStep^[8] (2^64*(4+9*v)-1) ∧
    shortcutStep^[40] (9*C0 v-1)=shortcutStep^[20] (2^57*(4+9*v)-1) := by
  have a0 := affine 21 604462909807314587352763 648518346341351424 1891079497931380752383 4254928870345606692864 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 8 73786976294838206463 648518346341351424 1891079497931380752383 4254928870345606692864 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 40 5440166188265831286174866 11132555231232 1916879996223737561087 4312979991503409512448 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 20 576460752303423487 1236950581248 1916879996223737561087 4312979991503409512448 (by decide +kernel) (by decide +kernel) v
  have e0 : C0 v=604462909807314587352763+2^21*(648518346341351424*v) := by unfold C0; omega
  have e1 : 2^64*(4+9*v)-1=73786976294838206463+2^8*(648518346341351424*v) := by omega
  have e2 : 9*C0 v-1=5440166188265831286174866+2^40*(11132555231232*v) := by unfold C0; omega
  have e3 : 2^57*(4+9*v)-1=576460752303423487+2^20*(1236950581248*v) := by omega
  refine ⟨by unfold C0; omega,by unfold C0; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C0
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

def C1 (v : ℕ) := 116056878683004400771790155+130563988518379950868267008*v
theorem atom1 (v : ℕ) :
    0<C1 v ∧ C1 v%9=1 ∧ EvenCoverActualParent.W (C1 v)=81000*C1 v ∧
    shortcutStep^[32] (C1 v)=shortcutStep^[14] (2^64*(8+9*v)-1) ∧
    shortcutStep^[51] (9*C1 v-1)=shortcutStep^[26] (2^57*(8+9*v)-1) := by
  have a0 := affine 32 116056878683004400771790155 30399297484750848 43081154812249267765247 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 14 147573952589676412927 10133099161583616 43081154812249267765247 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 51 1044511908147039606946111394 521838526464 43668922413972021313535 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 26 1152921504606846975 19327352832 43668922413972021313535 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have e0 : C1 v=116056878683004400771790155+2^32*(30399297484750848*v) := by unfold C1; omega
  have e1 : 2^64*(8+9*v)-1=147573952589676412927+2^14*(10133099161583616*v) := by omega
  have e2 : 9*C1 v-1=1044511908147039606946111394+2^51*(521838526464*v) := by unfold C1; omega
  have e3 : 2^57*(8+9*v)-1=1152921504606846975+2^26*(19327352832*v) := by omega
  refine ⟨by unfold C1; omega,by unfold C1; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C1
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

def C2 (v : ℕ) := 25387442211907212668828155+32640997129594987717066752*v
theorem atom2 (v : ℕ) :
    0<C2 v ∧ C2 v%9=1 ∧ EvenCoverActualParent.W (C2 v)=81000*C2 v ∧
    shortcutStep^[28] (C2 v)=shortcutStep^[12] (2^64*(7+9*v)-1) ∧
    shortcutStep^[47] (9*C2 v-1)=shortcutStep^[24] (2^57*(7+9*v)-1) := by
  have a0 := affine 28 25387442211907212668828155 121597189939003392 16753782426985826353151 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 12 129127208515966861311 40532396646334464 16753782426985826353151 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 47 228486979907164914019453394 2087354105856 16982358716544674955263 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 24 1008806316530991103 77309411328 16982358716544674955263 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have e0 : C2 v=25387442211907212668828155+2^28*(121597189939003392*v) := by unfold C2; omega
  have e1 : 2^64*(7+9*v)-1=129127208515966861311+2^12*(40532396646334464*v) := by omega
  have e2 : 9*C2 v-1=228486979907164914019453394+2^47*(2087354105856*v) := by unfold C2; omega
  have e3 : 2^57*(7+9*v)-1=1008806316530991103+2^24*(77309411328*v) := by omega
  refine ⟨by unfold C2; omega,by unfold C2; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C2
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

def C3 (v : ℕ) := 72535549176877750482367819+130563988518379950868267008*v
theorem atom3 (v : ℕ) :
    0<C3 v ∧ C3 v%9=1 ∧ EvenCoverActualParent.W (C3 v)=81000*C3 v ∧
    shortcutStep^[32] (C3 v)=shortcutStep^[14] (2^64*(5+9*v)-1) ∧
    shortcutStep^[51] (9*C3 v-1)=shortcutStep^[26] (2^57*(5+9*v)-1) := by
  have a0 := affine 32 72535549176877750482367819 30399297484750848 26925721757655792353279 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 14 92233720368547758079 10133099161583616 26925721757655792353279 48466299163780426235904 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 51 652819942591899754341310370 521838526464 27293076508732513320959 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 26 720575940379279359 19327352832 27293076508732513320959 49127537715718523977728 (by decide +kernel) (by decide +kernel) v
  have e0 : C3 v=72535549176877750482367819+2^32*(30399297484750848*v) := by unfold C3; omega
  have e1 : 2^64*(5+9*v)-1=92233720368547758079+2^14*(10133099161583616*v) := by omega
  have e2 : 9*C3 v-1=652819942591899754341310370+2^51*(521838526464*v) := by unfold C3; omega
  have e3 : 2^57*(5+9*v)-1=720575940379279359+2^26*(19327352832*v) := by omega
  refine ⟨by unfold C3; omega,by unfold C3; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C3
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

def C4 (v : ℕ) := 3626777458843887524116987+32640997129594987717066752*v
theorem atom4 (v : ℕ) :
    0<C4 v ∧ C4 v%9=1 ∧ EvenCoverActualParent.W (C4 v)=81000*C4 v ∧
    shortcutStep^[28] (C4 v)=shortcutStep^[12] (2^64*(1+9*v)-1) ∧
    shortcutStep^[47] (9*C4 v-1)=shortcutStep^[24] (2^57*(1+9*v)-1) := by
  have a0 := affine 28 3626777458843887524116987 121597189939003392 2393397489569403764735 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 12 18446744073709551615 40532396646334464 2393397489569403764735 21540577406124633882624 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 47 32640997129594987717052882 2087354105856 2426051245220667850751 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 24 144115188075855871 77309411328 2426051245220667850751 21834461206986010656768 (by decide +kernel) (by decide +kernel) v
  have e0 : C4 v=3626777458843887524116987+2^28*(121597189939003392*v) := by unfold C4; omega
  have e1 : 2^64*(1+9*v)-1=18446744073709551615+2^12*(40532396646334464*v) := by omega
  have e2 : 9*C4 v-1=32640997129594987717052882+2^47*(2087354105856*v) := by unfold C4; omega
  have e3 : 2^57*(1+9*v)-1=144115188075855871+2^24*(77309411328*v) := by omega
  refine ⟨by unfold C4; omega,by unfold C4; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply MersenneAdjacentPrice.exact_fee
  unfold MersenneFiveWords.normal C4
  right; refine ⟨by omega,?_,by omega⟩
  rintro ⟨q,hq⟩
  norm_num at hq
  omega

def C5 (v : ℕ) := 37778931862957161709426+170005193383307227693056*v
theorem atom5 (v : ℕ) :
    0<C5 v ∧ C5 v%9=1 ∧ EvenCoverActualParent.W (C5 v)=243000*C5 v ∧
    shortcutStep^[15] (C5 v)=shortcutStep^[5] (2^64*(2+9*v)-1) ∧
    shortcutStep^[34] (9*C5 v-1)=shortcutStep^[17] (2^57*(2+9*v)-1) := by
  have a0 := affine 15 37778931862957161709426 5188146770730811392 280159925619463815167 1260719665287587168256 (by decide +kernel) (by decide +kernel) v
  have a1 := affine 5 36893488147419103231 5188146770730811392 280159925619463815167 1260719665287587168256 (by decide +kernel) (by decide +kernel) v
  have a2 := affine 34 340010386766614455384833 89060441849856 283982221662775934975 1277919997482491707392 (by decide +kernel) (by decide +kernel) v
  have a3 := affine 17 288230376151711743 9895604649984 283982221662775934975 1277919997482491707392 (by decide +kernel) (by decide +kernel) v
  have e0 : C5 v=37778931862957161709426+2^15*(5188146770730811392*v) := by unfold C5; omega
  have e1 : 2^64*(2+9*v)-1=36893488147419103231+2^5*(5188146770730811392*v) := by omega
  have e2 : 9*C5 v-1=340010386766614455384833+2^34*(89060441849856*v) := by unfold C5; omega
  have e3 : 2^57*(2+9*v)-1=288230376151711743+2^17*(9895604649984*v) := by omega
  refine ⟨by unfold C5; omega,by unfold C5; omega,?_,by rw [e0,e1,a0,a1],by rw [e2,e3,a2,a3]⟩
  apply price314
  · unfold C5; omega
  · unfold C5; omega
  · unfold C5
    rintro ⟨q,hq⟩
    norm_num at hq
    omega
  · unfold C5
    refine ⟨(46+162*((37778931862957161709426+170005193383307227693056*v)/288))/8,?_⟩
    omega

end CollatzConjecture.PureIntegerRelayTail
end

section
namespace CollatzConjecture.UniversalIntegerRelay
open Function TriplingNineStackedThree
open CollatzConjecture.PureIntegerRelayTail (C0 C1 C2 C3 C4 C5 atom0 atom1 atom2 atom3 atom4 atom5 mod6 power_split sameLabel)
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

abbrev W := EvenCoverActualParent.W
def M (h : ℕ) := 2^h-1
def K (h : ℕ) : ℕ := match h%6 with
  | 0 => 8192
  | 1 => 786432
  | 2 => 196608
  | 3 => 786432
  | 4 => 196608
  | _ => 1024
def D (h : ℕ) : ℕ := match h%6 with
  | 0 => 325
  | 1 => 2741
  | 2 => 1541
  | 3 => 2741
  | 4 => 1541
  | _ => 142
def f (h : ℕ) : ℕ := match h%6 with
  | 0 => 81000
  | 1 => 81000
  | 2 => 81000
  | 3 => 81000
  | 4 => 81000
  | _ => 243000
def A (h : ℕ) : ℕ := match h%6 with
  | 0 => 8192
  | 1 => 786432
  | 2 => 196608
  | 3 => 786432
  | 4 => 196608
  | _ => 3072
def F (h : ℕ) : ℕ := match h%6 with
  | 0 => 325
  | 1 => 2741
  | 2 => 1541
  | 3 => 2741
  | 4 => 1541
  | _ => 426

def C (h : ℕ) := K h*2^h-D h

private theorem phase (h : ℕ) : h%6=0 ∨ h%6=1 ∨ h%6=2 ∨ h%6=3 ∨ h%6=4 ∨ h%6=5 := by omega

/-- The same exact-price donor at arbitrary Mersenne exponent, all six phases. -/
theorem donor (h : ℕ) (hh : 64≤h) :
    0<C h ∧ C h%9=1 ∧ W (C h)=f h*C h ∧
    ∃ cl pl cu pu : ℕ,
      shortcutStep^[cl] (C h)=shortcutStep^[pl] (M h) ∧
      shortcutStep^[cu] (9*C h-1)=shortcutStep^[pu] (M (h-7)) := by
  let w := (2:ℕ)^(h-64)
  have hA : (2:ℕ)^h=2^64*w := power_split hh
  have hJ : (2:ℕ)^(h-7)=2^57*w := by
    unfold w
    rw [←pow_add]
    congr 1
    omega
  rcases phase h with ph|ph|ph|ph|ph|ph
  · have hr : w%9=4 := by
      unfold w
      rw [mod6,show (h-64)%6=2 by omega]
      decide
    let v := w/9
    have hw : w=4+9*v := by unfold v;omega
    have eq : C h=C0 v := by
      unfold C
      rw [show K h=8192 by simp [K,ph],show D h=325 by simp [D,ph],hA,hw]
      unfold C0
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom0 v
    rw [eq]
    refine ⟨pos,unit,?_,21,8,40,20,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=8 := by
      unfold w
      rw [mod6,show (h-64)%6=3 by omega]
      decide
    let v := w/9
    have hw : w=8+9*v := by unfold v;omega
    have eq : C h=C1 v := by
      unfold C
      rw [show K h=786432 by simp [K,ph],show D h=2741 by simp [D,ph],hA,hw]
      unfold C1
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom1 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=7 := by
      unfold w
      rw [mod6,show (h-64)%6=4 by omega]
      decide
    let v := w/9
    have hw : w=7+9*v := by unfold v;omega
    have eq : C h=C2 v := by
      unfold C
      rw [show K h=196608 by simp [K,ph],show D h=1541 by simp [D,ph],hA,hw]
      unfold C2
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom2 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=5 := by
      unfold w
      rw [mod6,show (h-64)%6=5 by omega]
      decide
    let v := w/9
    have hw : w=5+9*v := by unfold v;omega
    have eq : C h=C3 v := by
      unfold C
      rw [show K h=786432 by simp [K,ph],show D h=2741 by simp [D,ph],hA,hw]
      unfold C3
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom3 v
    rw [eq]
    refine ⟨pos,unit,?_,32,14,51,26,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=1 := by
      unfold w
      rw [mod6,show (h-64)%6=0 by omega]
      decide
    let v := w/9
    have hw : w=1+9*v := by unfold v;omega
    have eq : C h=C4 v := by
      unfold C
      rw [show K h=196608 by simp [K,ph],show D h=1541 by simp [D,ph],hA,hw]
      unfold C4
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom4 v
    rw [eq]
    refine ⟨pos,unit,?_,28,12,47,24,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi
  · have hr : w%9=2 := by
      unfold w
      rw [mod6,show (h-64)%6=1 by omega]
      decide
    let v := w/9
    have hw : w=2+9*v := by unfold v;omega
    have eq : C h=C5 v := by
      unfold C
      rw [show K h=1024 by simp [K,ph],show D h=142 by simp [D,ph],hA,hw]
      unfold C5
      omega
    obtain ⟨pos,unit,fee,lo,hi⟩ := atom5 v
    rw [eq]
    refine ⟨pos,unit,?_,15,5,34,17,?_,?_⟩
    · simpa only [f,ph] using fee
    · unfold M; rw [hA,hw]; exact lo
    · unfold M; rw [hJ,hw]; exact hi

theorem exact_price (h : ℕ) (hh : 64≤h) :
    W (C h)=81000*(A h*2^h-F h) := by
  rw [(donor h hh).2.2.1]
  rcases phase h with ph|ph|ph|ph|ph|ph <;>
    simp only [C,K,D,f,A,F,ph] <;> omega

/-- Every subsequent donor is strictly cheaper, at the original rank. -/
theorem cheaper (h : ℕ) (hh : 71≤h) : W (C (h-7))<W (C h) := by
  rw [exact_price (h-7) (by omega),exact_price h (by omega)]
  have hp : (2:ℕ)^h=128*2^(h-7) := power_split (by omega : 7≤h)
  have pos : 0<(2:ℕ)^(h-7) := Nat.two_pow_pos _
  rw [hp]
  rcases phase h with ph|ph|ph|ph|ph|ph
  · have ph' : (h-7)%6=5 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=0 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=1 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=2 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=3 := by omega
    simp only [A,F,ph,ph']
    omega
  · have ph' : (h-7)%6=4 := by omega
    simp only [A,F,ph,ph']
    omega

private theorem terminal {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    (h : ℕ) (lo : 57≤h) (hi : h≤63) : P (M h) ↔ P 1 := by
  have z : shortcutStep^[h+490] (M h)=1 := by
    interval_cases h <;> decide +kernel
  exact sameLabel inv (j:=0) (b:=1) z

/-- One affordable first donor suffices at any exponent; all subsequent
payments strictly decrease, terminating in the seven finite ordinary labels. -/
theorem tail {P : ℕ → Prop} (inv : ∀ n, P n ↔ P (shortcutStep n))
    {X : ℕ} (below : TriplingAgreementBelowWith W P X)
    (h : ℕ) (hh : 57≤h) (paid : 64≤h → W (C h)<W X) : P (M h) ↔ P 1 := by
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    by_cases stop : h<64
    · exact terminal inv h hh (by omega)
    · have h64 : 64≤h := by omega
      obtain ⟨pos,unit,fee,cl,pl,cu,pu,lo,hi⟩ := donor h h64
      have edge := (sameLabel inv lo).symm.trans ((below _ pos unit (paid h64)).trans (sameLabel inv hi))
      apply edge.trans
      apply ih (h-7) (by omega) (by omega)
      intro next
      exact (cheaper h (by omega)).trans (paid h64)

open PureIntegerRelayTail (a B)

end CollatzConjecture.UniversalIntegerRelay
end
