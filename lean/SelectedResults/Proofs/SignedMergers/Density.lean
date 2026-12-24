import SelectedResults.Proofs.SignedMergers.ParentContacts
import SelectedResults.Proofs.SignedMergers.ProgressionTail

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.PurePreparedDensityFiniteNow`
-/

namespace CollatzConjecture.PurePreparedDensityFiniteNow
open Function Classical
open PureIntegerRelayTail (a B)
open PureUpperMersenneEntry (b)
open PurePreparedAllDepthLinear (ClockReady ListedReady)
open PreparedActualTailNow
open CollatzConjecture.PurePreparedAllDepthLinear (buy_both)
noncomputable section
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

def nDepth (d : ℕ) : ℕ := d+18+d%2
def cutoff (d : ℕ) : ℕ := nDepth d+d+64
def jointBudget (m d : ℕ) : ℝ := 19*(d:ℝ)+2*budget m 0+285
def grade (m r N i : ℕ) : ℕ := r+2^m*N*i

/-- Simultaneous success for the ledger and the two lists from the paper. -/
def bothReady (d M t : ℕ) := ClockReady d M t ∧ ListedReady (nDepth d) d M t

def missing (d m H r N X : ℕ) : Finset ℕ :=
  (Finset.range X).filter (fun i => ¬ bothReady d (m+H) (grade m r N i))

private theorem lower_count (m H r N X n : ℕ) (hn : 4 ≤ n)
    (hr : n ≤ a r) (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => 3^(a (grade m r N i)-4)-1)
      (fun i => 3^(a (grade m r N i)-n)-1) (m+3+H) X).card:ℝ)/(X:ℝ) ≤
      budget m (n-4)/Real.sqrt (H:ℝ)+(2:ℝ)^H/(X:ℝ) := by
  have h := prepared_tail (3^66) ((3^66-1)/8) (a r-4) (a r-n) 1 1 m (n-4) 0 N H X
    (by decide +kernel) (by decide +kernel)
    (by
      have hh : 0 < (3:ℕ)^(a r-4) := by positivity
      omega)
    (by
      have hh : 0 < (3:ℕ)^(a r-n) := by positivity
      omega)
    (by decide) (by decide) (by omega) (by omega) hN hH hX
  have he1 (i : ℕ) : a (grade m r N i)-4=a r-4+66*(2^m*(0+N*i)) := by
    have hg : grade m r N i=r+2^m*(N*i) := by unfold grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have he2 (i : ℕ) : a (grade m r N i)-n=a r-n+66*(2^m*(0+N*i)) := by
    have hg : grade m r N i=r+2^m*(N*i) := by unfold grade;ring
    rw [hg,zero_add]
    unfold a at *
    omega
  have e1 : (fun i => (3:ℕ)^(a (grade m r N i)-4)-1) =
      (fun i => 3^(a r-4)*(3^66)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he1,pow_add,pow_mul]
  have e2 : (fun i => (3:ℕ)^(a (grade m r N i)-n)-1) =
      (fun i => 3^(a r-n)*(3^66)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he2,pow_add,pow_mul]
  rw [e1,e2]
  exact h

private theorem upper_count (m H r N X : ℕ)
    (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((physicalFailures (fun i => 3^(b (grade m r N i))-17)
      (fun i => 3^(b (grade m r N i))-1) (m+3+H) X).card:ℝ)/(X:ℝ) ≤
      budget m 0/Real.sqrt (H:ℝ)+(2:ℝ)^H/(X:ℝ) := by
  have h17 : 17 ≤ (3:ℕ)^(b r) := by
    have h := Nat.pow_le_pow_right (by decide : 1≤(3:ℕ)) (show 3≤b r by unfold b;omega)
    omega
  have h := prepared_tail (3^42) ((3^42-1)/8) (b r) (b r) 17 1 m 0 0 N H X
    (by decide +kernel) (by decide +kernel) h17
    (by
      have hh : 0 < (3:ℕ)^(b r) := by positivity
      omega)
    (by decide) (by decide) (by omega) (by omega) hN hH hX
  have he (i : ℕ) : b (grade m r N i)=b r+42*(2^m*(0+N*i)) := by
    unfold grade b
    ring
  have e1 : (fun i => (3:ℕ)^(b (grade m r N i))-17) =
      (fun i => 3^(b r)*(3^42)^(2^m*(0+N*i))-17) := by
    funext i
    rw [he,pow_add,pow_mul]
  have e2 : (fun i => (3:ℕ)^(b (grade m r N i))-1) =
      (fun i => 3^(b r)*(3^42)^(2^m*(0+N*i))-1) := by
    funext i
    rw [he,pow_add,pow_mul]
  rw [e1,e2]
  exact h

/-- Two actual distinct smaller W1 donors, by the checked buy and the
union of actual finite-clock failure sets. No independence assumption. -/
theorem ready_on_tail (d m H r N X : ℕ) (hd : 2 ≤ d) (hr : cutoff d ≤ r)
    (hN : N%2=1) (hH : 0 < H) (hX : 0 < X) :
    ((missing d m H r N X).card:ℝ)/(X:ℝ) ≤
      jointBudget m d/Real.sqrt (H:ℝ)+2*(2:ℝ)^H/(X:ℝ) := by
  let n := nDepth d
  have h4 : 4 ≤ n := by dsimp [n,nDepth];omega
  have hn : n%2=0 := by dsimp [n,nDepth];omega
  have hn' : d+18≤n := by dsimp [n,nDepth];omega
  have hr' : n+d+64≤r := hr
  have hroom : n≤a r := by unfold a;omega
  let L := physicalFailures (fun i => 3^(a (grade m r N i)-4)-1)
      (fun i => 3^(a (grade m r N i)-n)-1) (m+3+H) X
  let U := physicalFailures (fun i => 3^(b (grade m r N i))-17)
      (fun i => 3^(b (grade m r N i))-1) (m+3+H) X
  have hl : (L.card:ℝ)/(X:ℝ) ≤ budget m (n-4)/Real.sqrt (H:ℝ)+(2:ℝ)^H/(X:ℝ) :=
    lower_count m H r N X n h4 hroom hN hH hX
  have hu : (U.card:ℝ)/(X:ℝ) ≤ budget m 0/Real.sqrt (H:ℝ)+(2:ℝ)^H/(X:ℝ) :=
    upper_count m H r N X hN hH hX
  have hsub : missing d m H r N X ⊆ L∪U := by
    intro i hi
    obtain ⟨hir,hbad⟩ := Finset.mem_filter.mp hi
    by_contra hno
    have hL : i∉L := fun h => hno (Finset.mem_union_left _ h)
    have hU : i∉U := fun h => hno (Finset.mem_union_right _ h)
    have lo : shortcutStep^[m+3+H] (3^(a (grade m r N i)-4)-1)=
      shortcutStep^[m+3+H] (3^(a (grade m r N i)-n)-1) := by
        by_contra hne
        exact hL (Finset.mem_filter.mpr ⟨hir,hne⟩)
    have up : shortcutStep^[m+3+H] (3^(b (grade m r N i))-17)=
      shortcutStep^[m+3+H] (3^(b (grade m r N i))-1) := by
        by_contra hne
        exact hU (Finset.mem_filter.mpr ⟨hir,hne⟩)
    have ht : n+d+64≤grade m r N i := by unfold grade;omega
    exact hbad (buy_both d n (grade m r N i) (m+H) (m+3+H) (m+3+H)
      hd hn hn' ht (by omega) (by omega) lo up)
  have hcard : (missing d m H r N X).card ≤ L.card+U.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have hcardR : ((missing d m H r N X).card:ℝ) ≤ (L.card:ℝ)+(U.card:ℝ) := by exact_mod_cast hcard
  have hxR : (0:ℝ) < X := by exact_mod_cast hX
  have hm := div_le_div_of_nonneg_right hcardR hxR.le
  rw [add_div] at hm
  have hj : n-4 ≤ d+15 := by dsimp [n,nDepth];omega
  have hjR : ((n-4:ℕ):ℝ) ≤ (d:ℝ)+15 := by exact_mod_cast hj
  have hb : budget m (n-4)+budget m 0 ≤ jointBudget m d := by
    rw [budget_linear]
    unfold jointBudget
    linarith
  have hs := div_le_div_of_nonneg_right hb (Real.sqrt_nonneg (H:ℝ))
  rw [add_div] at hs
  calc
    _ ≤ (L.card:ℝ)/(X:ℝ)+(U.card:ℝ)/(X:ℝ) := hm
    _ ≤ (budget m (n-4)/Real.sqrt (H:ℝ)+(2:ℝ)^H/(X:ℝ))+
        (budget m 0/Real.sqrt (H:ℝ)+(2:ℝ)^H/(X:ℝ)) := add_le_add hl hu
    _ = (budget m (n-4)/Real.sqrt (H:ℝ)+budget m 0/Real.sqrt (H:ℝ))+
        2*(2:ℝ)^H/(X:ℝ) := by ring
    _ ≤ _ := add_le_add hs (le_refl _)

/-- Arbitrary initial segments. Discard only cutoff(d) indices,
then apply the uniform actual tail bound on the shifted progression. -/
theorem finite_density_bound (d m H r N X : ℕ) (hd : 2 ≤ d) (hN : N%2=1)
    (hH : 0 < H) (hX : cutoff d < X) :
    ((missing d m H r N X).card:ℝ)/(X:ℝ) ≤
      (cutoff d:ℝ)/(X:ℝ)+jointBudget m d/Real.sqrt (H:ℝ)+2*(2:ℝ)^H/((X-cutoff d:ℕ):ℝ) := by
  let C := cutoff d
  let Y := X-C
  let r' := grade m r N C
  have hY : 0 < Y := by dsimp [Y,C];omega
  have hNpos : 0 < N := by omega
  have hP : 1 ≤ (2:ℕ)^m*N := by
    have hp : 0 < (2:ℕ)^m*N := by positivity
    omega
  have hroom : cutoff d ≤ r' := by
    have hp : C ≤ (2:ℕ)^m*N*C := by
      simpa only [one_mul] using Nat.mul_le_mul_right C hP
    change C ≤ r+2^m*N*C
    omega
  let bad := missing d m H r N X
  let late := missing d m H r' N Y
  have hsub : bad ⊆ Finset.range C ∪ late.image (fun i => C+i) := by
    intro i hi
    obtain ⟨hix,hbad⟩ := Finset.mem_filter.mp hi
    by_cases h : i<C
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr h)
    · have hCi : C ≤ i := by omega
      have hiy : i-C<Y := by dsimp [Y];have hh := Finset.mem_range.mp hix;omega
      have he : grade m r' N (i-C)=grade m r N i := by
        dsimp [r',grade]
        rw [Nat.add_assoc,←Nat.mul_add,show C+(i-C) = i by omega]
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨i-C,?_,by omega⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hiy,by
        rw [he]
        exact hbad⟩
  have hc : bad.card ≤ C+late.card := by
    have h := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [Finset.card_range] at h
    exact h.trans (Nat.add_le_add_left Finset.card_image_le _)
  have hcR : (bad.card:ℝ) ≤ (C:ℝ)+(late.card:ℝ) := by exact_mod_cast hc
  have hXR : (0:ℝ) < X := by exact_mod_cast (show 0<X by omega)
  have hYR : (0:ℝ) < Y := by exact_mod_cast hY
  have hYX : (Y:ℝ) ≤ X := by exact_mod_cast (Nat.sub_le X C)
  have hm := div_le_div_of_nonneg_right hcR hXR.le
  rw [add_div] at hm
  have hlate := ready_on_tail d m H r' N Y hd hroom hN hH hY
  have hh := div_le_div_of_nonneg_left (show (0:ℝ) ≤ late.card by positivity) hYR hYX
  change (bad.card:ℝ)/(X:ℝ) ≤ (C:ℝ)/(X:ℝ)+jointBudget m d/Real.sqrt (H:ℝ)+2*(2:ℝ)^H/(Y:ℝ)
  linarith

/-- Epsilon form of relative natural density one. A fixed H works for
all sufficiently long segments, uniformly in offset and odd stride. -/
theorem density_one_fixed (d m : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H Y : ℕ, 0 < H ∧ ∀ r N X : ℕ, N%2=1 → Y≤X →
      ((missing d m H r N X).card:ℝ)/(X:ℝ) < ε := by
  obtain ⟨h,hh⟩ := exists_nat_gt (max (1:ℝ) (3*jointBudget m d/ε))
  have hh1 : (1:ℝ) < h := (le_max_left _ _).trans_lt hh
  have hh2 : 3*jointBudget m d/ε < h := (le_max_right _ _).trans_lt hh
  have hp : 0 < h := by exact_mod_cast (show (0:ℝ) < h by linarith)
  let H := h^2
  have hH : 0 < H := by dsimp [H];positivity
  have hs : Real.sqrt (H:ℝ)=(h:ℝ) := by
    dsimp [H]
    push_cast
    exact Real.sqrt_sq (by positivity)
  have hclock : jointBudget m d/Real.sqrt (H:ℝ) < ε/3 := by
    rw [hs]
    apply (div_lt_iff₀ (show (0:ℝ) < h by positivity)).2
    have hm := (div_lt_iff₀ hε).1 hh2
    linarith
  let C := cutoff d
  obtain ⟨T,hT⟩ := exists_nat_gt (max (1:ℝ) (3*((C:ℝ)+2*(2:ℝ)^H)/ε))
  have hT1 : (1:ℝ) < T := (le_max_left _ _).trans_lt hT
  have hT2 := (le_max_right (1:ℝ) (3*((C:ℝ)+2*(2:ℝ)^H)/ε)).trans_lt hT
  have hTpos : 0 < T := by exact_mod_cast (show (0:ℝ) < T by linarith)
  refine ⟨H,C+T,hH,?_⟩
  intro r N X hN hX
  have hXC : C < X := by omega
  have hXT : T ≤ X-C := by omega
  have hXTr : (T:ℝ) ≤ ((X-C:ℕ):ℝ) := by exact_mod_cast hXT
  have hTX : (T:ℝ) ≤ X := by exact_mod_cast (show T≤X by omega)
  have hTR : (0:ℝ) < T := by exact_mod_cast hTpos
  have hbig := (div_lt_iff₀ hε).1 hT2
  have hCdiv : (C:ℝ)/(T:ℝ) < ε/3 := by
    apply (div_lt_iff₀ hTR).2
    linarith [show (0:ℝ) ≤ 2*(2:ℝ)^H by positivity]
  have hWdiv : 2*(2:ℝ)^H/(T:ℝ) < ε/3 := by
    apply (div_lt_iff₀ hTR).2
    linarith [show (0:ℝ) ≤ C by positivity]
  have hc := div_le_div_of_nonneg_left (show (0:ℝ) ≤ C by positivity) hTR hTX
  have hw := div_le_div_of_nonneg_left (show (0:ℝ) ≤ 2*(2:ℝ)^H by positivity) hTR hXTr
  have ht := finite_density_bound d m H r N X hd hN hH hXC
  change ((missing d m H r N X).card:ℝ)/(X:ℝ) ≤
    (C:ℝ)/(X:ℝ)+jointBudget m d/Real.sqrt (H:ℝ)+2*(2:ℝ)^H/((X-C:ℕ):ℝ) at ht
  linarith

end
end CollatzConjecture.PurePreparedDensityFiniteNow
