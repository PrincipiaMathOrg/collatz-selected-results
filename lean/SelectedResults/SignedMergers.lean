import SelectedResults.Proofs.SignedMergers.Growing

/-!
# Paper 10: two smaller comparisons at almost every exponent

The earlier formulation `ClockReady` allows every comparison of smaller rank.
The finite-list results use `ListedReady`, with exactly the two lists in Section 5.
The definition also fixes both smaller starting values and the meeting times.
-/

namespace SelectedResults.SignedMergers
open CollatzConjecture CollatzConjecture.SymbolicMergerTailNow
  CollatzConjecture.SymbolicAffineFairBits CollatzConjecture.SymbolicSurvivalDirectNow
  CollatzConjecture.PreparedActualTailNow CollatzConjecture.PurePreparedAllDepthLinear
  CollatzConjecture.PurePreparedDensityFiniteNow

/-- The fraction of words on which a pair has not merged decays as `1/√H`. -/
theorem unmerged_fraction (s : State) (hs : s ≠ (0,0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, 0 < H →
      c / √H ≤ surv absorb H s ∧ surv absorb H s ≤ C s / √H :=
  sharp_tail s hs

open scoped Classical

/-- Membership of all the named comparisons in the lower-rank set. -/
theorem list_ranks (h j : ℕ) (hj : 64 + 7*j ≤ h) :
    W (UniversalIntegerRelay.C (h-7*j)) ≤ W (UniversalIntegerRelay.C h) :=
  PurePreparedAllDepthLinear.list_ranks h j hj

private theorem fewer_failures (d m H r N X : ℕ) (s : ℕ → Prop)
    (ok : ∀ t, bothReady d (m+H) t → s t) :
    (((Finset.range X).filter fun i => ¬ s (r+2^m*N*i)).card : ℝ) / X ≤
      ((missing d m H r N X).card : ℝ) / X := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Nat.cast_le.mpr
  apply Finset.card_le_card
  intro i hi
  obtain ⟨h,fail⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨h,fun p => fail (ok _ p)⟩

/-- The finite bound on the fraction of unsuccessful indices. -/
theorem unsuccessful_fraction (d m H r N X : ℕ) (hd : 2 ≤ d) (hN : N % 2 = 1) (hH : 0 < H)
    (hX : d+18+d%2+d+64 < X) :
    (((Finset.range X).filter fun i => ¬ ClockReady d (m+H) (r+2^m*N*i)).card : ℝ) / X ≤
      ((d+18+d%2+d+64 : ℕ) : ℝ) / X + (19*(d:ℝ) + 2*budget m 0 + 285) / √H +
        2*2^H / ((X-(d+18+d%2+d+64) : ℕ) : ℝ) := by
  have h := finite_density_bound d m H r N X hd hN hH hX
  exact (fewer_failures d m H r N X (ClockReady d (m+H)) (fun _ e => e.1)).trans h

/-- For fixed `d`, successful parameters have density one on each progression. -/
theorem successful_density_one (d m : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H Y : ℕ, 0 < H ∧ ∀ r N X : ℕ, N % 2 = 1 → Y ≤ X →
      (((Finset.range X).filter fun i => ¬ ClockReady d (m+H) (r+2^m*N*i)).card : ℝ) / X < ε := by
  obtain ⟨H, Y, hH, h⟩ := density_one_fixed d m hd ε hε
  refine ⟨H, Y, hH, fun r N X hN hX => ?_⟩
  exact lt_of_le_of_lt (fewer_failures d m H r N X (ClockReady d (m+H)) (fun _ e => e.1))
    (h r N X hN hX)

/-- With only the two specified lists, the finite bound on the fraction of unsuccessful indices. -/
theorem listed_unsuccessful_fraction (d m H r N X : ℕ) (hd : 2 ≤ d) (hN : N % 2 = 1) (hH : 0 < H)
    (hX : d+18+d%2+d+64 < X) :
    (((Finset.range X).filter fun i => ¬ ListedReady (nDepth d) d (m+H) (r+2^m*N*i)).card : ℝ) / X ≤
      ((d+18+d%2+d+64 : ℕ) : ℝ) / X + (19*(d:ℝ) + 2*budget m 0 + 285) / √H +
        2*2^H / ((X-(d+18+d%2+d+64) : ℕ) : ℝ) := by
  have h := finite_density_bound d m H r N X hd hN hH hX
  exact (fewer_failures d m H r N X (ListedReady (nDepth d) d (m+H)) (fun _ e => e.2)).trans h

/-- For fixed `d`, parameters satisfying the finite-list condition have density one on each progression. -/
theorem listed_density_one (d m : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H Y : ℕ, 0 < H ∧ ∀ r N X : ℕ, N % 2 = 1 → Y ≤ X →
      (((Finset.range X).filter fun i => ¬ ListedReady (nDepth d) d (m+H) (r+2^m*N*i)).card : ℝ) / X < ε := by
  obtain ⟨H, Y, hH, h⟩ := density_one_fixed d m hd ε hε
  refine ⟨H, Y, hH, fun r N X hN hX => ?_⟩
  exact lt_of_le_of_lt (fewer_failures d m H r N X (ListedReady (nDepth d) d (m+H)) (fun _ e => e.2))
    (h r N X hN hX)

open SymbolicFiniteWordMassNow

/-- Express both inequalities as actual word counts. -/
theorem word_fraction (s : State) (hs : s ≠ (0,0)) :
    ∃ c : ℝ, 0 < c ∧ ∀ H : ℕ, 0 < H →
      c / Real.sqrt H ≤ ((badWords s H).card:ℝ) / (2:ℝ)^H ∧
      ((badWords s H).card:ℝ) / (2:ℝ)^H ≤ C s / Real.sqrt H := by
  obtain ⟨c,hc,h⟩ := unmerged_fraction s hs
  exact ⟨c,hc,fun H hH => by rw [bad_mass]; exact h H hH⟩

/-- The upper bound includes the state that is already absorbed. -/
theorem all_states_upper (s : State) (H : ℕ) (hH : 0 < H) :
    ((badWords s H).card:ℝ) / (2:ℝ)^H ≤ C s / Real.sqrt H := by
  rw [bad_mass]
  exact upper s H hH

open Filter
open scoped Topology

set_option maxRecDepth 8000 in
/-- The final remark of Section 5. The bound tends to zero even when d
varies with X, uniformly in the offset and odd stride. -/
theorem listed_growing (d : ℕ → ℕ) (m : ℕ) (hd : ∀ X, 2 ≤ d X)
    (slow : Tendsto (fun X => (d X:ℝ)/√(Real.log X)) atTop (𝓝 0)) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ r N : ℕ, N % 2 = 1 →
      (((Finset.range X).filter fun i =>
        ¬ ListedReady (nDepth (d X)) (d X) (m + Nat.log 2 X / 2) (r+2^m*N*i)).card : ℝ) / X < ε := by
  filter_upwards [growing_bound d m slow ε he] with X h
  intro r N hN
  exact (listed_unsuccessful_fraction (d X) m (Nat.log 2 X / 2) r N X
    (hd X) hN h.1 h.2.1).trans_lt h.2.2

end SelectedResults.SignedMergers
