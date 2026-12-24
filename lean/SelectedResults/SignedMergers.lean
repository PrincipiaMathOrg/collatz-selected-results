import SelectedResults.Proofs.SignedMergers.Density

/-!
# Paper 10: two smaller comparisons at almost every exponent

`ClockReady d M t` is the formal notion of a successful parameter. It lets the
comparison at `B t` use every comparison of smaller rank. The paper names a
finite list of them, so its notion is stronger. The observation about growing `d` is not
formalized.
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

open Classical in
/-- The finite bound on the fraction of unsuccessful indices. -/
theorem unsuccessful_fraction (d m H r N X : ℕ) (hd : 2 ≤ d) (hN : N % 2 = 1) (hH : 0 < H)
    (hX : d+18+d%2+d+64 < X) :
    (((Finset.range X).filter fun i => ¬ ClockReady d (m+H) (r+2^m*N*i)).card : ℝ) / X ≤
      ((d+18+d%2+d+64 : ℕ) : ℝ) / X + (19*(d:ℝ) + 2*budget m 0 + 285) / √H +
        2*2^H / ((X-(d+18+d%2+d+64) : ℕ) : ℝ) := by
  have h := finite_density_bound d m H r N X hd hN hH hX
  unfold missing PurePreparedDensityFiniteNow.grade cutoff nDepth jointBudget at h
  convert h using 1

open Classical in
/-- For fixed `d`, successful parameters have density one on each progression. -/
theorem successful_density_one (d m : ℕ) (hd : 2 ≤ d) (ε : ℝ) (hε : 0 < ε) :
    ∃ H Y : ℕ, 0 < H ∧ ∀ r N X : ℕ, N % 2 = 1 → Y ≤ X →
      (((Finset.range X).filter fun i => ¬ ClockReady d (m+H) (r+2^m*N*i)).card : ℝ) / X < ε := by
  obtain ⟨H, Y, hH, h⟩ := density_one_fixed d m hd ε hε
  refine ⟨H, Y, hH, fun r N X hN hX => ?_⟩
  have h := h r N X hN hX
  unfold missing PurePreparedDensityFiniteNow.grade at h
  convert h using 1

end SelectedResults.SignedMergers
