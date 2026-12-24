import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.Basin
import SelectedResults.Proofs.AffineRank.HartCriterion.Equidist
import SelectedResults.Proofs.AffineRank.HartCriterion.Flux
import SelectedResults.Proofs.AffineRank.HartCriterion.Steer
import SelectedResults.Proofs.AffineRank.HartCriterion.Transfer

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterion`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- **Hart's General Affine Bidirectionality Theorem (`n-e3606f461d`, Theorem (1)).**
For any two positive-slope integer affine forms `P, Q` with distinct odd-slope
normalizations `P.norm ≠ Q.norm`, there exists `B : ℕ` depending ONLY on `(P, Q)`
such that for every finitely-defective binary label `g` whose two colors both
have positive upper density, BOTH orientations of disagreement exceed
`2^k / (log (2^k))^B` on infinitely many dyadic octaves `X = 2^k`. -/
theorem hart_affine_bidirectionality (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    ∃ B : ℕ, ∀ {g : ℕ → Bool},
      HasFinDefects g → HasPosUpperDensity g true → HasPosUpperDensity g false →
      (∀ k₀ : ℕ, ∃ k ≥ k₀,
        ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B <
          (orientCount g P Q true false (2 ^ k) : ℝ)) ∧
      (∀ k₀ : ℕ, ∃ k ≥ k₀,
        ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B <
          (orientCount g P Q false true (2 ^ k) : ℝ)) := by
  obtain ⟨hs⟩ := exists_steering_guarantee P Q hne
  obtain ⟨B, hB⟩ := exists_exponent_summable_adj hs
  refine ⟨B, fun {g} hdef h1 h0 => ?_⟩
  have heq : OddModEquidist g := oddModEquidist_of_transfer transfer_decay hdef
  constructor
  · by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    have hdy : RareOrientDyadic g P Q true false B :=
      ⟨max k₀ 2, le_max_right _ _, fun k hk => by
        simpa using hk₀ k (le_trans (le_max_left _ _) hk)⟩
    have htf : RareOrient g P Q true false B := hdy.toRareOrient
    have hft : RareOrient g P Q false true B := both_orientations_rare hdef heq P Q B htf
    exact not_both_pos_upper_density_of_summable_adj hdef (hB hdef htf hft) h1 h0
  · by_contra hnot
    push Not at hnot
    obtain ⟨k₀, hk₀⟩ := hnot
    have hdy : RareOrientDyadic g P Q false true B :=
      ⟨max k₀ 2, le_max_right _ _, fun k hk => by
        simpa using hk₀ k (le_trans (le_max_left _ _) hk)⟩
    have hft : RareOrient g P Q false true B := hdy.toRareOrient
    have htf : RareOrient g P Q true false B := both_orientations_rare_symm hdef heq P Q B hft
    exact not_both_pos_upper_density_of_summable_adj hdef (hB hdef htf hft) h1 h0

/-- Quantitative Collatz criterion: rareness of either orientation on dyadic octaves
implies both official open steps `NoNontrivialCycle ∧ NoDivergentOrbit`. -/
theorem collatz_of_affine_rare_orientation (hpred : PositiveUnitPredecessorMass)
    (P Q : AffineForm) (hne : P.norm ≠ Q.norm) :
    ∃ B : ℕ,
      (RareOrientDyadic reachesOneBool P Q true false B →
        NoNontrivialCycle ∧ NoDivergentOrbit) ∧
      (RareOrientDyadic reachesOneBool P Q false true B →
        NoNontrivialCycle ∧ NoDivergentOrbit) := by
  obtain ⟨B, hB⟩ := hart_affine_bidirectionality P Q hne
  have hdef : HasFinDefects reachesOneBool := ⟨1, reachesOneBool_finDefect⟩
  refine ⟨B, ?_, ?_⟩
  · intro hrare
    by_contra hbad
    obtain ⟨h1, h0⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hpred hbad
    obtain ⟨k₀, _, hk₀⟩ := hrare
    obtain ⟨k, hk, hlt⟩ := (hB hdef h1 h0).1 k₀
    have hle := hk₀ k hk
    push_cast at hlt hle
    linarith
  · intro hrare
    by_contra hbad
    obtain ⟨h1, h0⟩ := reachesOneBool_both_pos_upper_density_of_not_collatz hpred hbad
    obtain ⟨k₀, _, hk₀⟩ := hrare
    obtain ⟨k, hk, hlt⟩ := (hB hdef h1 h0).2 k₀
    have hle := hk₀ k hk
    push_cast at hlt hle
    linarith

end CollatzConjecture.AffineCriterion
