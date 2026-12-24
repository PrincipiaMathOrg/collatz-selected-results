import SelectedResults

/-! The main theorems, with the axioms each one uses. `verify.py` reads this output. -/

open SelectedResults

#print axioms HankelRank.dependent_iff_constant
#print axioms HankelRank.dependent_iff_first_two_equal
#print axioms MovingPieces.three_valley_denominator
#print axioms AffineMergers.merger_on_residue_class
#print axioms AffineRank.collatz_of_dependence
#print axioms AffineRank.independent_on_common_intervals
#print axioms ReturnCoding.no_reducible_cycle
#print axioms ReturnCoding.cycle_with_few_odd_steps
#print axioms Companions.motif_companion
#print axioms Companions.motif_not_least_unbounded
#print axioms Companions.block_companion
#print axioms Companions.block_not_least_unbounded
#print axioms Companions.block_not_least_cycle
#print axioms SignedMergers.unmerged_fraction
#print axioms SignedMergers.unsuccessful_fraction
#print axioms SignedMergers.successful_density_one
