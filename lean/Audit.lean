import SelectedResults

/-! The main theorems, with the axioms each one uses. `verify.py` reads this output. -/

open SelectedResults

#print axioms HankelRank.dependent_iff_constant
#print axioms HankelRank.dependent_iff_first_two_equal
#print axioms HankelRank.rank_form
#print axioms HankelRank.exact_rank
#print axioms HankelRank.binary_rank
#print axioms MovingPieces.three_valley_denominator
#print axioms MovingPieces.reduced_denominator
#print axioms MovingPieces.unbounded_cancellation
#print axioms MovingPieces.three_valley_bits
#print axioms MovingPieces.fixed_valleys
#print axioms MovingPieces.primitive_pairs
#print axioms MovingPieces.long_pieces
#print axioms MovingPieces.sparse_factor
#print axioms MovingPieces.factor_bound
#print axioms MovingPieces.bounds_of_factors
#print axioms MovingPieces.square_of_pair_root
#print axioms AffineMergers.merger_on_residue_class
#print axioms AffineMergers.first_bound
#print axioms AffineMergers.both_bounds
#print axioms AffineMergers.simultaneous_mergers
#print axioms AffineRank.collatz_of_dependence
#print axioms AffineRank.independent_on_common_intervals
#print axioms AffineRank.all_functionals_of_hart
#print axioms AffineRank.independence_of_hart
#print axioms ReturnCoding.no_reducible_cycle
#print axioms ReturnCoding.cycle_with_few_odd_steps
#print axioms ReturnCoding.matveev_of_lagarias
#print axioms ReturnCoding.no_singleton_of_lagarias
#print axioms ReturnCoding.maximal_counts
#print axioms Companions.motif_companion
#print axioms Companions.motif_not_least_unbounded
#print axioms Companions.block_companion
#print axioms Companions.block_not_least_unbounded
#print axioms Companions.block_not_least_cycle
#print axioms Companions.explicit_motif
#print axioms Companions.explicit_block
#print axioms SignedMergers.unmerged_fraction
#print axioms SignedMergers.list_ranks
#print axioms SignedMergers.unsuccessful_fraction
#print axioms SignedMergers.successful_density_one
#print axioms SignedMergers.listed_unsuccessful_fraction
#print axioms SignedMergers.listed_density_one
#print axioms SignedMergers.word_fraction
#print axioms SignedMergers.all_states_upper
#print axioms SignedMergers.listed_growing
