import SelectedResults.Proofs.ReturnCoding.Reducible.MatveevCutoff
import SelectedResults.Proofs.ReturnCoding.SmallCycles.CycleOdd305

/-!
# Paper 08: cycles and return coding

The paper proves its theorem using a bound of Lagarias. The first result below
is a different proof, conditional on Matveev's bound. The second is the finite
statement that can replace the last orbit computation in the paper.
-/

namespace SelectedResults.ReturnCoding
open CollatzConjecture CollatzConjecture.ReturnIncidence
  CollatzConjecture.ReturnIncidenceSize CollatzConjecture.ReturnIncidenceReducibleCutoff

/-- Assuming Matveev's bound, no cycle with minimum at least 7 has a sequence of
return substitutions which ends with one letter occurring once. -/
theorem no_reducible_cycle (matveev : MatveevTwoThree) {x S : ℕ} (positive : 0 < S)
    (cycle : shortcutStep^[S] x = x) (least : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (minimum : ∀ t, x ≤ shortcutStep^[t] x) (large : 7 ≤ x)
    {t : ℕ} (ht : t < S) (maximum : ∀ i, shortcutStep^[i] x ≤ shortcutStep^[t] x) :
    ¬ ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ l, fin.count l = 1 :=
  fun h => ReturnIncidenceMatveevOnly.no_reducible_cycle_of_matveev matveev positive cycle
    least minimum large ht maximum h

/-- A cycle with at most 305 odd steps in a period contains 1. -/
theorem cycle_with_few_odd_steps {x p : ℕ} (hx : 0 < x) (hp : 0 < p)
    (cycle : shortcutStep^[p] x = x) (minimum : ∀ s, x ≤ shortcutStep^[s] x)
    (odd : SignedPrefixGate.oddCount p x ≤ 305) : ∃ k, shortcutStep^[k] x = 1 :=
  CycleOdd305.cycle_odd_305 hx hp cycle minimum odd

end SelectedResults.ReturnCoding
