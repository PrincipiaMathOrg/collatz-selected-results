import SelectedResults.Proofs.ReturnCoding.Terminal
import SelectedResults.Proofs.Shared.LogGap
import SelectedResults.Proofs.ReturnCoding.Reducible.MatveevCutoff
import SelectedResults.Proofs.ReturnCoding.SmallCycles.CycleOdd305

/-!
# Paper 08: cycles and return coding

The final two theorems start from the bound of Lagarias quoted in the paper.
They reuse the original cutoff argument by deriving its two-log estimate.
The finite result about 305 odd steps is unconditional.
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

open Function
open Real

/-- The specialization of the two-log estimate used by the original proof. -/
theorem matveev_of_lagarias (hl : LagariasInput) : MatveevTwoThree := by
  intro S K hs hk _
  have s : (1:ℝ) ≤ S := by exact_mod_cast hs
  have l2 : (1:ℝ)/2 ≤ log 2 := by linarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<2 by norm_num)]
  have l3 : (1:ℝ)/2 ≤ log 3 := by linarith [one_sub_inv_le_log_of_pos (show (0:ℝ)<3 by norm_num)]
  have lower := log_ratio_gap hl S K hs hk
  have big : (100000:ℝ) ≤ matveevConst := by
    unfold matveevConst
    rw [log_one]
    have h := Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) (by norm_num : (0:ℝ) ≤ 4.5)
    linarith
  have ls := log_nonneg s
  have scale : 100000 * (1+log S) * (1/2) * (1/2) ≤
      matveevConst * (1+log S) * log 2 * log 3 := by
    gcongr
  apply lt_of_lt_of_le _ lower
  linarith [log_le_sub_one_of_pos (show (0:ℝ)<4800 by norm_num)]

/-- No singleton at the minimum of any nontrivial cycle, using the paper’s input. -/
theorem no_singleton_of_lagarias (hl : LagariasInput) {x S : ℕ} (pos : 0 < S)
    (cycle : shortcutStep^[S] x = x)
    (least : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (minimum : ∀ t, x ≤ shortcutStep^[t] x) (nontrivial : 1 < x) :
    ¬ ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ l, fin.count l = 1 := by
  have large : 7 ≤ x := by
    by_contra! small
    have both := And.intro (minimum 1) (minimum 4)
    interval_cases x <;> norm_num [iterate_succ_apply, shortcutStep, Nat.even_iff] at both
  have per : IsPeriodicPt shortcutStep S x := cycle
  obtain ⟨t, ht, max⟩ := (Finset.range S).exists_max_image (fun i => shortcutStep^[i] x)
    ⟨0, Finset.mem_range.mpr pos⟩
  apply ReturnCoding.no_reducible_cycle (matveev_of_lagarias hl) pos cycle least minimum large (Finset.mem_range.mp ht)
  intro i
  rw [← per.iterate_mod_apply i]
  exact max _ (Finset.mem_range.mpr (Nat.mod_lt _ pos))

/-- The second assertion of Theorem 1. Each letter occurs, and starting
at any occurrence gives at least three distinct counts between returns. -/
theorem maximal_counts (hl : LagariasInput) {x S : ℕ} (pos : 0 < S)
    (cycle : shortcutStep^[S] x = x)
    (least : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (minimum : ∀ t, x ≤ shortcutStep^[t] x) (nontrivial : 1 < x)
    {gs : List (List Bool × ℕ)} {fin : List Bool} {uf : Bool → List Bool}
    (chain : RChain (word x S) single gs fin uf) (maximal : Maximal fin) (A : Bool) :
    (∃ ns, CircularGaps fin A ns) ∧ ∀ ns, CircularGaps fin A ns → 3 ≤ ns.toFinset.card := by
  obtain ⟨_,h⟩ := ReturnIncidenceEightRChain.rchain_good cycle chain 0
    ReturnIncidenceEightRChain.rc_good0
  apply terminal_counts pos cycle least h _ maximal A
  exact fun b eq => no_singleton_of_lagarias hl pos cycle least minimum nontrivial
    ⟨gs,fin,uf,chain,b,eq⟩

end SelectedResults.ReturnCoding
