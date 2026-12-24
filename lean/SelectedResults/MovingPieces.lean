import SelectedResults.Proofs.MovingPieces.DenominatorBound

/-!
# Paper 04: a denominator bound for three valleys

A word is a list of blocks `(k,l)`, each `k` ones followed by `l` zeros.
The asymptotic theorems in the paper are not formalized.
-/

namespace SelectedResults.MovingPieces
open CollatzConjecture.ValleyOptimization CollatzConjecture.ValleyOptimization.Manuscript

/-- If a word has three valleys, length 1000 and 600 ones, the reduced
denominator of its rational fixed point has at least 117 bits. -/
theorem three_valley_denominator {w : Word} (hw : ∀ b ∈ w, 1 ≤ b.1 ∧ 1 ≤ b.2)
    (valleys : w.length = 3) (ones : K w = 600) (length : S w = 1000)
    (x : ℚ) (fixed : act (bits w) x = x) : 2^116 < x.den :=
  fixed_point_117 hw valleys ones length x fixed

end SelectedResults.MovingPieces
