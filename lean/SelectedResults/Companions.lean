import SelectedResults.Proofs.Companions.MotifSubstitution
import SelectedResults.Proofs.Companions.CompanionGraph

/-!
# Paper 09: smaller companions

`Path u v m` says that the odd exponent word of `m` is an infinite concatenation
of `uv` and `uvu`. Here `A u = 3^|u|` and `B u = 2^(sum u)`. `Walk m` is the
block family of the second theorem. The explicit versions give
the values `m - a(t-m)` and `m - 2` from the two theorems.
-/

namespace SelectedResults.Companions
open CollatzConjecture CollatzConjecture.OddBlockDescent CollatzConjecture.OddBlockDescent.Graph
  CollatzConjecture.OddBlockDescent.Graph.Motif

theorem motif_companion {u v : List ℕ} {m t : ℕ} (nonempty : u ≠ []) (path : Motif.Path u v m)
    (first : RunsWord (u++v) m t) (up : m < t) (small : A u * t < (B u + A u) * m) :
    ∃ z, 0 < z ∧ z < m ∧ ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) :=
  Motif.descent nonempty path first up small

theorem motif_not_least_unbounded {u v : List ℕ} {m : ℕ} (slope : Motif.Slope u v)
    (nonempty : u ≠ []) (below : ∀ z, 0 < z → z < m → HasBound z) (unbounded : ¬ HasBound m) :
    ¬ Motif.Path u v m :=
  Motif.must_exit slope nonempty below unbounded

theorem block_companion {m : ℕ} (walk : OddCompanionGraph.Walk m) :
    ∃ z, 0 < z ∧ z < m ∧ ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) :=
  OddCompanionGraph.descent walk

theorem block_not_least_unbounded {m : ℕ} (below : ∀ z, 0 < z → z < m → HasBound z)
    (unbounded : ¬ HasBound m) : ¬ OddCompanionGraph.Walk m :=
  OddCompanionGraph.must_exit_divergent below unbounded

theorem block_not_least_cycle {m : ℕ}
    (below : ∀ z, 0 < z → z < m → HasBound z → Reaches z 1) (bounded : HasBound m) :
    ¬ OddCompanionGraph.Walk m :=
  OddCompanionGraph.must_exit_cycle below bounded

/-- B z + A t = (B+A)m is z = m - (A/B)(t-m), cleared of denominators. -/
theorem explicit_motif {u v : List ℕ} {m t : ℕ} (n : u ≠ []) (p : Path u v m)
    (a : RunsWord (u++v) m t) (k : m < t) (c : A u*t < (B u+A u)*m) :
    ∃ z, B u*z + A u*t = (B u+A u)*m ∧ z%2 = 1 ∧
      0 < z ∧ z < m ∧ ¬ Reaches z 1 ∧ (HasBound m ↔ HasBound z) :=
  Motif.explicit_motif n p a k c

/-- The second companion is exactly m − 2. -/
theorem explicit_block {m : ℕ} (g : OddCompanionGraph.Walk m) :
    0 < m-2 ∧ m-2 < m ∧ ¬ Reaches (m-2) 1 ∧ (HasBound m ↔ HasBound (m-2)) :=
  OddCompanionGraph.explicit_block g

end SelectedResults.Companions
