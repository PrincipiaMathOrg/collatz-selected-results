import SelectedResults.Proofs.AffineMergers.UniformMerger

/-!
# Paper 06: mergers on a whole residue class

`T` is the shortcut map on the integers. The inequality is the first bound of
the main theorem, `s ≤ (17/2) g + 4 log₂ (1 + |c|/3^g)`, cleared of logarithms.
The second bound and the simultaneous corollary are not formalized.
-/

namespace SelectedResults.AffineMergers
open CollatzConjecture.DeterministicAffineMerger AffineMergerLength

/-- `x` and `3^g x + c` meet after `s` steps on a class modulo `2^s`. -/
theorem merger_on_residue_class (g : ℕ) (c : ℤ) : ∃ s : ℕ,
    (2:ℤ)^(2*s) * 3^(8*g) ≤ 2^(17*g) * (3^g + |c|)^8 ∧
    ∃ r : ℤ, ∀ q : ℤ, T^[s] (3^g*(r + 2^s*q) + c) = T^[s] (r + 2^s*q) :=
  bounded_merger g c

end SelectedResults.AffineMergers
