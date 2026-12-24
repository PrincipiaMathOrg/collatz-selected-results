import SelectedResults.Proofs.AffineRank.AdaptiveColumns

/-!
# Paper 07: independence of the columns on affine progressions

A form `⟨a,b⟩` is `n ↦ 3^a n + b`. A property holds along `sparse` if its
exceptions number `o(2^k/k^b)` in `[2^k,2^(k+1))` for every `b`.

The hypothesis `mazur` says that the predecessors of a positive integer
coprime to three have positive lower density. The first two theorems assume it.
The last two use the directed disagreement estimate quoted in the paper.
Run `python3 verify.py --mazur` to check the separate proof of this density
statement and two related affine results in the Principia ledger.
-/

namespace SelectedResults.AffineRank
open CollatzConjecture CollatzConjecture.AR CollatzConjecture.AffineCriterion Filter

variable {ι : Type} [Fintype ι]

/-- An affine relation outside a negligible set of rows implies Collatz. -/
theorem collatz_of_dependence (mazur : PositiveUnitPredecessorMass)
    {K : Type*} [Field K] {s : ι → F} {a : ι → K} {c : K}
    (distinct : Function.Injective s) (nonzero : ∃ i, a i ≠ 0)
    (relation : ∀ᶠ n in sparse, c + ∑ i, a i * binary reachesOneBool (s i) n = 0) :
    NoNontrivialCycle ∧ NoDivergentOrbit :=
  open_steps_of_affine_dependence mazur distinct nonzero relation

open Classical in
/-- If Collatz fails, one exponent `B` and infinitely many intervals work for
every field and every choice of coefficients. -/
theorem independent_on_common_intervals (mazur : PositiveUnitPredecessorMass)
    (fails : ¬ (NoNontrivialCycle ∧ NoDivergentOrbit))
    (s : ι → F) (distinct : Function.Injective s) :
    ∃ B : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ (K : Type*) [Field K] (a : ι → K) (c : K), (∃ i, a i ≠ 0) →
        2^k < k^B * ((Finset.Ico (2^k) (2*2^k)).filter fun n =>
          c + ∑ i, a i * (if reachesOneBool (argument (s i) n) then 1 else 0) ≠ 0).card :=
  simultaneous s (fun n i => reachesOneBool (argument (s i) n)) EventuallyEq.rfl inv
    (separates_of_failure mazur fails) distinct

universe u
open Function
open scoped Classical

/-- Paper 07, first display, for the forms used by the two theorems. -/
def HartInput : Prop :=
  (¬ ∀ n : ℕ, 0 < n → ReachesOne n) →
  ∀ p q : F, p ≠ q → ∃ B : ℕ, ∃ᶠ k : ℕ in atTop,
    2^k < k^B * ((Finset.Ico (2^k) (2*2^k)).filter fun n =>
      reachesOneBool (argument p n) = true ∧ reachesOneBool (argument q n) = false).card

private theorem separation (hart : HartInput) (fails : ¬ ∀ n : ℕ, 0 < n → ReachesOne n) :
    Separates reachesOneBool := by
  intro p q ne miss
  obtain ⟨B,pairs⟩ := hart fails p q ne
  obtain ⟨N,_,bound⟩ := sparse_bound miss B
  obtain ⟨k,hk,large⟩ := (frequently_atTop.mp pairs) N
  have small := bound k hk
  simp only [gaps, Set.mem_ofPred_eq, not_not] at small
  exact large.not_ge small

/-- The interval assertion includes the nonzero constant function.
    Raising B by one handles its strict inequality, even when B was zero. -/
theorem all_functionals_of_hart (hart : HartInput)
    (fails : ¬ ∀ n : ℕ, 0 < n → ReachesOne n) (s : ι → F) (distinct : Injective s) :
    ∃ B : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ (K : Type u) [Field K] (a : ι → K) (c : K), (c ≠ 0 ∨ ∃ i, a i ≠ 0) →
        2^k < k^B * ((Finset.Ico (2^k) (2*2^k)).filter fun n =>
          c + ∑ i, a i * binary reachesOneBool (s i) n ≠ 0).card := by
  obtain ⟨B,h⟩ := simultaneous.{u} s (fun n i => reachesOneBool (argument (s i) n))
    EventuallyEq.rfl AR.inv (separation hart fails) distinct
  refine ⟨B+1, (h.and_eventually (eventually_ge_atTop 2)).mono ?_⟩
  rintro k ⟨good,hk⟩ K _ a c hn
  by_cases nz : ∃ i, a i ≠ 0
  · exact lt_of_lt_of_le (good K a c nz)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega : 1≤k) (Nat.le_succ B)))
  · have hc := hn.resolve_right nz
    push Not at nz
    have gt : 1 < k^(B+1) := one_lt_pow₀ (by omega) (by omega)
    have e : 2*2^k-2^k = (2:ℕ)^k := by omega
    simp only [nz, zero_mul, Finset.sum_const_zero, add_zero, ne_eq, hc, not_false_eq_true,
      Finset.filter_true, Nat.card_Ico, e]
    simpa using Nat.mul_lt_mul_of_pos_right gt (Nat.two_pow_pos k)

/-- Fixed coefficients on all rows outside a negligible exceptional set. -/
theorem independence_of_hart (hart : HartInput)
    (fails : ¬ ∀ n : ℕ, 0 < n → ReachesOne n) (s : ι → F) (distinct : Injective s)
    (K : Type u) [Field K] (a : ι → K) (c : K)
    (rel : ∀ᶠ n in sparse, c + ∑ i, a i * binary reachesOneBool (s i) n = 0) :
    c = 0 ∧ ∀ i, a i = 0 := by
  have ha : ∀ i, a i = 0 := by
    intro i
    by_contra hi
    obtain ⟨p,q,ne,miss⟩ := missing_orientation reachesOneBool AR.inv sparse_top sparse_stable
      distinct ⟨i,hi⟩ rel
    exact (separation hart fails p q ne) miss
  refine ⟨?_, ha⟩
  by_contra hc
  have empty : (∅ : Set ℕ) ∈ sparse := by
    apply Filter.mem_of_superset rel
    intro n hn
    change c + ∑ i, a i * binary reachesOneBool (s i) n = 0 at hn
    simp [ha,hc] at hn
  obtain ⟨k,_,h⟩ := sparse_bound empty 1
  have bad := h (k+2) (by omega)
  have e : 2*2^(k+2)-2^(k+2) = (2:ℕ)^(k+2) := by omega
  simp [gaps, e] at bad

end SelectedResults.AffineRank
