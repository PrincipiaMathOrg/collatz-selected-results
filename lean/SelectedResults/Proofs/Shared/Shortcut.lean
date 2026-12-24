import SelectedResults.Proofs.Shared.Collatz

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Ledger.MixedDescent`
`Collatz.Ledger.MixedResiduesMore`
`Collatz.Ledger.OddMergerObstruction`
`Collatz.Ledger.BasinDensityBridge`
`Collatz.Community.Ledger.ShortcutBasics`
-/

section
namespace CollatzConjecture

open Function

theorem reaches_one_of_meeting {n a i j : ℕ}
    (hmeet : collatzStep^[i] n = collatzStep^[j] a)
    (ha : ∃ m, collatzStep^[m] a = 1) :
    ∃ m, collatzStep^[m] n = 1 := by
  obtain ⟨m, hm⟩ := ha
  have hperiod : IsPeriodicPt collatzStep 3 1 := by decide
  have hloop : collatzStep^[3 * j] 1 = 1 := (hperiod.mul_const j).eq
  refine ⟨3 * j + m - j + i, ?_⟩
  rw [iterate_add_apply, hmeet, ← iterate_add_apply,
    Nat.sub_add_cancel (by omega : j ≤ 3 * j + m), iterate_add_apply, hm, hloop]

end CollatzConjecture
end

section
namespace CollatzConjecture

open Function

/-- The shortcut takes one ordinary step on even inputs and two on odd inputs. -/
def shortcutStep (n : ℕ) : ℕ :=
  if Even n then n / 2 else (3 * n + 1) / 2

/-- The factor gained by translating a start by one full parity period. -/
def shortcutSlope : ℕ → ℕ → ℕ
  | 0, _ => 1
  | k + 1, n => (if Even n then 1 else 3) * shortcutSlope k (shortcutStep n)

private theorem shortcutStep_add_double (r t : ℕ) :
    shortcutStep (r + 2 * t) = shortcutStep r + (if Even r then 1 else 3) * t := by
  have he : Even (r + 2 * t) ↔ Even r := by simp only [Nat.even_iff]; omega
  simp only [shortcutStep, he]
  split_ifs <;> omega

theorem shortcutIterate_add_pow (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) =
      shortcutStep^[k] r + shortcutSlope k r * t := by
  induction k generalizing r t with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ,
      show r + 2 ^ k * 2 * t = r + 2 * (2 ^ k * t) by ring,
      shortcutStep_add_double]
    rw [show (if Even r then 1 else 3) * (2 ^ k * t) =
      2 ^ k * ((if Even r then 1 else 3) * t) by ring]
    rw [ih, shortcutSlope, iterate_succ_apply]
    ring

/-- Numerical data for a merger with visitor stride equal to its full parity period. -/
structure ShortcutMergerCertificate where
  targetSteps : ℕ
  visitorSteps : ℕ
  targetFactor : ℕ
  residue : ℕ
  visitor : ℕ

def ShortcutMergerCertificate.modulus (c : ShortcutMergerCertificate) : ℕ :=
  2 ^ c.targetSteps * c.targetFactor

def ShortcutMergerCertificate.Valid (c : ShortcutMergerCertificate) : Prop :=
  0 < c.visitor ∧ c.visitor < c.residue ∧ 2 ^ c.visitorSteps ≤ c.modulus ∧
    shortcutStep^[c.targetSteps] c.residue = shortcutStep^[c.visitorSteps] c.visitor ∧
    shortcutSlope c.targetSteps c.residue * c.targetFactor =
      shortcutSlope c.visitorSteps c.visitor

instance (c : ShortcutMergerCertificate) : Decidable c.Valid := by
  unfold ShortcutMergerCertificate.Valid
  infer_instance

end CollatzConjecture
end

section
namespace CollatzConjecture

open Function

/-- The odd inputs of the first `k` shortcut steps. -/
def shortcutOddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => shortcutOddCount k (shortcutStep n) + if Even n then 0 else 1

theorem shortcutOddCount_le (k n : ℕ) : shortcutOddCount k n ≤ k := by
  induction k generalizing n with
  | zero => simp [shortcutOddCount]
  | succ k ih =>
    have h := ih (shortcutStep n)
    rw [shortcutOddCount]
    split_ifs <;> omega

theorem shortcutSlope_eq_three_pow (k n : ℕ) :
    shortcutSlope k n = 3 ^ shortcutOddCount k n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope, shortcutOddCount]
  | succ k ih =>
    rw [shortcutSlope, shortcutOddCount, ih]
    split_ifs
    · simp
    · rw [pow_succ, Nat.mul_comm]

theorem shortcutSlope_le_three_pow (k n : ℕ) : shortcutSlope k n ≤ 3 ^ k := by
  rw [shortcutSlope_eq_three_pow]
  exact Nat.pow_le_pow_right (by decide) (shortcutOddCount_le k n)

private theorem shortcutStep_mul_bounds (n : ℕ) :
    let c : ℕ := if Even n then 1 else 3
    c * n ≤ 2 * shortcutStep n ∧ 2 * shortcutStep n ≤ c * n + 1 ∧
      c * (n + 1) ≤ 2 * (shortcutStep n + 1) := by
  by_cases he : Even n
  · simp only [shortcutStep, ite_eq_left he, one_mul]
    rw [Nat.even_iff] at he
    omega
  · simp only [shortcutStep, ite_eq_right he]
    rw [Nat.even_iff] at he
    omega

theorem shortcutSlope_mul_le_shortcutIterate (k n : ℕ) :
    shortcutSlope k n * n ≤ 2 ^ k * shortcutStep^[k] n := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    let m := shortcutStep n
    let c : ℕ := if Even n then 1 else 3
    have hstep : c * n ≤ 2 * m := (shortcutStep_mul_bounds n).1
    calc
      shortcutSlope (k + 1) n * n = shortcutSlope k m * (c * n) := by
        rw [shortcutSlope]
        change (c * shortcutSlope k m) * n = _
        ring
      _ ≤ shortcutSlope k m * (2 * m) := Nat.mul_le_mul_left _ hstep
      _ = 2 * (shortcutSlope k m * m) := by ring
      _ ≤ 2 * (2 ^ k * shortcutStep^[k] m) := Nat.mul_le_mul_left _ (ih m)
      _ = _ := by
        rw [pow_succ, iterate_succ_apply]
        change 2 * (2 ^ k * shortcutStep^[k] m) = 2 ^ k * 2 * shortcutStep^[k] m
        ring

theorem shortcutIterate_add_one_bounds (k n : ℕ) :
    shortcutSlope k n * (n + 1) ≤ 2 ^ k * (shortcutStep^[k] n + 1) ∧
      2 ^ k * (shortcutStep^[k] n + 1) ≤ shortcutSlope k n * n + 3 ^ k := by
  induction k generalizing n with
  | zero => simp [shortcutSlope]
  | succ k ih =>
    let m := shortcutStep n
    let c : ℕ := if Even n then 1 else 3
    let b := shortcutSlope k m
    have hupper : 2 * m ≤ c * n + 1 := (shortcutStep_mul_bounds n).2.1
    have hlower : c * (n + 1) ≤ 2 * (m + 1) := (shortcutStep_mul_bounds n).2.2
    have hshift : 2 ^ (k + 1) * (shortcutStep^[k + 1] n + 1) =
        2 * (2 ^ k * (shortcutStep^[k] m + 1)) := by
      rw [pow_succ, iterate_succ_apply]
      change 2 ^ k * 2 * (shortcutStep^[k] m + 1) = _
      ring
    have hs : shortcutSlope (k + 1) n = c * b := rfl
    obtain ⟨hl, hu⟩ := ih m
    constructor
    · calc
        shortcutSlope (k + 1) n * (n + 1) = b * (c * (n + 1)) := by rw [hs]; ring
        _ ≤ b * (2 * (m + 1)) := Nat.mul_le_mul_left _ hlower
        _ = 2 * (b * (m + 1)) := by ring
        _ ≤ 2 * (2 ^ k * (shortcutStep^[k] m + 1)) := Nat.mul_le_mul_left _ hl
        _ = _ := hshift.symm
    · calc
        2 ^ (k + 1) * (shortcutStep^[k + 1] n + 1) =
          2 * (2 ^ k * (shortcutStep^[k] m + 1)) := hshift
        _ ≤ 2 * (b * m + 3 ^ k) := Nat.mul_le_mul_left _ hu
        _ = b * (2 * m) + 2 * 3 ^ k := by ring
        _ ≤ b * (c * n + 1) + 2 * 3 ^ k :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ hupper) _
        _ = (c * b) * n + (b + 2 * 3 ^ k) := by ring
        _ ≤ (c * b) * n + (3 ^ k + 2 * 3 ^ k) :=
          Nat.add_le_add_left (Nat.add_le_add_right (shortcutSlope_le_three_pow k m) _) _
        _ = _ := by rw [hs, pow_succ]; ring

end CollatzConjecture
end

section
namespace CollatzConjecture

open Filter Function Set
open scoped BigOperators Topology

def reachesTarget (a n : ℕ) : Prop := ∃ i, collatzStep^[i] n = a

def ReachesOne (n : ℕ) : Prop := reachesTarget 1 n

theorem reachesOne_iff_iterate (i n : ℕ) :
    ReachesOne (collatzStep^[i] n) ↔ ReachesOne n := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k + i, by rwa [iterate_add_apply]⟩
  · intro h
    exact reaches_one_of_meeting (n := collatzStep^[i] n) (i := 0) (j := i) rfl h

private theorem exists_odd_collatzIterate {n : ℕ} (hn : 0 < n) :
    ∃ i, ¬Even (collatzStep^[i] n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases he : Even n
    · have hmod := Nat.even_iff.mp he
      have hm₀ : 0 < n / 2 := by omega
      have hmLt : n / 2 < n := by omega
      obtain ⟨i, hi⟩ := ih (n / 2) hmLt hm₀
      refine ⟨i + 1, ?_⟩
      rw [iterate_succ_apply, collatzStep, ite_eq_left he]
      exact hi
    · exact ⟨0, he⟩

private theorem exists_unit_collatzIterate {n : ℕ} (hn : 0 < n) :
    ∃ j, 0 < collatzStep^[j] n ∧ ¬3 ∣ collatzStep^[j] n := by
  obtain ⟨i, hi⟩ := exists_odd_collatzIterate hn
  refine ⟨i + 1, iterate_collatzStep_pos hn (i + 1), ?_⟩
  rw [iterate_succ_apply', collatzStep, ite_eq_right hi, Nat.dvd_iff_mod_eq_zero]
  omega

theorem exists_bad_unit_of_not_reachesOne {n : ℕ} (hn : 0 < n)
    (hbad : ¬ReachesOne n) :
    ∃ a, 0 < a ∧ ¬3 ∣ a ∧ reachesTarget a n ∧ ¬ReachesOne a := by
  obtain ⟨j, hpos, hunit⟩ := exists_unit_collatzIterate hn
  exact ⟨collatzStep^[j] n, hpos, hunit, ⟨j, rfl⟩,
    fun h => hbad ((reachesOne_iff_iterate j n).mp h)⟩

/-- The proportion of positive starts in `[1,N]` with the indicated property. -/
noncomputable def positiveStartsFraction (P : ℕ → Prop) (N : ℕ) : ℝ := by
  classical
  exact (((Finset.range N).filter fun j => P (j + 1)).card : ℝ) / N

noncomputable def badStartFraction (N : ℕ) : ℝ :=
  positiveStartsFraction (fun n => ¬ReachesOne n) N

noncomputable def predecessorFraction (a N : ℕ) : ℝ :=
  positiveStartsFraction (reachesTarget a) N

theorem positiveStartsFraction_mono {P Q : ℕ → Prop} (h : ∀ n, P n → Q n) (N : ℕ) :
    positiveStartsFraction P N ≤ positiveStartsFraction Q N := by
  classical
  unfold positiveStartsFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  have hsubset : (Finset.range N).filter (fun j => P (j + 1)) ⊆
      (Finset.range N).filter (fun j => Q (j + 1)) := by
    intro j hj
    obtain ⟨hjRange, hjP⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨hjRange, h (j + 1) hjP⟩
  exact_mod_cast Finset.card_le_card hsubset

theorem predecessorFraction_le_badStartFraction {a : ℕ} (ha : ¬ReachesOne a) (N : ℕ) :
    predecessorFraction a N ≤ badStartFraction N := by
  apply positiveStartsFraction_mono
  rintro n ⟨i, hi⟩ hn
  apply ha
  rw [← hi]
  exact (reachesOne_iff_iterate i n).mpr hn

/-- An eventual positive predecessor proportion for every positive target prime to three. -/
def PositiveUnitPredecessorMass : Prop :=
  ∀ a : ℕ, 0 < a → ¬3 ∣ a →
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ predecessorFraction a N

theorem badStartFraction_eventually_lower_bound (hpred : PositiveUnitPredecessorMass)
    {n : ℕ} (hn : 0 < n) (hbad : ¬ReachesOne n) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, δ ≤ badStartFraction N := by
  obtain ⟨a, ha, hu, _, hfail⟩ := exists_bad_unit_of_not_reachesOne hn hbad
  obtain ⟨δ, hδ, N₀, hmass⟩ := hpred a ha hu
  exact ⟨δ, hδ, N₀, fun N hN =>
    le_trans (hmass N hN) (predecessorFraction_le_badStartFraction hfail N)⟩

end CollatzConjecture
end

section
namespace CollatzConjecture

open Function

/-- The shortcut step written with `% 2`, the form most ledger files use for a local copy. -/
theorem shortcutStep_eq_ite_mod (n : ℕ) :
    shortcutStep n = if n % 2 = 0 then n / 2 else (3 * n + 1) / 2 := by
  unfold shortcutStep
  simp only [Nat.even_iff]

theorem shortcutStep_of_mod_two_eq_zero {n : ℕ} (h : n % 2 = 0) : shortcutStep n = n / 2 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs
  omega

theorem shortcutStep_of_mod_two_eq_one {n : ℕ} (h : n % 2 = 1) :
    shortcutStep n = (3 * n + 1) / 2 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- The shortcut step halves an even number. -/
theorem shortcutStep_two_mul (n : ℕ) : shortcutStep (2 * n) = n := by
  rw [shortcutStep_of_mod_two_eq_zero (by omega)]
  omega

/-- The shortcut step on an odd number. -/
theorem shortcutStep_two_mul_add_one (n : ℕ) : shortcutStep (2 * n + 1) = 3 * n + 2 := by
  rw [shortcutStep_of_mod_two_eq_one (by omega)]
  omega

theorem shortcutStep_zero : shortcutStep 0 = 0 :=
  shortcutStep_two_mul 0

theorem shortcutStep_pos {n : ℕ} (hn : 0 < n) : 0 < shortcutStep n := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- Twice the step, without division. With this as a hypothesis `omega` treats `shortcutStep n`
as an atom, which is how the next few lemmas are proved. -/
theorem two_mul_shortcutStep (n : ℕ) :
    2 * shortcutStep n = if n % 2 = 0 then n else 3 * n + 1 := by
  rw [shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- An integer function given by the `% 2 = 0` formula agrees with the shortcut step on natural
numbers. For `def Tz (z : ℤ) : ℤ := if z % 2 = 0 then z / 2 else (3 * z + 1) / 2` use
`natCast_shortcutStep_of_mod_two fun _ => rfl`. Only natural arguments are covered: on negative
integers the formula is a different dynamical system (`-1` is a fixed point). -/
theorem natCast_shortcutStep_of_mod_two {g : ℤ → ℤ}
    (h : ∀ z, g z = if z % 2 = 0 then z / 2 else (3 * z + 1) / 2) (n : ℕ) :
    g n = (shortcutStep n : ℕ) := by
  rw [h, shortcutStep_eq_ite_mod]
  split_ifs <;> omega

/-- An integer function that agrees with the shortcut step on natural numbers has the same
iterates there. -/
theorem natCast_shortcutIterate {g : ℤ → ℤ} (h : ∀ n : ℕ, g n = (shortcutStep n : ℕ))
    (k n : ℕ) : g^[k] n = (shortcutStep^[k] n : ℕ) := by
  induction k generalizing n with
  | zero => rfl
  | succ k ih => rw [iterate_succ_apply, iterate_succ_apply, h, ih]

/-- `k` halvings: the statement re-proved as `halves`, `halve`, `halvings`, `halve_run`. -/
theorem shortcutIterate_two_pow_mul (k n : ℕ) : shortcutStep^[k] (2 ^ k * n) = n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply, pow_succ, show 2 ^ k * 2 * n = 2 * (2 ^ k * n) by ring,
      shortcutStep_two_mul, ih]

theorem shortcutIterate_zero (k : ℕ) : shortcutStep^[k] 0 = 0 :=
  iterate_fixed shortcutStep_zero k

/-- An odd run of length `k`: the statement re-proved as `odd_run`, `oddRun`, `run`, `tower`.
No positivity hypothesis is needed: at `n = 0` both sides are `0`. -/
theorem shortcutIterate_two_pow_mul_sub_one (k n : ℕ) :
    shortcutStep^[k] (2 ^ k * n - 1) = 3 ^ k * n - 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Nat.mul_zero, Nat.mul_zero, Nat.zero_sub, shortcutIterate_zero]
  · induction k generalizing n with
    | zero => simp
    | succ k ih =>
      have hpos : 0 < 2 ^ k * n := Nat.mul_pos (Nat.pow_pos (by norm_num)) hn
      obtain ⟨m, hm⟩ : ∃ m, 2 ^ k * n = m + 1 := ⟨2 ^ k * n - 1, by omega⟩
      have e1 : 2 ^ (k + 1) * n - 1 = 2 * m + 1 := by
        have : 2 ^ (k + 1) * n = 2 * (2 ^ k * n) := by ring
        omega
      have e2 : 3 * m + 2 = 2 ^ k * (3 * n) - 1 := by
        have : 2 ^ k * (3 * n) = 3 * (2 ^ k * n) := by ring
        omega
      rw [iterate_succ_apply, e1, shortcutStep_two_mul_add_one, e2, ih (3 * n) (by omega),
        show 3 ^ k * (3 * n) = 3 ^ (k + 1) * n by ring]

/-- The affine shift with the slope written as a power of three: the statement re-proved as
`iterate_shift`, `iter_shift`, `shift`. -/
theorem shortcutIterate_add_two_pow_mul (k r t : ℕ) :
    shortcutStep^[k] (r + 2 ^ k * t) = shortcutStep^[k] r + 3 ^ shortcutOddCount k r * t := by
  rw [shortcutIterate_add_pow, shortcutSlope_eq_three_pow]

/-- A label is constant along iterates. Re-proved in the ledger as `label`, `label_iterate`,
`iter_label`, `along`, `labels`. -/
theorem invariantLabel_iterate {α : Type*} {f : α → α} {P : α → Prop}
    (hP : ∀ x, P x ↔ P (f x)) (k : ℕ) (x : α) : P x ↔ P (f^[k] x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [iterate_succ_apply]
    exact (hP x).trans (ih (f x))

/-- A label agrees at the two ends of an iterate identity. -/
theorem invariantLabel_of_iterate_eq {α : Type*} {f : α → α} {P : α → Prop}
    (hP : ∀ x, P x ↔ P (f x)) {k : ℕ} {a b : α} (h : f^[k] a = b) : P a ↔ P b := by
  subst h
  exact invariantLabel_iterate hP k a

/-- A label agrees on two points whose orbits meet. -/
theorem invariantLabel_of_meet {α : Type*} {f : α → α} {P : α → Prop}
    (hP : ∀ x, P x ↔ P (f x)) {i j : ℕ} {a b : α} (h : f^[i] a = f^[j] b) : P a ↔ P b :=
  (invariantLabel_of_iterate_eq hP h).trans (invariantLabel_iterate hP j b).symm

end CollatzConjecture
end
