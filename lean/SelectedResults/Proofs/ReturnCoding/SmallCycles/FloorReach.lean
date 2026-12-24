import Mathlib
import SelectedResults.Proofs.ReturnCoding.SmallCycles.CycleBounds

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.FloorReach`
-/

namespace CollatzConjecture.FloorReach

open Function

def S (n : ℕ) : ℕ := if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

theorem S_eq (n : ℕ) : S n = shortcutStep n := by
  unfold S
  rcases Nat.mod_two_eq_zero_or_one n with h | h
  · rw [ite_cond_eq_true _ _ (eq_true h), TenHalvingMerger.step_of_even h]
  · rw [ite_cond_eq_false _ _ (eq_false (by omega)), TenHalvingMerger.step_of_odd h]

def reaches : ℕ → ℕ → Bool
  | 0, n => n == 1
  | f + 1, n => n == 1 || reaches f (S n)

theorem reaches_spec : ∀ f n, reaches f n = true → ∃ k, shortcutStep^[k] n = 1
  | 0, n, h => ⟨0, by simpa [reaches] using h⟩
  | f + 1, n, h => by
    simp only [reaches, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h
    · exact ⟨0, by simpa using h⟩
    · obtain ⟨k, hk⟩ := reaches_spec f (S n) h
      exact ⟨k + 1, by rw [iterate_succ_apply, ← S_eq]; exact hk⟩

def allR (f : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | b, c + 1 => reaches f (b + c) && allR f b c

theorem allR_spec (f : ℕ) : ∀ c b, allR f b c = true → ∀ i < c, reaches f (b + i) = true
  | 0, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | c + 1, b, h, i, hi => by
    simp only [allR, Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact allR_spec f c b h.2 i hi
    · rw [hi]; exact h.1

theorem chunk {f b c : ℕ} (hb : allR f b c = true) {n : ℕ} (h1 : b ≤ n) (h2 : n < b + c) :
    ∃ k, shortcutStep^[k] n = 1 := by
  have := allR_spec f c b hb (n - b) (by omega)
  rw [Nat.add_sub_cancel' h1] at this
  exact reaches_spec f n this

end CollatzConjecture.FloorReach
