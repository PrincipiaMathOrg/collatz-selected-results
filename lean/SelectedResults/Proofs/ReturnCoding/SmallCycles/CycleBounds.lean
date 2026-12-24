import Mathlib
import SelectedResults.Proofs.Shared.Collatz
import SelectedResults.Proofs.Shared.Shortcut

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.TenHalvingMerger`
`Collatz.Community.Ledger.SignedPrefixGate`
`Collatz.Community.Ledger.CylinderBlockMoments`
`Collatz.Community.Ledger.OrbitMinRecord`
`Collatz.Community.Ledger.CycleMinFloor`
`Collatz.Community.Ledger.CycleTight`
`Collatz.Community.Ledger.CycleSmallOdd`
-/

section
namespace CollatzConjecture
namespace TenHalvingMerger

open Function

theorem step_of_odd {w : ℕ} (hw : w % 2 = 1) : shortcutStep w = (3 * w + 1) / 2 := by
  have : ¬Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

theorem step_of_even {w : ℕ} (hw : w % 2 = 0) : shortcutStep w = w / 2 := by
  have : Even w := by rw [Nat.even_iff]; omega
  simp [shortcutStep, this]

end TenHalvingMerger

end CollatzConjecture
end

section
namespace CollatzConjecture.SignedPrefixGate

open Function

def oddCount : ℕ → ℕ → ℕ
  | 0, _ => 0
  | k + 1, n => (if Even n then 0 else 1) + oddCount k (shortcutStep n)

end CollatzConjecture.SignedPrefixGate
end

section
namespace CollatzConjecture.CylinderBlockMoments

open Finset Function CollatzConjecture.SignedPrefixGate

theorem oc_succ (n x : ℕ) : oddCount (n + 1) x = oddCount n (shortcutStep x) + x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h
  · rw [oddCount, ite_eq_left (Nat.even_iff.mpr h)]; omega
  · have ne : ¬ Even x := by rw [Nat.even_iff]; omega
    rw [oddCount, ite_eq_right ne]; omega

end CollatzConjecture.CylinderBlockMoments
end

section
namespace CollatzConjecture.OrbitMinRecord

open Function CollatzConjecture.SignedPrefixGate

theorem lower : ∀ (t x : ℕ), 3 ^ (oddCount t x) * x ≤ 2 ^ t * shortcutStep^[t] x
  | 0, x => by simp [oddCount]
  | t + 1, x => by
    have ih := lower t (shortcutStep x)
    rw [iterate_succ_apply, CylinderBlockMoments.oc_succ, pow_succ 2 t, pow_add]
    generalize shortcutStep^[t] (shortcutStep x) = Z at ih ⊢
    generalize 3 ^ (oddCount t (shortcutStep x)) = G at ih ⊢
    generalize 2 ^ t = A at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [TenHalvingMerger.step_of_even h] at ih
      rw [h, pow_zero, mul_one]
      have hx : x = 2 * (x / 2) := by omega
      rw [hx]
      generalize x / 2 = y at ih ⊢
      linarith
    · rw [TenHalvingMerger.step_of_odd h] at ih
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      rw [h, pow_one]
      generalize (3 * x + 1) / 2 = q at ih e
      have h' : G * (2 * q) = G * (3 * x + 1) := by rw [e]
      linarith

theorem cycle_lt {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (hc : shortcutStep^[p] a = a) :
    3 ^ (oddCount p a) < 2 ^ p := by
  have L := lower p a
  rw [hc] at L
  have hle : 3 ^ (oddCount p a) ≤ 2 ^ p := Nat.le_of_mul_le_mul_right L ha
  rcases hle.lt_or_eq with h | h
  · exact h
  · exfalso
    have h3 : (3 ^ (oddCount p a)) % 2 = 1 := Nat.odd_iff.mp (Odd.pow (by decide))
    have h2 : (2 ^ p) % 2 = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self 2 hp.ne')
    omega

end CollatzConjecture.OrbitMinRecord
end

section
namespace CollatzConjecture.CycleMinFloor

open Function CollatzConjecture.SignedPrefixGate

theorem floor_bound (a : ℕ) : ∀ (t x : ℕ), (∀ s, s < t → a ≤ shortcutStep^[s] x) →
    2 ^ t * shortcutStep^[t] x * a ^ (oddCount t x) ≤ x * (3 * a + 1) ^ (oddCount t x)
  | 0, x, _ => by simp [oddCount]
  | t + 1, x, hs => by
    have ih := floor_bound a t (shortcutStep x) (fun s hst => by
      have := hs (s + 1) (by omega)
      rwa [iterate_succ_apply] at this)
    have hax : a ≤ x := by simpa using hs 0 (by omega)
    rw [iterate_succ_apply, CylinderBlockMoments.oc_succ, pow_succ 2 t, pow_add, pow_add]
    generalize shortcutStep^[t] (shortcutStep x) = Z at ih ⊢
    generalize a ^ (oddCount t (shortcutStep x)) = P at ih ⊢
    generalize (3 * a + 1) ^ (oddCount t (shortcutStep x)) = Q at ih ⊢
    generalize 2 ^ t = A at ih ⊢
    rcases Nat.mod_two_eq_zero_or_one x with h | h
    · rw [TenHalvingMerger.step_of_even h] at ih
      rw [h, pow_zero, pow_zero, mul_one, mul_one]
      have hx : x = 2 * (x / 2) := by omega
      rw [hx]
      generalize x / 2 = y at ih ⊢
      nlinarith
    · rw [TenHalvingMerger.step_of_odd h] at ih
      have e : 2 * ((3 * x + 1) / 2) = 3 * x + 1 := by omega
      rw [h, pow_one, pow_one]
      generalize (3 * x + 1) / 2 = y at ih e
      have h1 : A * Z * P * (2 * a) ≤ y * Q * (2 * a) := Nat.mul_le_mul_right _ ih
      have h2 : a * (3 * x + 1) * Q ≤ x * (3 * a + 1) * Q :=
        Nat.mul_le_mul_right _ (by nlinarith)
      have h3 : y * Q * (2 * a) = a * (3 * x + 1) * Q := by rw [← e]; ring
      calc A * 2 * Z * (P * a) = A * Z * P * (2 * a) := by ring
        _ ≤ y * Q * (2 * a) := h1
        _ = a * (3 * x + 1) * Q := h3
        _ ≤ x * (3 * a + 1) * Q := h2
        _ = x * (Q * (3 * a + 1)) := by ring

/-- **Cycle minimum inequality.** -/
theorem cycle_min {a p : ℕ} (ha : 0 < a) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) :
    2 ^ p * a ^ (oddCount p a) ≤ (3 * a + 1) ^ (oddCount p a) := by
  have B := floor_bound a p a (fun s _ => hmin s)
  rw [hc] at B
  have : a * (2 ^ p * a ^ (oddCount p a)) ≤ a * (3 * a + 1) ^ (oddCount p a) :=
    calc a * (2 ^ p * a ^ (oddCount p a)) = 2 ^ p * a * a ^ (oddCount p a) := by ring
      _ ≤ a * (3 * a + 1) ^ (oddCount p a) := B
  exact Nat.le_of_mul_le_mul_left this ha

end CollatzConjecture.CycleMinFloor
end

section
namespace CollatzConjecture.CycleTight

open Function CollatzConjecture.SignedPrefixGate

theorem pow_lt {a J P : ℕ} (ha : 0 < a) (hJ : J ≤ 3 * a) (h : P * a ^ J ≤ (3 * a + 1) ^ J) :
    P < 3 * 3 ^ J := by
  have hx : (0 : ℝ) < 3 * a := by positivity
  have e1 : ((3 * a + 1 : ℝ)) = 3 * a * (1 / (3 * a) + 1) := by field_simp; ring
  have e2 : (1 / (3 * a : ℝ) + 1) ^ J ≤ Real.exp (J * (1 / (3 * a))) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) J
  have e3 : Real.exp (J * (1 / (3 * a))) ≤ Real.exp 1 := by
    apply Real.exp_le_exp.mpr
    rw [mul_one_div, div_le_one hx]
    exact_mod_cast hJ
  have e4 := Real.exp_one_lt_d9
  have hpos : (0 : ℝ) < (3 * a) ^ J := by positivity
  have key : ((3 * a + 1 : ℝ)) ^ J < 3 * 3 ^ J * (a : ℝ) ^ J := by
    calc ((3 * a + 1 : ℝ)) ^ J = (3 * a) ^ J * (1 / (3 * a) + 1) ^ J := by rw [e1, mul_pow]
      _ ≤ (3 * a) ^ J * Real.exp 1 := by gcongr; exact e2.trans e3
      _ < (3 * a) ^ J * 3 := by gcongr; linarith
      _ = 3 * 3 ^ J * (a : ℝ) ^ J := by rw [mul_pow]; ring
  have hN : (P : ℝ) * (a : ℝ) ^ J ≤ ((3 * a + 1 : ℝ)) ^ J := by exact_mod_cast h
  have haJ : (0 : ℝ) < (a : ℝ) ^ J := by positivity
  have : (P : ℝ) < 3 * 3 ^ J := lt_of_mul_lt_mul_right (hN.trans_lt key) haJ.le
  exact_mod_cast this

theorem cycle_tight {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) (hJ : oddCount p a ≤ 3 * a) :
    3 ^ (oddCount p a) < 2 ^ p ∧ 2 ^ p < 3 ^ (oddCount p a + 1) := by
  refine ⟨OrbitMinRecord.cycle_lt ha hp hc, ?_⟩
  rw [pow_succ, mul_comm]
  exact pow_lt ha hJ (CycleMinFloor.cycle_min ha hc hmin)

end CollatzConjecture.CycleTight
end

section
namespace CollatzConjecture.CycleSmallOdd

open Function CollatzConjecture.SignedPrefixGate

theorem bern (m : ℕ) : ∀ J, J ≤ m → (m + 1) ^ J * (m - J) ≤ m ^ (J + 1)
  | 0, _ => by simp
  | J + 1, h => by
    have ih := bern m J (by omega)
    obtain ⟨d, rfl⟩ : ∃ d, m = J + 1 + d := ⟨m - (J + 1), by omega⟩
    have e1 : J + 1 + d - J = d + 1 := by omega
    have e2 : J + 1 + d - (J + 1) = d := by omega
    rw [e1] at ih
    rw [e2]
    generalize hX : (J + 1 + d + 1) ^ J = X at ih
    generalize hY : (J + 1 + d) ^ (J + 1) = Y at ih
    have hm : (J + 1 + d + 1) ^ (J + 1) = X * (J + 1 + d + 1) := by rw [← hX, pow_succ]
    have hm2 : (J + 1 + d) ^ (J + 1 + 1) = Y * (J + 1 + d) := by rw [← hY, pow_succ]
    rw [hm, hm2]
    have h1 : X * (d + 1) * (J + 1 + d) ≤ Y * (J + 1 + d) := Nat.mul_le_mul_right _ ih
    have h2 : X * (J + 1 + d + 1) * d ≤ X * (d + 1) * (J + 1 + d) := by
      have : (J + 1 + d + 1) * d ≤ (d + 1) * (J + 1 + d) := by nlinarith
      calc X * (J + 1 + d + 1) * d = X * ((J + 1 + d + 1) * d) := by ring
        _ ≤ X * ((d + 1) * (J + 1 + d)) := Nat.mul_le_mul_left _ this
        _ = X * (d + 1) * (J + 1 + d) := by ring
    exact h2.trans h1

theorem cycle_gap {a p : ℕ} (ha : 0 < a) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) :
    2 ^ p * (3 * a - oddCount p a) ≤ 3 ^ (oddCount p a) * (3 * a) := by
  have C := CycleMinFloor.cycle_min ha hc hmin
  generalize oddCount p a = J at C ⊢
  rcases le_or_gt J (3 * a) with hJ | hJ
  · have B := bern (3 * a) J hJ
    have : 2 ^ p * (3 * a - J) * a ^ J ≤ 3 ^ J * (3 * a) * a ^ J :=
      calc 2 ^ p * (3 * a - J) * a ^ J = (2 ^ p * a ^ J) * (3 * a - J) := by ring
        _ ≤ (3 * a + 1) ^ J * (3 * a - J) := Nat.mul_le_mul_right _ C
        _ ≤ (3 * a) ^ (J + 1) := B
        _ = 3 ^ J * (3 * a) * a ^ J := by rw [pow_succ, mul_pow]; ring
    exact Nat.le_of_mul_le_mul_right this (by positivity)
  · have : 3 * a - J = 0 := by omega
    rw [this, mul_zero]
    exact Nat.zero_le _

end CollatzConjecture.CycleSmallOdd
end
