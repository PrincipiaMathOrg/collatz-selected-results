import Mathlib
import SelectedResults.Proofs.ReturnCoding.SmallCycles.FloorReachA
import SelectedResults.Proofs.ReturnCoding.SmallCycles.FloorReachB
import SelectedResults.Proofs.ReturnCoding.SmallCycles.FloorReachC
import SelectedResults.Proofs.ReturnCoding.SmallCycles.FloorReachD
import SelectedResults.Proofs.ReturnCoding.SmallCycles.FloorReachE

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.CycleOdd305`
-/

namespace CollatzConjecture.CycleOdd305

open Function CollatzConjecture.SignedPrefixGate CollatzConjecture.FloorReach

set_option maxRecDepth 100000 in
theorem check305 : ∀ J < 306, ∀ p < 2 * J + 2, 3 ^ J < 2 ^ p →
    10031 * 3 ^ J ≤ 10000 * 2 ^ p := by
  decide +kernel

theorem all_chunks : ∀ j < 55, allR 200 (1 + 600 * j) 600 = true := by
  intro j hj
  interval_cases j
  exacts [FloorReachA.c0, FloorReachA.c1, FloorReachA.c2, FloorReachA.c3, FloorReachA.c4, FloorReachA.c5, FloorReachA.c6, FloorReachA.c7, FloorReachA.c8, FloorReachA.c9, FloorReachA.c10, FloorReachB.c11, FloorReachB.c12, FloorReachB.c13, FloorReachB.c14, FloorReachB.c15, FloorReachB.c16, FloorReachB.c17, FloorReachB.c18, FloorReachB.c19, FloorReachB.c20, FloorReachB.c21, FloorReachC.c22, FloorReachC.c23, FloorReachC.c24, FloorReachC.c25, FloorReachC.c26, FloorReachC.c27, FloorReachC.c28, FloorReachC.c29, FloorReachC.c30, FloorReachC.c31, FloorReachC.c32, FloorReachD.c33, FloorReachD.c34, FloorReachD.c35, FloorReachD.c36, FloorReachD.c37, FloorReachD.c38, FloorReachD.c39, FloorReachD.c40, FloorReachD.c41, FloorReachD.c42, FloorReachD.c43, FloorReachE.c44, FloorReachE.c45, FloorReachE.c46, FloorReachE.c47, FloorReachE.c48, FloorReachE.c49, FloorReachE.c50, FloorReachE.c51, FloorReachE.c52, FloorReachE.c53, FloorReachE.c54]

theorem floor_reach {n : ℕ} (h0 : 0 < n) (h : n ≤ 33000) : ∃ k, shortcutStep^[k] n = 1 :=
  chunk (all_chunks ((n - 1) / 600) (by omega)) (by omega) (by omega)

theorem no_cycle_305 {a p : ℕ} (ha : 32898 ≤ a) (hp : 0 < p) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) (hJ : oddCount p a ≤ 305) : False := by
  have ha0 : 0 < a := by omega
  have T := CycleTight.cycle_tight ha0 hp hc hmin (by omega)
  have G := CycleSmallOdd.cycle_gap ha0 hc hmin
  generalize oddCount p a = J at T G hJ
  have hp2 : p < 2 * J + 2 := by
    have : 2 ^ p < 2 ^ (2 * J + 2) :=
      calc 2 ^ p < 3 ^ (J + 1) := T.2
        _ < 4 ^ (J + 1) := Nat.pow_lt_pow_left (by norm_num) (by omega)
        _ = 2 ^ (2 * J + 2) := by rw [show 2 * J + 2 = 2 * (J + 1) by ring, pow_mul]; norm_num
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  have K := check305 J (by omega) p hp2 T.1
  have hG : 0 < 3 ^ J := by positivity
  generalize 3 ^ J = Gp at K G hG
  generalize 2 ^ p = P at K G
  have h1 : Gp * (10031 * (3 * a - J)) ≤ Gp * (10000 * (3 * a)) :=
    calc Gp * (10031 * (3 * a - J)) = (10031 * Gp) * (3 * a - J) := by ring
      _ ≤ (10000 * P) * (3 * a - J) := Nat.mul_le_mul_right _ K
      _ = 10000 * (P * (3 * a - J)) := by ring
      _ ≤ 10000 * (Gp * (3 * a)) := Nat.mul_le_mul_left _ G
      _ = Gp * (10000 * (3 * a)) := by ring
  have h2 := Nat.le_of_mul_le_mul_left h1 hG
  omega

/-- **Cycles with at most 305 odd steps pass through 1.** -/
theorem cycle_odd_305 {a p : ℕ} (ha : 0 < a) (hp : 0 < p) (hc : shortcutStep^[p] a = a)
    (hmin : ∀ s, a ≤ shortcutStep^[s] a) (hJ : oddCount p a ≤ 305) :
    ∃ k, shortcutStep^[k] a = 1 := by
  by_cases hs : a ≤ 33000
  · exact floor_reach ha hs
  · exact (no_cycle_305 (by omega) hp hc hmin hJ).elim

end CollatzConjecture.CycleOdd305
