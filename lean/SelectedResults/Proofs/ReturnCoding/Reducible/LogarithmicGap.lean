import SelectedResults.Proofs.ReturnCoding.Reducible.ReductionChain

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.ReturnIncidenceEightReducible`
-/

namespace CollatzConjecture
namespace ReturnIncidenceEightReducible

open ReturnIncidence ReturnIncidenceSize ReturnIncidenceHeights ReturnIncidenceEightRChain

/-- The input of a one-step chain contains the letter `1`: it is a rotation of
`c'.flatMap (sub A a b)` with `true ∈ c'`, and `sub A a b true = A :: (!A)^b` with `b ≥ 1`. -/
theorem rchain_last_true_mem {c : List Bool} {u : Bool → List Bool} {B : List Bool} {d : ℕ}
    {fin : List Bool} {uf : Bool → List Bool} (h : RChain c u [(B, d)] fin uf) : true ∈ c := by
  generalize hgs : [(B, d)] = gs at h
  induction h with
  | done c u => exact absurd hgs (List.cons_ne_nil _ _)
  | rotate z zs u gs fin uf _ ih =>
    have hm := ih hgs
    rw [List.mem_append, List.mem_singleton] at hm
    rcases hm with hm | hm
    · exact List.mem_cons_of_mem _ hm
    · rw [hm]; exact List.mem_cons_self
  | step c' u A a b gs fin uf hab hF hT _ _ =>
    rw [List.mem_flatMap]
    refine ⟨true, hT, ?_⟩
    show true ∈ A :: List.replicate (if true = true then b else a) (!A)
    cases A
    · exact List.mem_cons_of_mem _ (List.mem_replicate.mpr ⟨by simp; omega, rfl⟩)
    · exact List.mem_cons_self

/-- The empty chain: if the parity word of a cycle already has a letter of count one, then
`2^S - 3^K ∣ 1`, so `2^S = 3^K + 1` and line (8) holds with room to spare. -/
theorem eight_nil {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x) (hx : 0 < x)
    {fin : List Bool} {uf : Bool → List Bool}
    (hch : RChain (word x S) single [] fin uf) (hsing : ∃ ℓ, fin.count ℓ = 1) :
    (S : ℝ) / 10 < 3 * Real.logb 2 S +
      2 * Real.logb 2 (1 / (1 - (3 : ℝ) ^ ((word x S).count true) / 2 ^ S)) := by
  have hdvd := cycle_dvd_prod_G hx hS hcyc (rchain_chain hch) hsing
  rw [List.map_nil, List.prod_nil, Nat.cast_one] at hdvd
  set K := (word x S).count true with hK
  have h3 : (3 : ℝ) ^ K ≤ 2 ^ S := by
    have hl := lap hx hS hcyc
    have hP := P_ge_one hx hS hcyc S
    have hp : (0 : ℝ) < 3 ^ K := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hP hp.le]
  have hD : (2 : ℝ) ^ S - 3 ^ K = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd) with h | h
    · have := congrArg (fun z : ℤ => (z : ℝ)) h
      push_cast at this
      exact this
    · have := congrArg (fun z : ℤ => (z : ℝ)) h
      push_cast at this
      linarith
  have h2 : (0 : ℝ) < 2 ^ S := by positivity
  have e : 1 - (3 : ℝ) ^ K / 2 ^ S = 1 / 2 ^ S := by
    field_simp
    linarith
  rw [e, one_div_one_div, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  have hS' : (1 : ℝ) ≤ S := by exact_mod_cast hS
  have hlog : 0 ≤ Real.logb 2 S := Real.logb_nonneg (by norm_num) hS'
  have : (0 : ℝ) < S := by linarith
  linarith

/-- **Line (8) for every reducible cycle.** If the parity word of a primitive shortcut cycle
started at its minimum `x ≥ 7` admits some restricted reducing chain (an `RChain` ending at a
letter word with a letter of count one), then line (8) of n-2c042a003c holds. Proof
(n-57dcb1f1eb, §1): take a reducing chain with the fewest steps. If it is empty, `2^S - 3^K ∣ 1`
(`eight_nil`). Otherwise its last step's input `c₁` contains the letter `1`
(`rchain_last_true_mem`), and not exactly once, since then the chain stopped before the last step
would already be reducing and shorter; so `1` occurs twice and `eight_of_rchain'` applies. -/
theorem eight_of_reducible {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    (hred : ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ ∃ ℓ, fin.count ℓ = 1) :
    (S : ℝ) / 10 < 3 * Real.logb 2 S +
      2 * Real.logb 2 (1 / (1 - (3 : ℝ) ^ ((word x S).count true) / 2 ^ S)) := by
  classical
  have hx : 0 < x := by omega
  have hex : ∃ n, ∃ gs fin uf, RChain (word x S) single gs fin uf ∧ gs.length = n ∧
      ∃ ℓ, fin.count ℓ = 1 := by
    obtain ⟨gs, fin, uf, h, hs⟩ := hred
    exact ⟨gs.length, gs, fin, uf, h, rfl, hs⟩
  obtain ⟨gs, fin, uf, hch, hlen, hsing⟩ := Nat.find_spec hex
  rcases List.eq_nil_or_concat gs with rfl | ⟨pre, g, rfl⟩
  · exact eight_nil hS hcyc hx hch hsing
  · obtain ⟨B, d⟩ := g
    rw [List.concat_eq_append] at hch hlen
    refine eight_of_rchain' hS hcyc hprim hmin h7 ht1 hmax hch hsing ?_
    intro c₁ u₁ h1 h2
    have hpos : 0 < c₁.count true := List.count_pos_iff.mpr (rchain_last_true_mem h2)
    by_contra hlt
    have h1eq : c₁.count true = 1 := by omega
    have hle := Nat.find_min' hex ⟨pre, c₁, u₁, h1, rfl, true, h1eq⟩
    rw [List.length_append, List.length_singleton] at hlen
    omega

end ReturnIncidenceEightReducible
end CollatzConjecture
