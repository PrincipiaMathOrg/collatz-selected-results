import SelectedResults.Proofs.ReturnCoding.Reducible.Heights

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.ReturnIncidenceEightRChain`
-/

namespace CollatzConjecture
namespace ReturnIncidenceEightRChain

open ReturnIncidence ReturnIncidenceSize ReturnIncidenceHeights

theorem bit_add_mul {x S : ℕ} (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    ∀ n, bit x (t + S * n) = bit x t
  | 0 => by rw [Nat.mul_zero, Nat.add_zero]
  | n + 1 => by
    rw [Nat.mul_add, Nat.mul_one, ← Nat.add_assoc, bit_periodic hcyc, bit_add_mul hcyc t n]

theorem bit_mod {x S : ℕ} (hcyc : shortcutStep^[S] x = x) (t : ℕ) :
    bit x (t % S) = bit x t := by
  conv_rhs => rw [← Nat.mod_add_div t S]
  rw [bit_add_mul hcyc]

theorem reads_get (e : ℕ → Bool) : ∀ (p : ℕ) (U : List Bool), Reads e p U →
    ∀ j (h : j < U.length), e (p + j) = U.get ⟨j, h⟩
  | _, [], _, j, h => absurd h (Nat.not_lt_zero j)
  | p, b :: bs, hr, 0, _ => by
    have hr' : e p = b ∧ Reads e (p + 1) bs := hr
    exact hr'.1
  | p, b :: bs, hr, j + 1, h => by
    have hr' : e p = b ∧ Reads e (p + 1) bs := hr
    have hj : j < bs.length := by simp at h; omega
    have := reads_get e (p + 1) bs hr'.2 j hj
    rw [show p + (j + 1) = p + 1 + j by omega, this]
    rfl

theorem reads_rep (e : ℕ → Bool) (u : Bool → List Bool) (y : Bool) : ∀ (b p i : ℕ), i < b →
    Reads e p ((List.replicate b y).flatMap u) → Reads e (p + i * (u y).length) (u y)
  | 0, _, _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | b + 1, p, 0, _, h => by
    rw [List.replicate_succ, List.flatMap_cons, reads_append] at h
    rw [Nat.zero_mul, Nat.add_zero]
    exact h.1
  | b + 1, p, i + 1, hi, h => by
    rw [List.replicate_succ, List.flatMap_cons, reads_append] at h
    have := reads_rep e u y b (p + (u y).length) i (by omega) h.2
    rwa [show p + (u y).length + i * (u y).length = p + (i + 1) * (u y).length by ring] at this

theorem mod_ne {m n S : ℕ} (h1 : m < n) (h2 : n < m + S) : m % S ≠ n % S := by
  intro h
  have h0 := Nat.sub_mod_eq_zero_of_mod_eq h.symm
  have hlt : n - m < S := by omega
  rw [Nat.mod_eq_of_lt hlt] at h0
  omega

theorem split_two {c : List Bool} {y : Bool} (h : 2 ≤ c.count y) :
    ∃ l1 l2 l3 : List Bool, c = l1 ++ y :: (l2 ++ y :: l3) := by
  have hm : y ∈ c := List.count_pos_iff.mp (by omega)
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hm
  by_cases ht : y ∈ t
  · obtain ⟨t1, t2, rfl⟩ := List.append_of_mem ht
    exact ⟨s, t1, t2, rfl⟩
  · have h0 : t.count y = 0 := List.count_eq_zero.mpr ht
    rw [List.count_append, List.count_cons_self, h0] at h
    have hs : y ∈ s := List.count_pos_iff.mp (by omega)
    obtain ⟨s1, s2, rfl⟩ := List.append_of_mem hs
    exact ⟨s1, s2, t, by simp⟩

section Invariants

variable {x S : ℕ} {c : List Bool} {u : Bool → List Bool} {gs : List (List Bool × ℕ)}
  {fin : List Bool} {uf : Bool → List Bool}

theorem rchain_good (hcyc : shortcutStep^[S] x = x) (h : RChain c u gs fin uf) :
    ∀ p, Good (bit x) S c u p → ∃ q, Good (bit x) S fin uf q := by
  induction h with
  | done c u => exact fun p hp => ⟨p, hp⟩
  | rotate z zs u gs fin uf _ ih =>
    intro p hp
    exact ih _ (good_rotate _ S (bit_periodic hcyc) hp)
  | step c' u A a b gs fin uf hab _ _ _ ih =>
    intro p hp
    apply ih p
    obtain ⟨hr, hl⟩ := hp
    exact ⟨by rwa [fm_assoc] at hr, by rwa [fm_assoc] at hl⟩

theorem rchain_cnt (y : Bool) (h : RChain c u gs fin uf) :
    (fin.flatMap uf).count y = (c.flatMap u).count y := by
  induction h with
  | done c u => rfl
  | rotate z zs u gs fin uf _ ih =>
    rw [ih]
    simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      List.count_append]
    omega
  | step c' u A a b gs fin uf hab _ _ _ ih => rw [ih, fm_assoc]

theorem rchain_ne (h : RChain c u gs fin uf) : (∀ ℓ, u ℓ ≠ []) → ∀ ℓ, uf ℓ ≠ [] := by
  induction h with
  | done c u => exact id
  | rotate z zs u gs fin uf _ ih => exact ih
  | step c' u A a b gs fin uf hab _ _ _ ih =>
    intro hu
    apply ih
    intro ℓ
    show (A :: List.replicate (if ℓ then b else a) (!A)).flatMap u ≠ []
    rw [List.flatMap_cons]
    intro he
    exact hu A (List.append_eq_nil_iff.mp he).1

theorem single_ne : ∀ ℓ : Bool, single ℓ ≠ [] := fun ℓ => List.cons_ne_nil ℓ []

theorem rc_good0 : Good (bit x) S (word x S) single 0 := by
  refine ⟨?_, ?_⟩
  · rw [flatMap_single]
    show Reads (bit x) 0 ((List.range S).map (bit x))
    rw [List.range_eq_range']
    exact reads_range _ S 0
  · rw [flatMap_single]
    show ((List.range S).map (bit x)).length = S
    simp

/-- The last step of a chain: the letter word is (a rotation of) `c'.flatMap (sub A a b)` with
both letters in `c'`, `B = u (!A)` and `d = b - a`. -/
theorem rc_last_step (hcyc : shortcutStep^[S] x = x) {B : List Bool} {d : ℕ}
    (h : RChain c u [(B, d)] fin uf) : ∀ p, Good (bit x) S c u p →
      ∃ (c' : List Bool) (A : Bool) (a b q : ℕ), a < b ∧ false ∈ c' ∧ true ∈ c' ∧
        B = u (!A) ∧ d = b - a ∧ c.count true = (c'.flatMap (sub A a b)).count true ∧
        Good (bit x) S (c'.flatMap (sub A a b)) u q := by
  generalize hgs : [(B, d)] = gs at h
  induction h with
  | done c u => intro _ _; exact absurd hgs (List.cons_ne_nil _ _)
  | rotate z zs u gs fin uf _ ih =>
    intro p hp
    obtain ⟨c', A, a, b, q, hab, hF, hT, hB, hd, hc, hg⟩ :=
      ih hgs _ (good_rotate _ S (bit_periodic hcyc) hp)
    refine ⟨c', A, a, b, q, hab, hF, hT, hB, hd, ?_, hg⟩
    rw [← hc]
    exact ((List.perm_append_singleton z zs).count_eq true).symm
  | step c' u A a b gs fin uf hab hF hT _ _ =>
    intro p hp
    obtain ⟨h1, -⟩ := List.cons.inj hgs
    obtain ⟨hB, hd⟩ := Prod.mk.inj h1
    exact ⟨c', A, a, b, p, hab, hF, hT, hB, hd, rfl, hp⟩

end Invariants

/-- **hocc**: the last step's block `B` is nonempty, `d s_B ≤ S`, and `B^d` is read consecutively
along the orbit. -/
theorem occ_last {x S : ℕ} (hcyc : shortcutStep^[S] x = x) {c : List Bool}
    {u : Bool → List Bool} {B : List Bool} {d : ℕ} {fin : List Bool} {uf : Bool → List Bool}
    {q : ℕ} (h : RChain c u [(B, d)] fin uf) (hg : Good (bit x) S c u q)
    (hne : ∀ ℓ, u ℓ ≠ []) :
    B ≠ [] ∧ d * B.length ≤ S ∧ ∃ p, ∀ i < d, ReadsAt (shortcutStep^[p + i * B.length] x) B := by
  obtain ⟨c', A, a, b, q', hab, hF, hT, rfl, rfl, -, hg'⟩ := rc_last_step hcyc h q hg
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hT
  have hsub : (sub A a b true).flatMap u = u A ++ (List.replicate b (!A)).flatMap u := by
    show (A :: List.replicate b (!A)).flatMap u = _
    rw [List.flatMap_cons]
  obtain ⟨hr, hl⟩ := hg'
  simp only [List.flatMap_append, List.flatMap_cons, hsub, List.append_assoc, reads_append] at hr
  simp only [List.flatMap_append, List.flatMap_cons, hsub, List.append_assoc, List.length_append,
    rep_fm_len] at hl
  refine ⟨hne _, ?_, q' + ((s.flatMap (sub A a b)).flatMap u).length + (u A).length, ?_⟩
  · have h1 : (b - a) * (u (!A)).length ≤ b * (u (!A)).length :=
      Nat.mul_le_mul_right _ (Nat.sub_le b a)
    omega
  · intro i hi j hj
    rw [bit_iter]
    have hr2 := reads_rep (bit x) u (!A) b _ i (by omega) hr.2.2.1
    have := reads_get _ _ _ hr2 j hj
    rw [show j + (q' + ((s.flatMap (sub A a b)).flatMap u).length + (u A).length +
        i * (u (!A)).length) = q' + ((s.flatMap (sub A a b)).flatMap u).length + (u A).length +
        i * (u (!A)).length + j by ring]
    exact this

/-- If the letter `1` occurs twice in the letter word, its block `W = u true` has two disjoint
cyclic occurrences, `2 s_W ≤ S` and `2 k_W ≤ k(c.flatMap u)`. -/
theorem two_copies {x S : ℕ} (hcyc : shortcutStep^[S] x = x) {c : List Bool}
    {u : Bool → List Bool} {p : ℕ} (hg : Good (bit x) S c u p) (h2 : 2 ≤ c.count true) :
    TwoCopies x S (u true) ∧ 2 * (u true).length ≤ S ∧
      2 * (u true).count true ≤ (c.flatMap u).count true := by
  obtain ⟨l1, l2, l3, rfl⟩ := split_two h2
  obtain ⟨hr, hl⟩ := hg
  simp only [List.flatMap_append, List.flatMap_cons, reads_append] at hr
  simp only [List.flatMap_append, List.flatMap_cons, List.length_append] at hl
  refine ⟨⟨p + (l1.flatMap u).length,
    p + (l1.flatMap u).length + (u true).length + (l2.flatMap u).length, ?_, ?_, ?_⟩,
    by omega, ?_⟩
  · intro j hj
    rw [bit_mod hcyc]
    exact reads_get _ _ _ hr.2.1 j hj
  · intro j hj
    rw [bit_mod hcyc]
    exact reads_get _ _ _ hr.2.2.2.1 j hj
  · intro i hi i' hi'
    exact mod_ne (by omega) (by omega)
  · simp only [List.flatMap_append, List.flatMap_cons, List.count_append]
    omega

/-- `H(W) ≤ S/2` from `2 s_W ≤ S`, `2 k_W ≤ K` and `γ K ≤ S` (on a cycle `3^K ≤ 2^S`). -/
theorem hc_le {x S : ℕ} (hx : 0 < x) (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    {W : List Bool} (hs : 2 * W.length ≤ S) (hk : 2 * W.count true ≤ (word x S).count true) :
    Hc W ≤ (S : ℝ) / 2 := by
  have h3 : (3 : ℝ) ^ ((word x S).count true) ≤ 2 ^ S := by
    have hl := lap hx hS hcyc
    have hP := P_ge_one hx hS hcyc S
    have hp : (0 : ℝ) < 3 ^ ((word x S).count true) := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hP hp.le]
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) h3
  rw [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num)] at hlog
  have hg3 : Real.logb 2 3 = gam := rfl
  rw [hg3] at hlog
  have hg : (0 : ℝ) ≤ gam := le_of_lt (lt_trans one_pos gam_gt_one)
  have hs' : (2 : ℝ) * W.length ≤ S := by exact_mod_cast hs
  have hk' : (2 : ℝ) * W.count true ≤ (word x S).count true := by exact_mod_cast hk
  have hm := mul_le_mul_of_nonneg_left hk' hg
  show max (W.length : ℝ) (gam * (W.count true : ℝ)) ≤ (S : ℝ) / 2
  apply max_le
  · linarith
  · nlinarith

/-- **Line (8)** of n-2c042a003c with `hocc` derived and `hW` reduced to: the letter `1` occurs
at least twice in the letter word `c₁` before the last step. -/
theorem eight_of_rchain' {x S : ℕ} (hS : 0 < S) (hcyc : shortcutStep^[S] x = x)
    (hprim : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    (hmin : ∀ t, x ≤ shortcutStep^[t] x) (h7 : 7 ≤ x)
    {t1 : ℕ} (ht1 : t1 < S) (hmax : ∀ t, shortcutStep^[t] x ≤ shortcutStep^[t1] x)
    {pre : List (List Bool × ℕ)} {B : List Bool} {d : ℕ} {fin : List Bool}
    {uf : Bool → List Bool}
    (hch : RChain (word x S) single (pre ++ [(B, d)]) fin uf) (hsing : ∃ ℓ, fin.count ℓ = 1)
    (htwo : ∀ c₁ u₁, RChain (word x S) single pre c₁ u₁ → RChain c₁ u₁ [(B, d)] fin uf →
      2 ≤ c₁.count true) :
    (S : ℝ) / 10 < 3 * Real.logb 2 S +
      2 * Real.logb 2 (1 / (1 - (3 : ℝ) ^ ((word x S).count true) / 2 ^ S)) := by
  have hx : 0 < x := by omega
  refine eight hS hcyc hprim hmin h7 ht1 hmax hch hsing ?_ ?_
  · intro _
    obtain ⟨c₁, u₁, h1, h2⟩ := rchain_split hch pre [(B, d)] rfl
    obtain ⟨q, hq⟩ := rchain_good hcyc h1 0 rc_good0
    exact occ_last hcyc h2 hq (rchain_ne h1 single_ne)
  · intro c₁ u₁ h1 h2
    obtain ⟨q, hq⟩ := rchain_good hcyc h1 0 rc_good0
    obtain ⟨hT, hs, hk⟩ := two_copies hcyc hq (htwo c₁ u₁ h1 h2)
    rw [rchain_cnt true h1, flatMap_single] at hk
    exact ⟨hT, hc_le hx hS hcyc hs hk⟩

end ReturnIncidenceEightRChain
end CollatzConjecture
