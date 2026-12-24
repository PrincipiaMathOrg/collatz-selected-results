import SelectedResults.Proofs.Companions.OddBlocks

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.OddTranslation`
-/

namespace CollatzConjecture.OddTranslation

open CollatzConjecture.OddBlockDescent.Graph

variable {x y m : ℕ}

/-- The block `3 2^j 1`. -/
def blk (j : ℕ) : List ℕ := 3 :: (List.replicate j 2 ++ [1])

/-- Concatenation of the blocks `blk j`, `j ∈ js`. -/
def blocks : List ℕ → List ℕ
  | [] => []
  | j :: js => blk j ++ blocks js

/-- A super-block: a run of blocks `3 2^j 1` followed by `12`. -/
def sup (js : List ℕ) : List ℕ := blocks js ++ [1, 2]

/-- The companion's word for a later block `3 2^i 1`. -/
def tau : ℕ → List ℕ
  | 0 => [1, 3]
  | i + 1 => 1 :: 4 :: (List.replicate i 2 ++ [1])

def taus : List ℕ → List ℕ
  | [] => []
  | i :: is => tau i ++ taus is

/-- The companion's word for the first block `3 2^j 1` of a run. -/
def lead (j : ℕ) : List ℕ := 1 :: (List.replicate (j + 1) 2 ++ [1])

/-- The companion's word for a whole super-block. -/
def out : List ℕ → List ℕ
  | [] => [2, 1]
  | j :: js => lead j ++ taus js ++ [3]

theorem off_nil : offset [] = 0 := rfl

theorem off_cons (e : ℕ) (u : List ℕ) : offset (e :: u) = 3 ^ u.length + 2 ^ e * offset u := rfl

theorem off_append (u w : List ℕ) :
    offset (u ++ w) = 3 ^ w.length * offset u + 2 ^ u.sum * offset w := by
  induction u with
  | nil => rw [List.nil_append, off_nil, List.sum_nil, pow_zero, mul_zero, one_mul, zero_add]
  | cons e u ih =>
    rw [List.cons_append, off_cons, off_cons, ih, List.length_append, List.sum_cons, pow_add,
      pow_add]
    ring

theorem off_rep (n : ℕ) : offset (List.replicate n 2 ++ [1]) + 3 ^ (n + 1) = 4 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, off_cons, List.length_append,
      List.length_replicate, List.length_singleton, pow_succ 3 (n + 1), pow_succ 4 (n + 1)]
    norm_num
    linarith

theorem off_blk (j : ℕ) : offset (blk j) + 21 * 3 ^ j = 32 * 4 ^ j := by
  have h := off_rep j
  rw [blk, off_cons, List.length_append, List.length_replicate, List.length_singleton]
  rw [pow_succ 3 j, pow_succ 4 j] at h
  rw [pow_succ 3 j]
  norm_num
  linarith

theorem off_lead (j : ℕ) : offset (lead j) + 9 * 3 ^ j = 32 * 4 ^ j := by
  have h := off_rep (j + 1)
  rw [lead, off_cons, List.length_append, List.length_replicate, List.length_singleton]
  rw [pow_succ 3 (j + 1), pow_succ 4 (j + 1), pow_succ 3 j, pow_succ 4 j] at h
  rw [pow_succ 3 (j + 1), pow_succ 3 j]
  norm_num
  linarith

theorem off_tau (i : ℕ) : offset (tau i) + 27 * 3 ^ i = 32 * 4 ^ i := by
  cases i with
  | zero => rfl
  | succ n =>
    have h := off_rep n
    show offset (1 :: 4 :: (List.replicate n 2 ++ [1])) + 27 * 3 ^ (n + 1) = 32 * 4 ^ (n + 1)
    rw [off_cons, off_cons, List.length_cons, List.length_append, List.length_replicate,
      List.length_singleton]
    rw [pow_succ 3 n, pow_succ 4 n] at h
    rw [pow_succ 3 (n + 1), pow_succ 3 n, pow_succ 4 n]
    norm_num
    linarith

theorem len_blk (j : ℕ) : (blk j).length = j + 2 := by
  simp [blk]

theorem sum_blk (j : ℕ) : (blk j).sum = 2 * j + 4 := by
  simp [blk, List.sum_replicate]
  omega

theorem len_tau (i : ℕ) : (tau i).length = i + 2 := by
  cases i <;> simp [tau]

theorem sum_tau (i : ℕ) : (tau i).sum = 2 * i + 4 := by
  cases i with
  | zero => rfl
  | succ n => simp [tau, List.sum_replicate]; omega

theorem len_lead (j : ℕ) : (lead j).length = j + 3 := by
  simp [lead]

theorem sum_lead (j : ℕ) : (lead j).sum = 2 * j + 4 := by
  simp [lead, List.sum_replicate]
  omega

/-- `p` is the companion's word for the run `q`, up to the final `3`. -/
def W (q p : List ℕ) : Prop :=
  offset p + 4 * 2 ^ q.sum = 3 * offset q + 2 * 3 ^ (q.length + 1) ∧
    p.length = q.length + 1 ∧ p.sum = q.sum

theorem opening (j : ℕ) : W (blk j) (lead j) := by
  refine ⟨?_, by rw [len_lead, len_blk], by rw [sum_lead, sum_blk]⟩
  have hb := off_blk j
  have hh := off_lead j
  rw [sum_blk, len_blk]
  have e1 : (2 : ℕ) ^ (2 * j + 4) = 16 * 4 ^ j := by
    rw [pow_add, pow_mul]; ring
  have e2 : (3 : ℕ) ^ (j + 2 + 1) = 27 * 3 ^ j := by ring
  rw [e1, e2]
  linarith

theorem extend {q p : List ℕ} (h : W q p) (i : ℕ) : W (q ++ blk i) (p ++ tau i) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [off_append, off_append, List.sum_append, List.length_append, len_blk, len_tau, sum_blk,
      h3]
    have hb := off_blk i
    have ht := off_tau i
    have e1 : (2 : ℕ) ^ (q.sum + (2 * i + 4)) = 2 ^ q.sum * (16 * 4 ^ i) := by
      rw [pow_add, pow_add, pow_mul]; ring
    have e2 : (3 : ℕ) ^ (q.length + (i + 2) + 1) = 3 ^ (q.length + 1) * (9 * 3 ^ i) := by ring
    have e3 : (3 : ℕ) ^ (i + 2) = 9 * 3 ^ i := by ring
    rw [e1, e2, e3]
    zify at h1 hb ht ⊢
    linear_combination (9 * (3 : ℤ) ^ i) * h1 + (2 : ℤ) ^ q.sum * ht - 3 * (2 : ℤ) ^ q.sum * hb
  · rw [List.length_append, List.length_append, h2, len_blk, len_tau]
    omega
  · rw [List.sum_append, List.sum_append, h3, sum_blk, sum_tau]

theorem chain (js : List ℕ) : ∀ {q p : List ℕ}, W q p → W (q ++ blocks js) (p ++ taus js) := by
  induction js with
  | nil => intro q p h; simpa [blocks, taus] using h
  | cons i js ih =>
    intro q p h
    have := ih (extend h i)
    simpa [blocks, taus, List.append_assoc] using this

/-- The translated numerator identity for every super-block. -/
theorem key (js : List ℕ) :
    (out js).length = (sup js).length ∧ (out js).sum = (sup js).sum ∧
      offset (sup js) + 2 * 3 ^ (sup js).length = 2 * 2 ^ (sup js).sum + offset (out js) := by
  cases js with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons j js =>
    obtain ⟨h1, h2, h3⟩ := chain js (opening j)
    have hs : sup (j :: js) = (blk j ++ blocks js) ++ [1, 2] := rfl
    have ho : out (j :: js) = (lead j ++ taus js) ++ [3] := rfl
    rw [hs, ho]
    generalize blk j ++ blocks js = q at h1 h2 h3 ⊢
    generalize lead j ++ taus js = p at h1 h2 h3 ⊢
    refine ⟨?_, ?_, ?_⟩
    · simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · simp only [List.sum_append, List.sum_cons, List.sum_nil]; omega
    · rw [off_append, off_append, List.sum_append, List.length_append, h3]
      have c12 : offset [1, 2] = 5 := rfl
      have c3 : offset [3] = 1 := rfl
      rw [c12, c3]
      simp only [List.length_cons, List.length_nil, List.sum_cons, List.sum_nil]
      zify at h1 ⊢
      linear_combination (-3 : ℤ) * h1

/-- The relation `y + 2 = x` at every cut. -/
def S : State := ⟨1, 0, 2, 1, by decide, by decide⟩

theorem check (js : List ℕ) : Check S S (sup js) (out js) := by
  obtain ⟨hl, hs, h⟩ := key js
  show 2 ^ (out js).sum * 1 * 1 * 3 ^ (sup js).length =
      3 ^ (out js).length * 1 * 2 ^ (sup js).sum * 1 ∧
    2 ^ (out js).sum * 1 * (1 * offset (sup js) + 0 * 2 ^ (sup js).sum) +
        3 ^ (out js).length * 1 * 2 ^ (sup js).sum * 2 =
      2 ^ (out js).sum * 1 * 2 * 2 ^ (sup js).sum +
        3 ^ (out js).length * 1 * 2 ^ (sup js).sum * 0 + offset (out js) * 2 ^ (sup js).sum * 1 * 1
  rw [hl, hs]
  refine ⟨by ring, ?_⟩
  calc 2 ^ (sup js).sum * 1 * (1 * offset (sup js) + 0 * 2 ^ (sup js).sum) +
        3 ^ (sup js).length * 1 * 2 ^ (sup js).sum * 2
      = 2 ^ (sup js).sum * (offset (sup js) + 2 * 3 ^ (sup js).length) := by ring
    _ = 2 ^ (sup js).sum * (2 * 2 ^ (sup js).sum + offset (out js)) := by rw [h]
    _ = _ := by ring

theorem tau_pos (i : ℕ) : ∀ e ∈ tau i, 0 < e := by
  intro e he
  cases i with
  | zero => simp [tau] at he; omega
  | succ n =>
    simp [tau, List.mem_replicate] at he
    omega

theorem taus_pos (is : List ℕ) : ∀ e ∈ taus is, 0 < e := by
  induction is with
  | nil => intro e he; simp [taus] at he
  | cons i is ih =>
    intro e he
    simp only [taus, List.mem_append] at he
    rcases he with he | he
    · exact tau_pos i e he
    · exact ih e he

theorem lead_pos (j : ℕ) : ∀ e ∈ lead j, 0 < e := by
  intro e he
  simp [lead, List.mem_replicate] at he
  omega

theorem pos_append {u w : List ℕ} (hu : ∀ e ∈ u, 0 < e) (hw : ∀ e ∈ w, 0 < e) :
    ∀ e ∈ u ++ w, 0 < e := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hu e h
  · exact hw e h

theorem good (js : List ℕ) : Good (out js) := by
  cases js with
  | nil => intro e he; simp [out] at he; omega
  | cons j js =>
    exact pos_append (pos_append (lead_pos j) (taus_pos js)) (by intro e he; simp at he; omega)

end CollatzConjecture.OddTranslation
