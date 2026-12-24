import SelectedResults.Proofs.Companions.Translation

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.OddCompanionGraph`
-/

namespace CollatzConjecture.OddCompanionGraph

open CollatzConjecture.OddBlockDescent.Graph
open CollatzConjecture.OddTranslation (blk lead tau taus blocks sup out off_append off_cons off_nil)

variable {x y m : ℕ}

/-- The affine map of an exponent word. -/
def F (u : List ℕ) (q : ℚ) : ℚ := ((3 : ℚ) ^ u.length * q + offset u) / 2 ^ u.sum

/-- The companion value attached by a state: `Rel s x y` says `y = phi s x`. -/
def phi (s : State) (q : ℚ) : ℚ := ((s.a : ℚ) * q + s.b - s.c) / s.d

/-- Reading `u` from state `s` leads to state `t` while the companion reads `v`. -/
def Edge (s t : State) (u v : List ℕ) : Prop := ∀ q : ℚ, phi t (F u q) = F v (phi s q)

theorem F_nil (q : ℚ) : F [] q = q := by
  simp [F, off_nil]

theorem F_append (u w : List ℕ) (q : ℚ) : F (u ++ w) q = F w (F u q) := by
  simp only [F, off_append, List.length_append, List.sum_append, pow_add]
  push_cast
  field_simp
  ring

theorem Edge.nil (s : State) : Edge s s [] [] := fun q => by rw [F_nil, F_nil]

theorem Edge.cast {s t : State} {u u' v : List ℕ} (h : Edge s t u v) (e : u = u') :
    Edge s t u' v := e ▸ h

theorem Edge.trans {s t r : State} {u v u' v' : List ℕ} (h : Edge s t u v) (g : Edge t r u' v') :
    Edge s r (u ++ u') (v ++ v') := fun q => by
  rw [F_append, F_append, g, h]

theorem gap (s t : State) (u v : List ℕ) (q : ℚ) :
    phi t (F u q) - F v (phi s q) =
      (q * ((2 : ℚ) ^ v.sum * s.d * t.a * 3 ^ u.length - 3 ^ v.length * t.d * 2 ^ u.sum * s.a) +
        ((2 : ℚ) ^ v.sum * s.d * (t.a * offset u + t.b * 2 ^ u.sum) +
            3 ^ v.length * t.d * 2 ^ u.sum * s.c -
          (2 ^ v.sum * s.d * t.c * 2 ^ u.sum + 3 ^ v.length * t.d * 2 ^ u.sum * s.b +
            offset v * 2 ^ u.sum * s.d * t.d))) /
        (2 ^ u.sum * t.d * 2 ^ v.sum * s.d) := by
  have hs : (s.d : ℚ) ≠ 0 := by exact_mod_cast s.pd.ne'
  have ht : (t.d : ℚ) ≠ 0 := by exact_mod_cast t.pd.ne'
  simp only [phi, F]
  field_simp
  ring

/-- `Graph.Check` is exactly the affine identity behind an edge. -/
theorem check_iff {s t : State} {u v : List ℕ} : Check s t u v ↔ Edge s t u v := by
  have hs : (s.d : ℚ) ≠ 0 := by exact_mod_cast s.pd.ne'
  have ht : (t.d : ℚ) ≠ 0 := by exact_mod_cast t.pd.ne'
  have den : ((2 : ℚ) ^ u.sum * t.d * 2 ^ v.sum * s.d) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) ht)
      (pow_ne_zero _ two_ne_zero)) hs
  show (2 ^ v.sum * s.d * t.a * 3 ^ u.length = 3 ^ v.length * t.d * 2 ^ u.sum * s.a ∧
      2 ^ v.sum * s.d * (t.a * offset u + t.b * 2 ^ u.sum) + 3 ^ v.length * t.d * 2 ^ u.sum * s.c =
        2 ^ v.sum * s.d * t.c * 2 ^ u.sum + 3 ^ v.length * t.d * 2 ^ u.sum * s.b +
          offset v * 2 ^ u.sum * s.d * t.d) ↔ _
  constructor
  · rintro ⟨h1, h2⟩ q
    have e1 : ((2 ^ v.sum * s.d * t.a * 3 ^ u.length : ℕ) : ℚ) =
        ((3 ^ v.length * t.d * 2 ^ u.sum * s.a : ℕ) : ℚ) := by rw [h1]
    have e2 : ((2 ^ v.sum * s.d * (t.a * offset u + t.b * 2 ^ u.sum) +
        3 ^ v.length * t.d * 2 ^ u.sum * s.c : ℕ) : ℚ) =
        ((2 ^ v.sum * s.d * t.c * 2 ^ u.sum + 3 ^ v.length * t.d * 2 ^ u.sum * s.b +
          offset v * 2 ^ u.sum * s.d * t.d : ℕ) : ℚ) := by rw [h2]
    push_cast at e1 e2
    rw [← sub_eq_zero, gap, div_eq_zero_iff]
    left
    linear_combination q * e1 + e2
  · intro h
    have h0 := h 0
    have h1 := h 1
    rw [← sub_eq_zero, gap, div_eq_zero_iff, or_iff_left den] at h0 h1
    refine ⟨?_, ?_⟩
    · have e : ((2 ^ v.sum * s.d * t.a * 3 ^ u.length : ℕ) : ℚ) =
          ((3 ^ v.length * t.d * 2 ^ u.sum * s.a : ℕ) : ℚ) := by
        push_cast
        linear_combination h1 - h0
      exact_mod_cast e
    · have e : ((2 ^ v.sum * s.d * (t.a * offset u + t.b * 2 ^ u.sum) +
          3 ^ v.length * t.d * 2 ^ u.sum * s.c : ℕ) : ℚ) =
          ((2 ^ v.sum * s.d * t.c * 2 ^ u.sum + 3 ^ v.length * t.d * 2 ^ u.sum * s.b +
            offset v * 2 ^ u.sum * s.d * t.d : ℕ) : ℚ) := by
        push_cast
        linear_combination h0
      exact_mod_cast e

/-- `x - 2`: the companion at an ordinary cut. -/
def H : State := ⟨1, 0, 2, 1, by decide, by decide⟩
/-- `2x - 3`: the companion after `122`. -/
def A : State := ⟨2, 0, 3, 1, by decide, by decide⟩
def G : State := ⟨4, 0, 3, 1, by decide, by decide⟩
def M1 : State := ⟨16, 0, 3, 1, by decide, by decide⟩
def M2 : State := ⟨4, 0, 1, 1, by decide, by decide⟩
def N1 : State := ⟨8, 0, 3, 1, by decide, by decide⟩
def N2 : State := ⟨2, 0, 1, 1, by decide, by decide⟩
/-- `(x - 1)/2`: the companion inside a run of ones. -/
def Z : State := ⟨1, 0, 1, 2, by decide, by decide⟩

section edges

theorem e_H12 : Edge H H [1, 2] [2, 1] := by
  intro q
  simp only [phi, F, H, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_H122 : Edge H A [1, 2, 2] [2, 1, 1] := by
  intro q
  simp only [phi, F, H, A, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_A12 : Edge A H [1, 2] [1, 3] := by
  intro q
  simp only [phi, F, A, H, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_A122 : Edge A A [1, 2, 2] [1, 3, 1] := by
  intro q
  simp only [phi, F, A, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_H3 : Edge H G [3] [1] := by
  intro q
  simp only [phi, F, H, G, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_G2 : Edge G G [2] [2] := by
  intro q
  simp only [phi, F, G, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_G3 : Edge G N1 [3] [2] := by
  intro q
  simp only [phi, F, G, N1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_M1_2 : Edge M1 N1 [2] [3] := by
  intro q
  simp only [phi, F, M1, N1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_M1_3 : Edge M1 M1 [3] [3] := by
  intro q
  simp only [phi, F, M1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_M2_2 : Edge M2 N1 [2] [1] := by
  intro q
  simp only [phi, F, M2, N1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_M2_3 : Edge M2 M1 [3] [1] := by
  intro q
  simp only [phi, F, M2, M1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_N1_2 : Edge N1 N2 [2] [4] := by
  intro q
  simp only [phi, F, N1, N2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_N1_3 : Edge N1 M2 [3] [4] := by
  intro q
  simp only [phi, F, N1, M2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_N2_2 : Edge N2 N2 [2] [2] := by
  intro q
  simp only [phi, F, N2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_N2_3 : Edge N2 M2 [3] [2] := by
  intro q
  simp only [phi, F, N2, M2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_M1_exit : Edge M1 H [1, 1, 1, 2] [3, 2, 1, 3] := by
  intro q
  simp only [phi, F, M1, H, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_M2_exit : Edge M2 H [1, 1, 1, 2] [1, 2, 1, 3] := by
  intro q
  simp only [phi, F, M2, H, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_N1_1 : Edge N1 Z [1] [5] := by
  intro q
  simp only [phi, F, N1, Z, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_N2_1 : Edge N2 Z [1] [3] := by
  intro q
  simp only [phi, F, N2, Z, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_Z1 : Edge Z Z [1] [1] := by
  intro q
  simp only [phi, F, Z, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_Z_a : Edge Z M2 [1, 2, 4, 5, 1] [4, 1, 2, 1, 2] := by
  intro q
  simp only [phi, F, Z, M2, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

theorem e_Z_b : Edge Z M1 [1, 2, 5, 4, 2] [4, 1, 1, 1, 2] := by
  intro q
  simp only [phi, F, Z, M1, off_cons, off_nil, List.length_cons, List.length_nil,
    List.sum_cons, List.sum_nil]
  push_cast
  ring

end edges

/-- From `A = 2H + 1`, an `H` output beginning `1 2 f` becomes `1 1 (f + 2)`. -/
theorem repl {T : State} {u ρ : List ℕ} {f : ℕ} (h : Edge H T u (1 :: 2 :: f :: ρ)) :
    Edge A T u (1 :: 1 :: (f + 2) :: ρ) := by
  intro q
  rw [h q]
  show F ([1, 2, f] ++ ρ) (phi H q) = F ([1, 1, f + 2] ++ ρ) (phi A q)
  rw [F_append, F_append]
  congr 1
  simp only [phi, F, H, A, off_cons, off_nil, List.length_cons, List.length_nil, List.sum_cons,
    List.sum_nil]
  push_cast
  field_simp
  ring

/-- States `0, 1, 2, 3` and `≥ 4` stand for `G, M1, M2, N1, N2`. -/
def st : ℕ → State
  | 0 => G
  | 1 => M1
  | 2 => M2
  | 3 => N1
  | _ => N2

/-- The output letter, the same for both input letters `2` and `3`. -/
def outl : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 1
  | 3 => 4
  | _ => 2

/-- The next state; the first argument is the input letter, `2` or `3` (any other value). -/
def nx : ℕ → ℕ → ℕ
  | 2, 0 => 0
  | 2, 1 => 3
  | 2, 2 => 3
  | 2, _ => 4
  | _, 0 => 3
  | _, 1 => 1
  | _, 2 => 1
  | _, _ => 2

def runQ (q : ℕ) : List ℕ → ℕ
  | [] => q
  | e :: V => runQ (nx e q) V

def outs (q : ℕ) : List ℕ → List ℕ
  | [] => []
  | e :: V => outl q :: outs (nx e q) V

/-- Words over `{2, 3}`. -/
def TwoThree (V : List ℕ) : Prop := ∀ e ∈ V, e = 2 ∨ e = 3

theorem step1 (q e : ℕ) (he : e = 2 ∨ e = 3) : Edge (st q) (st (nx e q)) [e] [outl q] := by
  rcases he with rfl | rfl
  · rcases q with _ | _ | _ | _ | q
    · exact e_G2
    · exact e_M1_2
    · exact e_M2_2
    · exact e_N1_2
    · exact e_N2_2
  · rcases q with _ | _ | _ | _ | q
    · exact e_G3
    · exact e_M1_3
    · exact e_M2_3
    · exact e_N1_3
    · exact e_N2_3

theorem path (V : List ℕ) (hV : TwoThree V) (q : ℕ) :
    Edge (st q) (st (runQ q V)) V (outs q V) := by
  induction V generalizing q with
  | nil => exact Edge.nil _
  | cons e V ih =>
    have he : e = 2 ∨ e = 3 := hV e (List.mem_cons_self ..)
    have hV' : TwoThree V := fun a ha => hV a (List.mem_cons_of_mem _ ha)
    have h := Edge.trans (step1 q e he) (ih hV' (nx e q))
    simp only [List.singleton_append] at h
    simp only [runQ, outs]
    exact h

theorem runQ_append (q : ℕ) (V W : List ℕ) : runQ q (V ++ W) = runQ (runQ q V) W := by
  induction V generalizing q with
  | nil => rfl
  | cons e V ih => exact ih (nx e q)

theorem end33 (q : ℕ) : runQ q [3, 3] = 1 ∨ runQ q [3, 3] = 2 := by
  rcases q with _ | _ | _ | _ | q
  · right; rfl
  · left; rfl
  · left; rfl
  · left; rfl
  · left; rfl

theorem end32 (q : ℕ) : runQ q [3, 2] = 3 ∨ runQ q [3, 2] = 4 := by
  rcases q with _ | _ | _ | _ | q
  · right; rfl
  · left; rfl
  · left; rfl
  · left; rfl
  · left; rfl

theorem outl_pos (q : ℕ) : 0 < outl q := by
  rcases q with _ | _ | _ | _ | q
  · show 0 < 2; decide
  · show 0 < 3; decide
  · show 0 < 1; decide
  · show 0 < 4; decide
  · show 0 < 2; decide

theorem good_nil : Good [] := by
  intro a h
  simp at h

theorem good_cons {e : ℕ} {w : List ℕ} (he : 0 < e) (hw : Good w) : Good (e :: w) := by
  intro a ha
  rcases List.mem_cons.mp ha with rfl | ha
  · exact he
  · exact hw a ha

theorem good_append {u w : List ℕ} (hu : Good u) (hw : Good w) : Good (u ++ w) := by
  intro a ha
  rcases List.mem_append.mp ha with ha | ha
  · exact hu a ha
  · exact hw a ha

theorem good_outs (q : ℕ) (V : List ℕ) : Good (outs q V) := by
  induction V generalizing q with
  | nil => exact good_nil
  | cons e V ih => exact good_cons (outl_pos q) (ih (nx e q))

theorem good_rep (n : ℕ) : Good (List.replicate n 1) := by
  intro a ha
  rw [List.eq_of_mem_replicate ha]
  exact one_pos

theorem good_of_list (l : List ℕ) (h : ∀ e ∈ l, 0 < e) : Good l := h

/-- The exit from a state `M1` or `M2` through `1112`. -/
theorem exitM (q : ℕ) (h : q = 1 ∨ q = 2) :
    ∃ w, Good w ∧ w ≠ [] ∧ Edge (st q) H [1, 1, 1, 2] w := by
  rcases h with rfl | rfl
  · exact ⟨_, good_of_list _ (by decide), by simp, e_M1_exit⟩
  · exact ⟨_, good_of_list _ (by decide), by simp, e_M2_exit⟩

/-- The entry into the run of ones from `N1` or `N2`. -/
theorem enterZ (q : ℕ) (h : q = 3 ∨ q = 4) :
    ∃ w, Good w ∧ w ≠ [] ∧ Edge (st q) Z [1] w := by
  rcases h with rfl | rfl
  · exact ⟨_, good_of_list _ (by decide), by simp, e_N1_1⟩
  · exact ⟨_, good_of_list _ (by decide), by simp, e_N2_1⟩

theorem loopZ (n : ℕ) : Edge Z Z (List.replicate n 1) (List.replicate n 1) := by
  induction n with
  | zero => exact Edge.nil _
  | succ n ih =>
    have h := Edge.trans e_Z1 ih
    simp only [List.singleton_append] at h
    simp only [List.replicate_succ]
    exact h

/-- The `H`-edge of a word `3 W ⋯`: the output begins `1 2 f`. -/
theorem head_shape (W : List ℕ) (hW : TwoThree W) (hne : W ≠ []) (T : State) (rest out : List ℕ)
    (k : Edge (st (runQ 0 W)) T rest out) (hk : out ≠ []) (gk : Good out) :
    ∃ w, Good w ∧ w ≠ [] ∧ Edge H T (3 :: (W ++ rest)) (1 :: 2 :: w) := by
  obtain ⟨e, W', rfl⟩ := List.exists_cons_of_ne_nil hne
  have p := path (e :: W') hW 0
  have h := Edge.trans e_H3 (Edge.trans p k)
  simp only [outs, List.cons_append] at h
  exact ⟨outs (nx e 0) W' ++ out, good_append (good_outs _ _) gk, by simp [hk], h⟩

theorem long33 (V : List ℕ) (hV : TwoThree V) :
    ∃ w, Good w ∧ w ≠ [] ∧ Edge H H (3 :: (V ++ [3, 3, 1, 1, 1, 2])) (1 :: 2 :: w) := by
  have hW : TwoThree (V ++ [3, 3]) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hV a ha
    · simp at ha; omega
  obtain ⟨w, gw, nw, k⟩ := exitM (runQ 0 (V ++ [3, 3]))
    (by rw [runQ_append]; exact end33 _)
  obtain ⟨w', gw', nw', e⟩ := head_shape (V ++ [3, 3]) hW (by simp) H [1, 1, 1, 2] w k nw gw
  exact ⟨w', gw', nw', e.cast (by simp)⟩

theorem long32 (V : List ℕ) (hV : TwoThree V) (n : ℕ) (pick : Bool) :
    ∃ w, Good w ∧ w ≠ [] ∧ Edge H H
      (3 :: (V ++ [3, 2, 1] ++ List.replicate n 1 ++
        cond pick [1, 2, 4, 5, 1, 1, 1, 1, 2] [1, 2, 5, 4, 2, 1, 1, 1, 2]))
      (1 :: 2 :: w) := by
  have hW : TwoThree (V ++ [3, 2]) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hV a ha
    · simp at ha; omega
  have hN : runQ 0 (V ++ [3, 2]) = 3 ∨ runQ 0 (V ++ [3, 2]) = 4 := by
    rw [runQ_append]; exact end32 _
  obtain ⟨w1, g1, n1, k1⟩ := enterZ _ hN
  have kz := Edge.trans k1 (loopZ n)
  -- the exit from the run of ones to `M2` or `M1`, then `1112`
  have tail : ∃ w2, Good w2 ∧ Edge Z H
      (cond pick [1, 2, 4, 5, 1] [1, 2, 5, 4, 2] ++ [1, 1, 1, 2]) w2 := by
    cases pick
    · obtain ⟨w, gw, -, k⟩ := exitM 1 (Or.inl rfl)
      have h := Edge.trans e_Z_b k
      exact ⟨_, good_append (good_of_list _ (by decide)) gw, h⟩
    · obtain ⟨w, gw, -, k⟩ := exitM 2 (Or.inr rfl)
      have h := Edge.trans e_Z_a k
      exact ⟨_, good_append (good_of_list _ (by decide)) gw, h⟩
  obtain ⟨w2, g2, k2⟩ := tail
  have k := Edge.trans kz k2
  obtain ⟨w, gw, nw, e⟩ := head_shape (V ++ [3, 2]) hW (by simp) H _ _ k
    (by simp [n1]) (good_append (good_append g1 (good_rep n)) g2)
  exact ⟨w, gw, nw, e.cast (by cases pick <;> simp)⟩

/-- The blocks that return to an ordinary cut: super-blocks of `OddTranslation` (including `12`)
and the two long families. `n` stands for `b - 2`. -/
def Kind (u : List ℕ) : Prop :=
  (∃ js, u = sup js) ∨
  (∃ V, TwoThree V ∧ u = 3 :: (V ++ [3, 3, 1, 1, 1, 2])) ∨
  (∃ V n pick, TwoThree V ∧ u = 3 :: (V ++ [3, 2, 1] ++ List.replicate n 1 ++
      cond pick [1, 2, 4, 5, 1, 1, 1, 1, 2] [1, 2, 5, 4, 2, 1, 1, 1, 2]))

/-- Every block of `Kind`, read from `H`, with an output beginning `1 2` unless it is `12`. -/
theorem kind_edge {u : List ℕ} (hk : Kind u) :
    (u = [1, 2]) ∨ ∃ w, Good w ∧ w ≠ [] ∧ Edge H H u (1 :: 2 :: w) := by
  rcases hk with ⟨js, rfl⟩ | ⟨V, hV, rfl⟩ | ⟨V, n, pick, hV, rfl⟩
  · cases js with
    | nil => left; rfl
    | cons j js =>
      right
      have c : Check H H (sup (j :: js)) (out (j :: js)) := OddTranslation.check (j :: js)
      have g : Good (out (j :: js)) := OddTranslation.good (j :: js)
      have g' : Good (1 :: 2 :: (List.replicate j 2 ++ [1] ++ taus js ++ [3])) := g
      refine ⟨List.replicate j 2 ++ [1] ++ taus js ++ [3],
        fun a ha => g' a (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ha)), by simp,
        check_iff.mp c⟩
  · right; exact long33 V hV
  · right; exact long32 V hV n pick

theorem kind_ne {u : List ℕ} (hk : Kind u) : u ≠ [] := by
  rcases hk with ⟨js, rfl⟩ | ⟨V, hV, rfl⟩ | ⟨V, n, pick, hV, rfl⟩
  · simp [sup]
  · simp
  · simp

theorem pairH {u : List ℕ} (hk : Kind u) (r : RunsWord u x y) : Pair H H x y := by
  rcases kind_edge hk with rfl | ⟨w, gw, -, e⟩
  · exact ⟨[1, 2], [2, 1], by simp, by simp, r, good_of_list _ (by decide), check_iff.mpr e_H12⟩
  · exact ⟨u, 1 :: 2 :: w, kind_ne hk, by simp, r,
      good_cons one_pos (good_cons two_pos gw), check_iff.mpr e⟩

theorem pairA {u : List ℕ} (hk : Kind u) (r : RunsWord u x y) : Pair A H x y := by
  rcases kind_edge hk with rfl | ⟨w, gw, nw, e⟩
  · exact ⟨[1, 2], [1, 3], by simp, by simp, r, good_of_list _ (by decide), check_iff.mpr e_A12⟩
  · obtain ⟨f, ρ, rfl⟩ := List.exists_cons_of_ne_nil nw
    have hf : 0 < f := gw f (List.mem_cons_self ..)
    have gρ : Good ρ := fun a ha => gw a (List.mem_cons_of_mem _ ha)
    exact ⟨u, 1 :: 1 :: (f + 2) :: ρ, kind_ne hk, by simp, r,
      good_cons one_pos (good_cons one_pos (good_cons (by omega) gρ)), check_iff.mpr (repl e)⟩

theorem pair122H (r : RunsWord [1, 2, 2] x y) : Pair H A x y :=
  ⟨_, [2, 1, 1], by simp, by simp, r, good_of_list _ (by decide), check_iff.mpr e_H122⟩

theorem pair122A (r : RunsWord [1, 2, 2] x y) : Pair A A x y :=
  ⟨_, [1, 3, 1], by simp, by simp, r, good_of_list _ (by decide), check_iff.mpr e_A122⟩

theorem seven12 {w : List ℕ} (h : RunsWord (1 :: 2 :: w) x y) : 7 ≤ x := by
  obtain ⟨-, hx, t, ht, -, h2, u, hu, hw⟩ := h
  have := hw.start
  norm_num at ht hu
  omega

theorem seven3 {w : List ℕ} (h : RunsWord (3 :: w) x y) : 7 ≤ x := by
  obtain ⟨-, hx, t, ht, hw⟩ := h
  have := hw.start
  norm_num at ht
  omega

theorem kind_seven {u : List ℕ} (hk : Kind u) (r : RunsWord u x y) : 7 ≤ x := by
  rcases hk with ⟨js, rfl⟩ | ⟨V, hV, rfl⟩ | ⟨V, n, pick, hV, rfl⟩
  · cases js with
    | nil =>
      have r' : RunsWord [1, 2] x y := r
      exact seven12 r'
    | cons j js =>
      have r' : RunsWord (3 :: (List.replicate j 2 ++ [1] ++ blocks js ++ [1, 2])) x y := r
      exact seven3 r'
  · exact seven3 r
  · exact seven3 r

/-- One block: `122`, or a block returning to an ordinary cut. -/
def Hop (x y : ℕ) : Prop := RunsWord [1, 2, 2] x y ∨ ∃ u, Kind u ∧ RunsWord u x y

/-- An infinite itinerary cut into blocks. -/
def Walk (m : ℕ) : Prop := ∃ X : ℕ → ℕ, X 0 = m ∧ ∀ i, Hop (X i) (X (i + 1))

open Classical in
/-- The state at the `i`-th cut: `A` right after a block `122`, otherwise `H`. -/
noncomputable def lab (X : ℕ → ℕ) : ℕ → State
  | 0 => H
  | i + 1 => if RunsWord [1, 2, 2] (X i) (X (i + 1)) then A else H

open Classical in
/-- The companion value at the `i`-th cut. -/
noncomputable def twin (X : ℕ → ℕ) : ℕ → ℕ
  | 0 => X 0 - 2
  | i + 1 => if RunsWord [1, 2, 2] (X i) (X (i + 1)) then 2 * X (i + 1) - 3 else X (i + 1) - 2

theorem hop_seven (h : Hop x y) : 7 ≤ x := by
  rcases h with h | ⟨u, hk, r⟩
  · exact seven12 h
  · exact kind_seven hk r

theorem hop_odd (h : Hop x y) : x % 2 = 1 := by
  rcases h with h | ⟨u, hk, r⟩
  · exact h.start
  · exact r.start

theorem lab_cases (X : ℕ → ℕ) (i : ℕ) :
    (lab X i = H ∧ twin X i = X i - 2) ∨ (lab X i = A ∧ twin X i = 2 * X i - 3) := by
  cases i with
  | zero => left; exact ⟨rfl, rfl⟩
  | succ i =>
    by_cases c : RunsWord [1, 2, 2] (X i) (X (i + 1))
    · right
      exact ⟨by simp only [lab, c, ↓reduceIte], by simp only [twin, c, ↓reduceIte]⟩
    · left
      exact ⟨by simp only [lab, c, ↓reduceIte], by simp only [twin, c, ↓reduceIte]⟩

/-- The companion `m - 2` tracks every walk. -/
theorem explicit_block (g : Walk m) :
    0 < m-2 ∧ m-2 < m ∧ ¬ OddBlockDescent.Reaches (m-2) 1 ∧
    (OddBlockDescent.HasBound m ↔ OddBlockDescent.HasBound (m-2)) := by
  obtain ⟨X, rfl, h⟩ := g
  have big : ∀ i, 7 ≤ X i := fun i => hop_seven (h i)
  have odd : ∀ i, X i % 2 = 1 := fun i => hop_odd (h i)
  refine ⟨by have := big 0; omega, by have := big 0; omega, ?_⟩
  refine propagate (X := X) (Y := twin X) (s := lab X) (K := 3) ⟨0, rfl⟩ ⟨0, rfl⟩
    ?_ ?_ ?_ ?_ ?_
  · intro i
    rcases lab_cases X i with ⟨e, -⟩ | ⟨e, -⟩ <;> rw [e]
    · show 1 ≤ 3 ∧ 0 ≤ 3 ∧ 2 ≤ 3 ∧ 1 ≤ 3; omega
    · show 2 ≤ 3 ∧ 0 ≤ 3 ∧ 3 ≤ 3 ∧ 1 ≤ 3; omega
  · intro i
    have := big i
    rcases lab_cases X i with ⟨e, t⟩ | ⟨e, t⟩ <;> rw [e, t]
    · show 1 * (X i - 2) + 2 = 1 * X i + 0; omega
    · show 1 * (2 * X i - 3) + 3 = 2 * X i + 0; omega
  · intro i
    have := big i
    have := odd i
    rcases lab_cases X i with ⟨-, t⟩ | ⟨-, t⟩ <;> rw [t] <;> omega
  · intro i
    have := big i
    rcases lab_cases X i with ⟨-, t⟩ | ⟨-, t⟩ <;> rw [t] <;> omega
  · intro i
    by_cases c : RunsWord [1, 2, 2] (X i) (X (i + 1))
    · have e : lab X (i + 1) = A := by simp only [lab, c, ↓reduceIte]
      rw [e]
      rcases lab_cases X i with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e']
      · exact pair122H c
      · exact pair122A c
    · have e : lab X (i + 1) = H := by simp only [lab, c, ↓reduceIte]
      rw [e]
      rcases h i with h' | ⟨u, hk, r⟩
      · exact absurd h' c
      · rcases lab_cases X i with ⟨e', -⟩ | ⟨e', -⟩ <;> rw [e']
        · exact pairH hk r
        · exact pairA hk r

theorem descent (g : Walk m) : Descent m := ⟨m-2, explicit_block g⟩

theorem must_exit_divergent (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z)
    (bad : ¬ OddBlockDescent.HasBound m) : ¬ Walk m := by
  intro g
  obtain ⟨z, q, t, _, r⟩ := descent g
  exact bad (r.mpr (below z q t))

theorem must_exit_cycle
    (below : ∀ z, 0 < z → z < m → OddBlockDescent.HasBound z → OddBlockDescent.Reaches z 1)
    (b : OddBlockDescent.HasBound m) : ¬ Walk m := by
  intro g
  obtain ⟨z, q, t, f, r⟩ := descent g
  exact f (below z q t (r.mp b))

end CollatzConjecture.OddCompanionGraph
