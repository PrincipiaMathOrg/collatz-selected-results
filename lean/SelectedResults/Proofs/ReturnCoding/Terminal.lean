import SelectedResults.Proofs.ReturnCoding.Reducible.ReductionChain

/-! Paper 08, Section 1. A constant list of return counts makes the
original parity word a proper power, even after earlier substitutions. -/
namespace SelectedResults.ReturnCoding
open CollatzConjecture CollatzConjecture.ReturnIncidence
  CollatzConjecture.ReturnIncidenceSize CollatzConjecture.ReturnIncidenceHeights
  CollatzConjecture.ReturnIncidenceEightRChain

variable {x S : ℕ}

/-- Starting at any occurrence of A, record the number of other letters
between successive occurrences, including the last gap back to the start. -/
def CircularGaps (c : List Bool) (A : Bool) (ns : List ℕ) : Prop :=
  ∃ l r, c = l ++ r ∧ r ++ l = ns.flatMap fun n => A :: List.replicate n (!A)

/-- A choice succeeds precisely when it gives two distinct counts. -/
def Maximal (c : List Bool) : Prop :=
  ∀ A ns, CircularGaps c A ns → ns.toFinset.card ≠ 2

private theorem parse (A : Bool) (l : List Bool) :
    ∃ ns : List ℕ, A :: l = ns.flatMap fun n => A :: List.replicate n (!A) := by
  induction l with
  | nil => exact ⟨[0],rfl⟩
  | cons b l ih =>
    obtain ⟨ns,h⟩ := ih
    by_cases e : b = A
    · subst b
      exact ⟨0::ns,congrArg (List.cons A) h⟩
    · have hb : b = !A := by cases b <;> cases A <;> simp_all
      cases ns with
      | nil => simp at h
      | cons n ns =>
        refine ⟨(n+1)::ns,?_⟩
        simp only [List.flatMap_cons,List.cons_append,List.cons.injEq] at h
        rw [hb,h.2,List.flatMap_cons,List.replicate_succ]
        rfl

private theorem reread (cyc : shortcutStep^[S] x = x) {p : ℕ} {W : List Bool}
    (len : W.length = S) (h : Reads (bit x) p W) :
    ReadsAt (shortcutStep^[p] x) W ∧ shortcutStep^[W.length] (shortcutStep^[p] x) =
      shortcutStep^[p] x := by
  constructor
  · intro i hi
    rw [bit_iter,add_comm]
    exact reads_get _ _ _ h i hi
  · rw [len,← Function.iterate_add_apply,add_comm,Function.iterate_add_apply,cyc]

private theorem no_power (pos : 0 < S) (cyc : shortcutStep^[S] x = x)
    (least : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    {p m : ℕ} {u : Bool → List Bool} {b : Bool}
    (good : Good (bit x) S (List.replicate m b) u p) (hm : 2 ≤ m) : False := by
  have len := good.2
  rw [rep_fm_len] at len
  have hl : 0 < (u b).length := by
    by_contra! h
    rw [show (u b).length = 0 by omega,mul_zero] at len
    omega
  have lt : (u b).length < S := by nlinarith
  have shifted : Good (bit x) S (List.replicate m b) u (p+(u b).length) := by
    cases m with
    | zero => omega
    | succ m =>
      rw [List.replicate_succ] at good
      rw [List.replicate_succ']
      exact good_rotate _ S (bit_periodic cyc) good
  obtain ⟨h₁,e₁⟩ := reread cyc good.2 good.1
  obtain ⟨h₂,e₂⟩ := reread cyc shifted.2 shifted.1
  have diff := block_diff _ _ _ h₂ h₁
  rw [e₂,e₁,good.2] at diff
  have ne : (shortcutStep^[p+(u b).length] x : ℤ) - (shortcutStep^[p] x:ℤ) ≠ 0 :=
    sub_ne_zero.mpr (by exact_mod_cast prim_shift pos cyc least hl lt)
  have eq := mul_right_cancel₀ ne diff
  have cop := cycle_coprime_two (K:=((List.replicate m b).flatMap u).count true) pos
  rw [eq,sub_self] at cop
  norm_num at cop

private theorem rotate_good (cyc : shortcutStep^[S] x = x)
    {l r : List Bool} {p : ℕ} {u : Bool → List Bool} (h : Good (bit x) S (l++r) u p) :
    ∃ q, Good (bit x) S (r++l) u q := by
  obtain ⟨read,len⟩ := h
  rw [List.flatMap_append,reads_append] at read
  rw [List.flatMap_append,List.length_append] at len
  refine ⟨p+(l.flatMap u).length,?_,?_⟩
  · rw [List.flatMap_append,reads_append,add_assoc,len]
    exact ⟨read.2,reads_shift _ S (bit_periodic cyc) _ _ read.1⟩
  · rw [List.flatMap_append,List.length_append,add_comm,len]

private theorem count_gaps (A : Bool) (ns : List ℕ) :
    (ns.flatMap fun n => A :: List.replicate n (!A)).count A = ns.length := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    simp [List.count_replicate,ih,add_comm]

theorem terminal_counts (pos : 0 < S) (cyc : shortcutStep^[S] x = x)
    (least : ∀ s, 0 < s → s < S → shortcutStep^[s] x ≠ x)
    {fin : List Bool} {uf : Bool → List Bool} {p : ℕ} (hg : Good (bit x) S fin uf p)
    (nonsingle : ∀ b, fin.count b ≠ 1) (maximal : Maximal fin) (A : Bool) :
    (∃ ns, CircularGaps fin A ns) ∧ ∀ ns, CircularGaps fin A ns → 3 ≤ ns.toFinset.card := by
  have ne : fin ≠ [] := by
    intro e
    have h := hg.2
    simp [e] at h
    omega
  have mem : A ∈ fin := by
    by_contra missing
    have h : fin = List.replicate fin.length (!A) := by
      apply List.eq_replicate_of_mem
      intro b hb
      have : b ≠ A := fun e => missing (e ▸ hb)
      cases b <;> cases A <;> simp_all
    have cnt := nonsingle (!A)
    rw [h,List.count_replicate_self] at cnt
    have := List.length_pos_iff.mpr ne
    rw [h] at hg
    exact no_power pos cyc least hg (by omega)
  have many : 2 ≤ fin.count A := by
    have := List.count_pos_iff.mpr mem
    have := nonsingle A
    omega
  constructor
  · obtain ⟨l,r,e⟩ := List.append_of_mem mem
    obtain ⟨ns,h⟩ := parse A (r++l)
    exact ⟨ns,l,A::r,e,h⟩
  intro ns gaps
  by_contra! less
  have one : ns.toFinset.card ≤ 1 := by have := maximal A ns gaps;omega
  obtain ⟨l,r,e,eq⟩ := gaps
  have size : 2 ≤ ns.length := by
    rw [e,List.count_append,add_comm,← List.count_append,eq,count_gaps] at many
    exact many
  obtain ⟨n,hn⟩ := List.exists_mem_of_ne_nil ns (show ns ≠ [] by intro h;simp [h] at size)
  have same := List.eq_replicate_of_mem (l:=ns) (a:=n) fun m hm =>
    Finset.card_le_one.mp one m (List.mem_toFinset.mpr hm) n (List.mem_toFinset.mpr hn)
  rw [e] at hg
  obtain ⟨q,hq⟩ := rotate_good cyc hg
  rw [eq,same] at hq
  let u := fun _ : Bool => (A :: List.replicate n (!A)).flatMap uf
  have rep : ∀ k : ℕ, ((List.replicate k n).flatMap
      fun m => A :: List.replicate m (!A)).flatMap uf = (List.replicate k false).flatMap u := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,List.flatMap_append,
          List.flatMap_cons,ih]
      rfl
  unfold Good at hq
  rw [rep] at hq
  exact no_power pos cyc least hq size

end SelectedResults.ReturnCoding
