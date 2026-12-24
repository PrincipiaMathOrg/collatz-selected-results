import SelectedResults.Proofs.MovingPieces.DenominatorBound

/-! The unbounded three-valley construction of Paper 04, Section 4. -/
namespace CollatzConjecture.ValleyOptimization.Manuscript

def Primitive (w : Word) : Prop :=
  ∀ u : List Bool, ∀ m : ℕ, 2 ≤ m → bits w ≠ (List.replicate m u).flatten

private def rises (p : Bool) : List Bool → ℕ
  | [] => 0
  | b::l => (if !p && b then 1 else 0) + rises b l

private theorem append_rises (p : Bool) (u v : List Bool) :
    rises p (u++v) = rises p u + rises (u.getLast?.getD p) v := by
  induction u generalizing p with
  | nil => simp [rises]
  | cons b u ih =>
    rw [List.cons_append,rises,rises,ih]
    cases u <;> simp [add_assoc,List.getLast?_eq_some_getLast]

private theorem same (p : Bool) (n : ℕ) : rises p (List.replicate n p) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => cases p <;> simp [List.replicate_succ, rises, ih]

private theorem count (w : Word) (hw : Valid w) :
    rises false (bits w) = w.length ∧ (bits w).length = S w ∧
    (w ≠ [] → (bits w).getLast? = some false) := by
  induction w with
  | nil => simp [bits,rises,S]
  | cons p w ih =>
    obtain ⟨a,b⟩ := p
    have hv := hw (a,b) (by simp)
    obtain ⟨r,len,last⟩ := ih (fun x h => hw x (List.mem_cons_of_mem _ h))
    cases a with
    | zero => simp at hv
    | succ a =>
      cases b with
      | zero => simp at hv
      | succ b =>
        rw [bits,append_rises,append_rises]
        have start : rises false (List.replicate (a+1) true) = 1 := by
          rw [List.replicate_succ,rises,same];rfl
        have zeros : rises true (List.replicate (b+1) false) = 0 := by
          rw [List.replicate_succ,rises,same];rfl
        have ends (n : ℕ) (x : Bool) : (List.replicate (n+1) x).getLast? = some x := by
          rw [List.replicate_succ'];simp
        simp only [S,ends,Option.getD_some,start,zeros,r,len,List.length_append,
          List.length_replicate,List.length_cons,List.getLast?_append]
        refine ⟨by omega,by omega,fun _ => ?_⟩
        by_cases e : w = []
        · simp [e,bits]
        · simp [last e]

/-- A perfect power ending in zero repeats its rises just as often as its bits. -/
private theorem power_counts (u : List Bool) (last : u.getLast? = some false) (m : ℕ) :
    rises false (List.replicate m u).flatten = m * rises false u ∧
      (List.replicate m u).flatten.length = m * u.length := by
  induction m with
  | zero => simp [rises]
  | succ m ih =>
    rw [List.replicate_succ,List.flatten_cons,append_rises,List.length_append]
    simp [last,ih.1,ih.2,add_mul,add_comm]

/-- It suffices to take n congruent to one modulo three. -/
theorem primitive_of_counts (w : Word) (hv : Valid w) (len : w.length = 3)
    (hn : S w % 3 ≠ 0) : Primitive w := by
  obtain ⟨r,l,z⟩ := count w hv
  have last := z (by intro e; simp [e] at len)
  intro u m hm e
  rw [e, List.getLast?_flatten_replicate (by omega : m ≠ 0)] at last
  obtain ⟨h1,h2⟩ := power_counts u last m
  rw [e,h1,len] at r
  rw [e,h2] at l
  have dvd : m ∣ 3 := ⟨_,r.symm⟩
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp dvd with h|h
  · omega
  · subst m; exact hn (Nat.dvd_iff_mod_eq_zero.mp ⟨_,l.symm⟩)

/-- UVVU written as three runs of ones followed by zeros. -/
def three (n : ℕ) : Word := [(3*n,4*n),(3*n,2*n),(6*n,2*n)]

private theorem counts (n : ℕ) : K (three n) = 12*n ∧ S (three n) = 20*n := by
  simp only [three,K,S]
  omega

private theorem factor (a b : ℕ) :
    2^(a+b)+3^a ∣ P [(a,b+b),(a,b),(a+a,b)] := by
  let X := (2:ℕ)^a*2^b
  let Y := (3:ℕ)^a
  refine ⟨(Y-2^a)*(Y^2 + X*(2^b-1)*Y + X^2),?_⟩
  have h : (2:ℕ)^a ≤ 3^a := Nat.pow_le_pow_left (by decide) _
  have hh : (2:ℕ)^a * 2^a ≤ 3^a * 3^a := Nat.mul_le_mul h h
  have hb : 1 ≤ (2:ℕ)^b := Nat.one_le_pow _ 2 (by decide)
  simp only [X,Y,P,K,pow_add,pow_zero,mul_zero,add_zero]
  zify [h,hh,hb]
  ring

theorem construction (N : ℕ) :
    ∃ w : Word, Valid w ∧ Primitive w ∧ w.length = 3 ∧ N < S w ∧
      K w < S w ∧ S w < 2*K w ∧ Contracts w ∧ 4 ∣ S w ∧ 2^(S w/4) < G w := by
  let n := 3*N+1
  have hn : 0 < n := by dsimp [n];omega
  have hv : Valid (three n) := by
    intro p hp
    simp only [three,List.mem_cons,List.not_mem_nil,or_false] at hp
    rcases hp with rfl|rfl|rfl <;> dsimp <;> omega
  obtain ⟨k,s⟩ := counts n
  have hp := primitive_of_counts _ hv rfl (by rw [s];dsimp [n];omega)
  let X := (2:ℕ)^(5*n)
  let Y := (3:ℕ)^(3*n)
  have lt : Y < X := by
    dsimp [Y,X]
    rw [pow_mul,pow_mul]
    exact Nat.pow_lt_pow_left (by decide) hn.ne'
  have hX : (2:ℕ)^S (three n) = X^4 := by
    dsimp [X]; rw [← pow_mul,s]; congr 1;omega
  have hY : (3:ℕ)^K (three n) = Y^4 := by
    dsimp [Y]; rw [← pow_mul,k]; congr 1;omega
  refine ⟨three n,hv,hp,rfl,by dsimp [n] at *;omega,by omega,by omega,?_,by omega,?_⟩
  · unfold Contracts
    rw [hX,hY]
    exact Nat.pow_lt_pow_left lt (by decide)
  have hd : X+Y ∣ D (three n) := by
    unfold D
    rw [hX,hY]
    refine ⟨(X-Y)*(X^2+Y^2),?_⟩
    have hle := Nat.pow_le_pow_left lt.le 4
    zify [hle,lt.le]
    ring
  have hf : X+Y ∣ P (three n) := by
    have f := factor (3*n) (2*n)
    rw [show 3*n+2*n=5*n by omega,show 2*n+2*n=4*n by omega,
      show 3*n+3*n=6*n by omega] at f
    exact f
  have pos : 0 < G (three n) := Nat.gcd_pos_of_pos_left _
    (by unfold D;rw [hX,hY];exact Nat.sub_pos_of_lt (Nat.pow_lt_pow_left lt (by decide)))
  have hle := Nat.le_of_dvd pos (Nat.dvd_gcd hd hf)
  rw [show S (three n)/4=5*n by omega]
  exact lt_of_lt_of_le (Nat.lt_add_of_pos_right (show 0 < Y by unfold Y;positivity)) hle

end CollatzConjecture.ValleyOptimization.Manuscript
