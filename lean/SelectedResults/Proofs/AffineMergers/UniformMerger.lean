import SelectedResults.Proofs.AffineMergers.MergerLength
import SelectedResults.Proofs.Shared.Shortcut

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.DeterministicAffineMerger`
-/

namespace CollatzConjecture.DeterministicAffineMerger
open AffineMergerLength

theorem T_of_even {x : ℤ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [ite_eq_left (even_of_mod h)]

theorem T_of_odd {x : ℤ} (h : x % 2 = 1) : T x = (3*x+1)/2 := by
  unfold T; rw [ite_eq_right (not_even_of_mod h)]

theorem T_natCast (n : ℕ) : T (n : ℤ) = ((shortcutStep n : ℕ) : ℤ) := by
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    have he : Even n := Nat.even_iff.mpr h
    rw [T_of_even hz, shortcutStep, ite_eq_left he]
    omega
  · have hz : (n : ℤ) % 2 = 1 := by omega
    have he : ¬Even n := by rw [Nat.even_iff]; exact h
    rw [T_of_odd hz, shortcutStep, ite_eq_right he]
    omega

theorem T_iter_natCast : ∀ (t n : ℕ), T^[t] (n : ℤ) = ((shortcutStep^[t] n : ℕ) : ℤ)
  | 0, _ => rfl
  | t+1, n => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_natCast, T_iter_natCast t]

theorem sound_halve (k : ℕ) {x c : ℤ} (hc : c % 2 = 0) (hx : x % 2 = 0) :
    T (3^k*x + c) = 3^k * T x + c/2 := by
  obtain ⟨v, rfl⟩ : ∃ v, x = 2*v := ⟨x/2, by omega⟩
  rw [T_of_even hx, show (3:ℤ)^k*(2*v) = 2*(3^k*v) by ring,
    T_of_even (x := 2*(3^k*v)+c) (by omega), show (2*v)/2 = v by omega]
  omega

theorem sound_odd (k : ℕ) {x c : ℤ} (hc : c % 2 = 0) (hx : x % 2 = 1) :
    T (3^k*x + c) = 3^k * T x + (3*c+1-3^k)/2 := by
  obtain ⟨v, rfl⟩ : ∃ v, x = 2*v+1 := ⟨x/2, by omega⟩
  have hP := three_pow_mod_two k
  rw [T_of_odd hx, show (3:ℤ)^k*(2*v+1) = 2*(3^k*v) + 3^k by ring,
    T_of_odd (x := 2*(3^k*v)+3^k+c) (by omega), show (3*(2*v+1)+1)/2 = 3*v+2 by omega,
    show (3:ℤ)^k*(3*v+2) = 3*(3^k*v) + 2*3^k by ring]
  omega

theorem sound_raise (k : ℕ) {x c : ℤ} (hc : c % 2 = 1) (hx : x % 2 = 0) :
    T (3^k*x + c) = 3^(k+1) * T x + (3*c+1)/2 := by
  obtain ⟨v, rfl⟩ : ∃ v, x = 2*v := ⟨x/2, by omega⟩
  rw [T_of_even hx, show (3:ℤ)^k*(2*v) = 2*(3^k*v) by ring,
    T_of_odd (x := 2*(3^k*v)+c) (by omega), show (2*v)/2 = v by omega,
    show (3:ℤ)^(k+1)*v = 3*(3^k*v) by ring]
  omega

theorem sound_lower (k : ℕ) {x c : ℤ} (hc : c % 2 = 1) (hx : x % 2 = 1) :
    T (3^(k+1)*x + c) = 3^k * T x + (c - 3^k)/2 := by
  obtain ⟨v, rfl⟩ : ∃ v, x = 2*v+1 := ⟨x/2, by omega⟩
  have hP := three_pow_mod_two k
  rw [T_of_odd hx, show (3:ℤ)^(k+1)*(2*v+1) = 2*(3*(3^k*v)) + 3*3^k by ring,
    T_of_even (x := 2*(3*(3^k*v)) + 3*3^k + c) (by omega),
    show (3*(2*v+1)+1)/2 = 3*v+2 by omega, show (3:ℤ)^k*(3*v+2) = 3*(3^k*v) + 2*3^k by ring]
  omega

/-- Each `Step` is one simultaneous shortcut step on a whole parity class of the base arm. -/
theorem step_phys {a b : ℕ × ℤ} (h : Step a b) :
    ∃ ε : ℤ, (ε = 0 ∨ ε = 1) ∧
      ∀ x : ℤ, x % 2 = ε → T (3^a.1*x + a.2) = 3^b.1 * T x + b.2 := by
  cases h with
  | halve hc => exact ⟨0, Or.inl rfl, fun x hx => sound_halve _ (Int.even_iff.mp hc) hx⟩
  | oddStep hc => exact ⟨1, Or.inr rfl, fun x hx => sound_odd _ (Int.even_iff.mp hc) hx⟩
  | raise hc => exact ⟨0, Or.inl rfl, fun x hx => sound_raise _ (Int.odd_iff.mp hc) hx⟩
  | lower hc => exact ⟨1, Or.inr rfl, fun x hx => sound_lower _ (Int.odd_iff.mp hc) hx⟩

theorem lift_class (s : ℕ) (r' ε : ℤ) (hε : ε = 0 ∨ ε = 1) :
    ∃ r : ℤ, ∀ q : ℤ, (r + 2^(s+1)*q) % 2 = ε ∧ ∃ q' : ℤ, T (r + 2^(s+1)*q) = r' + 2^s*q' := by
  rcases hε with rfl | rfl
  · refine ⟨2*r', fun q => ?_⟩
    rw [show (2:ℤ)^(s+1)*q = 2*(2^s*q) by ring]
    refine ⟨by omega, q, ?_⟩
    rw [T_of_even (x := 2*r' + 2*(2^s*q)) (by omega)]
    omega
  · obtain ⟨u, v, huv⟩ : IsCoprime (3:ℤ) (2^s) := IsCoprime.pow_right ⟨1, -1, by norm_num⟩
    refine ⟨2*(u*(r'-2))+1, fun q => ?_⟩
    have key : 3*(u*(r'-2)) = r' - 2 - 2^s*(v*(r'-2)) := by linear_combination (r'-2)*huv
    rw [show (2:ℤ)^(s+1)*q = 2*(2^s*q) by ring]
    refine ⟨by omega, 3*q - v*(r'-2), ?_⟩
    rw [T_of_odd (x := 2*(u*(r'-2))+1+2*(2^s*q)) (by omega),
      show (2:ℤ)^s*(3*q - v*(r'-2)) = 3*(2^s*q) - 2^s*(v*(r'-2)) by ring]
    omega

theorem lift_aux {s : ℕ} {a d : ℕ × ℤ} (h : Steps s a d) (hd : d = (0, 0)) :
    ∃ r : ℤ, ∀ q : ℤ, T^[s] (3^a.1*(r + 2^s*q) + a.2) = T^[s] (r + 2^s*q) := by
  induction h with
  | refl a =>
    subst hd
    exact ⟨0, fun q => by simp⟩
  | @cons s a b d hstep _ ih =>
    obtain ⟨r', hr'⟩ := ih hd
    obtain ⟨ε, hε, hT⟩ := step_phys hstep
    obtain ⟨r, hr⟩ := lift_class s r' ε hε
    refine ⟨r, fun q => ?_⟩
    obtain ⟨hpar, q', hq'⟩ := hr q
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, hT _ hpar, hq', hr' q']
  | @swapCons s c d _ ih =>
    obtain ⟨r', hr'⟩ := ih hd
    refine ⟨r' - c, fun q => ?_⟩
    have h1 := hr' q
    dsimp only at h1 ⊢
    simp only [pow_zero, one_mul] at h1 ⊢
    rw [show r' - c + 2^s*q + c = r' + 2^s*q by ring, show r' - c + 2^s*q = r' + 2^s*q + -c by ring]
    exact h1.symm

/-- Any merger word, of any shape, persists on its whole dyadic class. -/
theorem lift {s k : ℕ} {c : ℤ} (h : Steps s (k, c) (0, 0)) :
    ∃ r : ℤ, ∀ q : ℤ, T^[s] (3^k*(r + 2^s*q) + c) = T^[s] (r + 2^s*q) :=
  lift_aux h rfl

/-- `s(k) = v₂(3^k − 1)`. -/
noncomputable def sv (k : ℕ) : ℕ := multiplicity 2 (3^k - 1)

/-- The orientation at grade zero: the offset `≡ 3 (mod 4)`, or `1` at `±1`. -/
def orient (M : ℤ) : ℤ := if M = 1 ∨ M = -1 then 1 else if M % 4 = 3 then M else -M

/-- One bit of the deterministic merger word, as a move of the state `(grade, offset)`. -/
noncomputable def next : ℕ × ℤ → ℕ × ℤ
  | (0, M) => if M % 2 = 0 then (0, M/2) else (1, (3*orient M + 1)/2)
  | (k+1, M) => if M % 2 = 1 then (k, (M - 3^k)/2)
      else if (2:ℤ)^(sv (k+1) + 1) ∣ M then (k+1, (3*M+1-3^(k+1))/2) else (k+1, M/2)

theorem next_zero (M : ℤ) :
    next (0, M) = if M % 2 = 0 then (0, M/2) else (1, (3*orient M + 1)/2) := rfl

theorem next_succ (k : ℕ) (M : ℤ) :
    next (k+1, M) = if M % 2 = 1 then (k, (M - 3^k)/2)
      else if (2:ℤ)^(sv (k+1) + 1) ∣ M then (k+1, (3*M+1-3^(k+1))/2) else (k+1, M/2) := rfl

theorem orient_cases (M : ℤ) : orient M = M ∨ orient M = -M := by
  unfold orient
  split_ifs with h1 h2
  · rcases h1 with rfl | rfl
    · left; rfl
    · right; norm_num
  · left; rfl
  · right; rfl

theorem steps_next : ∀ a : ℕ × ℤ, Steps 1 a (next a)
  | (0, M) => by
    rw [next_zero]
    split_ifs with h
    · exact Steps.cons (Step.halve (Int.even_iff.mpr h)) (Steps.refl _)
    · rcases orient_cases M with ho | ho
      · rw [ho]
        exact Steps.cons (Step.raise (Int.odd_iff.mpr (by omega))) (Steps.refl _)
      · rw [ho]
        exact Steps.swapCons (Steps.cons (Step.raise (Int.odd_iff.mpr (by omega))) (Steps.refl _))
  | (k+1, M) => by
    rw [next_succ]
    split_ifs with h1 h2
    · exact Steps.cons (Step.lower (Int.odd_iff.mpr h1)) (Steps.refl _)
    · exact Steps.cons (Step.oddStep (Int.even_iff.mpr (by omega))) (Steps.refl _)
    · exact Steps.cons (Step.halve (Int.even_iff.mpr (by omega))) (Steps.refl _)

theorem steps_iter : ∀ (n : ℕ) (a : ℕ × ℤ), Steps n a (next^[n] a)
  | 0, a => Steps.refl a
  | n+1, a => by
    rw [Function.iterate_succ_apply]
    have h := Steps.trans (steps_next a) (steps_iter n (next a))
    rwa [Nat.add_comm] at h

theorem bound (M : ℤ) : ∃ N : ℕ, -(N:ℤ) ≤ M ∧ M ≤ N :=
  ⟨M.natAbs, by rw [Int.natCast_natAbs]; exact neg_abs_le M,
    by rw [Int.natCast_natAbs]; exact le_abs_self M⟩

theorem not_dvd_three_pow (k : ℕ) : ¬ (2:ℤ)^(sv (k+1) + 1) ∣ 3^(k+1) - 1 := by
  intro h
  have h3 : 3 ≤ 3^(k+1) := by
    calc 3 = 3^1 := rfl
      _ ≤ 3^(k+1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : (3^(k+1) - 1 : ℕ) ≠ 0 := by omega
  have hc : ((3^(k+1) - 1 : ℕ) : ℤ) = 3^(k+1) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_pow]; norm_num
  rw [← hc] at h
  unfold sv at h
  have h' : 2^(multiplicity 2 (3^(k+1) - 1) + 1) ∣ 3^(k+1) - 1 := by exact_mod_cast h
  exact pow_succ_multiplicity_not_dvd (p := 2) hn h'

theorem even_phase (k : ℕ) : ∀ (N : ℕ) (M : ℤ), -(N:ℤ) ≤ M → M ≤ N →
    ¬ (2:ℤ)^(sv (k+1) + 1) ∣ M → ∃ n M', next^[n] (k+1, M) = (k+1, M') ∧ M' % 2 = 1 := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro M h1 h2 hD
  by_cases ho : M % 2 = 1
  · exact ⟨0, M, rfl, ho⟩
  have hM0 : M ≠ 0 := by rintro rfl; exact hD (dvd_zero _)
  have hstep : next (k+1, M) = (k+1, M/2) := by rw [next_succ, ite_eq_right ho, ite_eq_right hD]
  have hD2 : ¬ (2:ℤ)^(sv (k+1) + 1) ∣ M/2 := by
    intro h; apply hD
    rw [show M = 2 * (M/2) by omega]
    exact Dvd.dvd.mul_left h 2
  obtain ⟨n, M', hn, hM'⟩ := ih (N-1) (by omega) (M/2) (by omega) (by omega) hD2
  exact ⟨n+1, M', by rw [Function.iterate_succ_apply, hstep, hn], hM'⟩

theorem to_odd (k : ℕ) (M : ℤ) : ∃ n M', next^[n] (k+1, M) = (k+1, M') ∧ M' % 2 = 1 := by
  by_cases hD : (2:ℤ)^(sv (k+1) + 1) ∣ M
  · have h2 : (2:ℤ) ∣ M := dvd_trans (dvd_pow_self 2 (Nat.succ_ne_zero _)) hD
    obtain ⟨t, ht⟩ := h2
    have ho : ¬ M % 2 = 1 := by omega
    have hstep : next (k+1, M) = (k+1, (3*M+1-3^(k+1))/2) := by rw [next_succ, ite_eq_right ho, ite_eq_left hD]
    have hD1 : ¬ (2:ℤ)^(sv (k+1) + 1) ∣ (3*M+1-3^(k+1))/2 := by
      intro h
      apply not_dvd_three_pow k
      have hP := three_pow_mod_two (k+1)
      have e : (3:ℤ)^(k+1) - 1 = 3*M - 2*((3*M+1-3^(k+1))/2) := by omega
      rw [e]
      exact dvd_sub (Dvd.dvd.mul_left hD 3) (Dvd.dvd.mul_left h 2)
    obtain ⟨N, hN1, hN2⟩ := bound ((3*M+1-3^(k+1))/2)
    obtain ⟨n, M', hn, ho'⟩ := even_phase k N _ hN1 hN2 hD1
    exact ⟨n+1, M', by rw [Function.iterate_succ_apply, hstep, hn], ho'⟩
  · obtain ⟨N, hN1, hN2⟩ := bound M
    exact even_phase k N M hN1 hN2 hD

theorem to_grade0 : ∀ (k : ℕ) (M : ℤ), ∃ n M', next^[n] (k, M) = (0, M')
  | 0, M => ⟨0, M, rfl⟩
  | k+1, M => by
    obtain ⟨n1, M1, h1, ho⟩ := to_odd k M
    have hstep : next (k+1, M1) = (k, (M1 - 3^k)/2) := by rw [next_succ, ite_eq_left ho]
    obtain ⟨n2, M2, h2⟩ := to_grade0 k ((M1 - 3^k)/2)
    exact ⟨n2 + 1 + n1, M2, by
      rw [Function.iterate_add_apply, Function.iterate_add_apply, h1, Function.iterate_one, hstep, h2]⟩

theorem sv_one : sv 1 = 1 := by
  unfold sv
  norm_num

theorem grade0 : ∀ (N : ℕ) (M : ℤ), -(N:ℤ) ≤ M → M ≤ N → ∃ n, next^[n] (0, M) = (0, 0) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro M h1 h2
  by_cases hM0 : M = 0
  · exact ⟨0, by rw [hM0]; rfl⟩
  by_cases he : M % 2 = 0
  · have hn : next (0, M) = (0, M/2) := by rw [next_zero, ite_eq_left he]
    obtain ⟨n, hn'⟩ := ih (N-1) (by omega) (M/2) (by omega) (by omega)
    exact ⟨n+1, by rw [Function.iterate_succ_apply, hn, hn']⟩
  by_cases hpm : M = 1 ∨ M = -1
  · have a1 : next (0, M) = (1, 2) := by
      rw [next_zero, ite_eq_right he, orient, ite_eq_left hpm]; norm_num
    have a2 : next (1, 2) = (1, 1) := by
      rw [next_succ, sv_one]; norm_num
    have a3 : next (1, 1) = (0, 0) := by
      rw [next_succ]; norm_num
    exact ⟨3, by rw [Function.iterate_succ_apply, Function.iterate_succ_apply,
      Function.iterate_succ_apply, a1, a2, a3]; rfl⟩
  · have hor : orient M % 4 = 3 ∧ (orient M = M ∨ orient M = -M) := by
      refine ⟨?_, orient_cases M⟩
      unfold orient
      rw [ite_eq_right hpm]
      split_ifs with h4
      · exact h4
      · omega
    obtain ⟨h4, hcase⟩ := hor
    have a1 : next (0, M) = (1, (3*orient M + 1)/2) := by rw [next_zero, ite_eq_right he]
    have hodd : ((3*orient M + 1)/2) % 2 = 1 := by omega
    have a2 : next (1, (3*orient M + 1)/2) = (0, ((3*orient M + 1)/2 - 3^0)/2) := by
      rw [next_succ, ite_eq_left hodd]
    obtain ⟨n, hn⟩ := ih (N-1) (by omega) (((3*orient M + 1)/2 - 3^0)/2)
      (by rcases hcase with h | h <;> omega) (by rcases hcase with h | h <;> omega)
    exact ⟨n+2, by rw [Function.iterate_succ_apply, Function.iterate_succ_apply, a1, a2, hn]⟩

/-- The deterministic word reaches `(0, 0)` after finitely many bits, from every state. -/
theorem terminates (k : ℕ) (M : ℤ) : ∃ n, next^[n] (k, M) = (0, 0) := by
  obtain ⟨n1, M1, h1⟩ := to_grade0 k M
  obtain ⟨N, hN1, hN2⟩ := bound M1
  obtain ⟨n2, h2⟩ := grade0 N M1 hN1 hN2
  exact ⟨n2 + n1, by rw [Function.iterate_add_apply, h1, h2]⟩

/-- The deterministic word for `(k, c)` together with its whole dyadic class of physical contacts. -/
theorem det_merger (k : ℕ) (c : ℤ) : ∃ s : ℕ, next^[s] (k, c) = (0, 0) ∧
    ∃ r : ℤ, ∀ q : ℤ, T^[s] (3^k*(r + 2^s*q) + c) = T^[s] (r + 2^s*q) := by
  obtain ⟨s, hs⟩ := terminates k c
  have hst := steps_iter s (k, c)
  rw [hs] at hst
  exact ⟨s, hs, lift hst⟩

/-- The explicit-length merger of `AffineMergerLength`, lifted to a whole dyadic class. -/
theorem bounded_merger (k : ℕ) (c : ℤ) : ∃ s : ℕ,
    (2:ℤ)^(2*s) * 3^(8*k) ≤ 2^(17*k) * (3^k + |c|)^8 ∧
    ∃ r : ℤ, ∀ q : ℤ, T^[s] (3^k*(r + 2^s*q) + c) = T^[s] (r + 2^s*q) := by
  obtain ⟨s, hst, hb⟩ := affine_merger_length k c
  exact ⟨s, hb, lift hst⟩

end CollatzConjecture.DeterministicAffineMerger
