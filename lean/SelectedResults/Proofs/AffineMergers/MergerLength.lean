import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.NumberTheory.Multiplicity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineMergerLength`
-/

namespace AffineMergerLength

/-- One binary step on normalized arms `Y = 3^k X + c`. -/
inductive Step : ℕ × ℤ → ℕ × ℤ → Prop
  | halve {k : ℕ} {c : ℤ} (h : Even c) : Step (k, c) (k, c / 2)
  | oddStep {k : ℕ} {c : ℤ} (h : Even c) :
      Step (k, c) (k, (3 * c + 1 - 3 ^ k) / 2)
  | raise {k : ℕ} {c : ℤ} (h : Odd c) : Step (k, c) (k + 1, (3 * c + 1) / 2)
  | lower {k : ℕ} {c : ℤ} (h : Odd c) : Step (k + 1, c) (k, (c - 3 ^ k) / 2)

/-- `Steps s a b`: merge state `a` to state `b` in `s` binary steps,
with zero-cost relabelling of the two arms at grade zero. -/
inductive Steps : ℕ → ℕ × ℤ → ℕ × ℤ → Prop
  | refl (a : ℕ × ℤ) : Steps 0 a a
  | cons {s : ℕ} {a b d : ℕ × ℤ} : Step a b → Steps s b d → Steps (s + 1) a d
  | swapCons {s : ℕ} {c : ℤ} {d : ℕ × ℤ} :
      Steps s (0, -c) d → Steps s (0, c) d

theorem Steps.trans {s t : ℕ} {a b d : ℕ × ℤ}
    (h₁ : Steps s a b) (h₂ : Steps t b d) : Steps (s + t) a d := by
  induction h₁ with
  | refl => simpa using h₂
  | cons hstep _ ih =>
      have := Steps.cons hstep (ih h₂)
      simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
  | swapCons _ ih => exact Steps.swapCons (ih h₂)

/-- The Collatz map. -/
def T (z : ℤ) : ℤ := if Even z then z / 2 else (3 * z + 1) / 2

theorem even_of_mod {x : ℤ} (hx : x % 2 = 0) : Even x := ⟨x / 2, by omega⟩
theorem not_even_of_mod {x : ℤ} (hx : x % 2 = 1) : ¬ Even x := by
  rintro ⟨v, hv⟩; omega

theorem three_pow_mod_two (j : ℕ) : (3 : ℤ) ^ j % 2 = 1 := by
  obtain ⟨w, hw⟩ : Odd ((3 : ℤ) ^ j) := Odd.pow (by decide)
  rw [hw]; omega

/-- Binary digit sum. -/
def pc (n : ℕ) : ℕ := (Nat.digits 2 n).sum

theorem pc_zero : pc 0 = 0 := by simp [pc]
theorem pc_one : pc 1 = 1 := by decide

theorem pc_two_mul (m : ℕ) : pc (2 * m) = pc m := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [pc_zero]
  · unfold pc
    rw [Nat.digits_def' (by norm_num) (by positivity : 0 < 2 * m)]
    simp

theorem pc_two_mul_add_one (m : ℕ) : pc (2 * m + 1) = pc m + 1 := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [pc_one, pc_zero]
  · unfold pc
    rw [Nat.digits_def' (by norm_num) (by positivity : 0 < 2 * m + 1)]
    have h1 : (2 * m + 1) % 2 = 1 := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    rw [h1, h2]
    simp [Nat.add_comm]

theorem mult_two_mul {n : ℕ} (hn : n ≠ 0) :
    multiplicity 2 (2 * n) = multiplicity 2 n + 1 := by
  rw [← Nat.factorization_def _ Nat.prime_two,
    ← Nat.factorization_def _ Nat.prime_two,
    Nat.factorization_mul (by norm_num) hn]
  simp only [Finsupp.add_apply, Nat.Prime.factorization_self Nat.prime_two]
  omega

theorem mult_odd {n : ℕ} (hn : Odd n) : multiplicity 2 n = 0 := by
  rw [Nat.multiplicity_eq_zero_iff]
  right; right
  obtain ⟨t, ht⟩ := hn
  rintro ⟨w, hw⟩
  omega

/-- `pc (n+1) = pc n + 1 - v₂(n+1)`, in integers. -/
theorem pc_succ (n : ℕ) :
    (pc (n + 1) : ℤ) = pc n + 1 - multiplicity 2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · -- n = m + m, n+1 odd
      have e1 : m + m + 1 = 2 * m + 1 := by ring
      rw [e1, pc_two_mul_add_one]
      have e2 : m + m = 2 * m := by ring
      rw [e2, pc_two_mul, mult_odd (by exact ⟨m, by ring⟩ : Odd (2 * m + 1))]
      simp
    · -- n = 2m+1, n+1 = 2(m+1)
      have e1 : 2 * m + 1 + 1 = 2 * (m + 1) := by ring
      rw [e1, pc_two_mul, pc_two_mul_add_one,
        mult_two_mul (by omega : m + 1 ≠ 0)]
      have ihm := ih m (by omega)
      omega

theorem eight_dvd_nine_pow_sub_one (t : ℕ) : 8 ∣ 9 ^ t - 1 := by
  induction t with
  | zero => simp
  | succ t ih =>
      obtain ⟨q, hq⟩ := ih
      have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by norm_num)
      refine ⟨9 * q + 1, ?_⟩
      rw [pow_succ]
      omega

/-- Odd power of three is `3 mod 8` up to the stated form. -/
theorem three_pow_odd_mod_eight {m : ℕ} (hm : Odd m) :
    ∃ q : ℕ, 3 ^ m = 8 * q + 3 := by
  obtain ⟨t, rfl⟩ := hm
  have hdvd : 8 ∣ 9 ^ t - 1 := eight_dvd_nine_pow_sub_one t
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨3 * q, ?_⟩
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by norm_num)
  have e : 3 ^ (2 * t + 1) = 3 * 9 ^ t := by
    rw [pow_add, pow_mul]; ring
  rw [e]
  omega

theorem three_pow_even_mod_eight {m : ℕ} (hm : Even m) :
    ∃ q : ℕ, 3 ^ m = 8 * q + 1 := by
  obtain ⟨t, rfl⟩ := hm
  have hdvd : 8 ∣ 9 ^ t - 1 := eight_dvd_nine_pow_sub_one t
  obtain ⟨q, hq⟩ := hdvd
  refine ⟨q, ?_⟩
  have h9 : 1 ≤ 9 ^ t := Nat.one_le_pow t 9 (by norm_num)
  have e : 3 ^ (t + t) = 9 ^ t := by
    rw [pow_add, ← mul_pow]; norm_num
  rw [e]
  omega

theorem even_two_pow_mul {r m : ℕ} (hr : 1 ≤ r) : Even (2 ^ r * m) := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  exact ⟨2 ^ r' * m, by rw [pow_succ]; ring⟩

/-- The exact 2-adic valuation of `3^k - 1`, in factored form:
`3^k - 1 = 2^L * u` with `u` odd, `L = 1` for odd `k`, and
`L ≤ 2 + v₂(k)` for even `k`. -/
theorem exists_L {k : ℕ} (hk : 1 ≤ k) :
    ∃ L u : ℕ, Odd u ∧ 3 ^ k - 1 = 2 ^ L * u ∧ 1 ≤ L ∧
      (Odd k → L = 1) ∧ (Even k → L ≤ 2 + multiplicity 2 k) := by
  obtain ⟨r, m, hm, hk_eq⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : k ≠ 0)
  -- key factored form by induction on r
  have key : ∀ r m : ℕ, Odd m →
      ∃ L u : ℕ, Odd u ∧ 3 ^ (2 ^ r * m) - 1 = 2 ^ L * u ∧
        (r = 0 → L = 1) ∧ (1 ≤ r → L = r + 2) := by
    intro r
    induction r with
    | zero =>
        intro m hm
        obtain ⟨q, hq⟩ := three_pow_odd_mod_eight hm
        refine ⟨1, 4 * q + 1, ⟨2 * q, by ring⟩, ?_, fun _ => rfl, by omega⟩
        simp
        omega
    | succ r ih =>
        intro m hm
        rcases eq_or_ne r 0 with rfl | hr
        · obtain ⟨q, hq⟩ := three_pow_odd_mod_eight hm
          refine ⟨3, (4 * q + 1) * (2 * q + 1), Odd.mul ⟨2 * q, by ring⟩ ⟨q, by ring⟩,
            ?_, by omega, fun _ => rfl⟩
          have e : 3 ^ (2 ^ 1 * m) - 1 = (3 ^ m - 1) * (3 ^ m + 1) := by
            have h1 : 1 ≤ 3 ^ m := Nat.one_le_pow m 3 (by norm_num)
            have e2 : 3 ^ (2 ^ 1 * m) = (3 ^ m) ^ 2 := by
              rw [← pow_mul]; congr 1; ring
            rw [e2]
            obtain ⟨y, hy⟩ : ∃ y, 3 ^ m = y + 1 := ⟨3 ^ m - 1, by omega⟩
            rw [hy]
            have hsq : (y + 1) * (y + 1) = y * (y + 2) + 1 := by ring
            rw [pow_two, hsq]
            simp only [Nat.add_sub_cancel]
          rw [e, hq]
          have hsub : 8 * q + 3 - 1 = 8 * q + 2 := by omega
          rw [hsub]; ring
        · obtain ⟨L, u, hu, hfact, -, hL⟩ := ih m hm
          have hr1 : 1 ≤ r := by omega
          have hLeq : L = r + 2 := hL hr1
          obtain ⟨q, hq⟩ := three_pow_even_mod_eight (even_two_pow_mul (m := m) hr1)
          refine ⟨r + 3, u * (4 * q + 1), Odd.mul hu ⟨2 * q, by ring⟩, ?_,
            by omega, fun _ => by ring⟩
          have e : 3 ^ (2 ^ (r + 1) * m) - 1
              = (3 ^ (2 ^ r * m) - 1) * (3 ^ (2 ^ r * m) + 1) := by
            have h1 : 1 ≤ 3 ^ (2 ^ r * m) := Nat.one_le_pow _ 3 (by norm_num)
            have e2 : 3 ^ (2 ^ (r + 1) * m) = (3 ^ (2 ^ r * m)) ^ 2 := by
              rw [← pow_mul]; congr 1; rw [pow_succ]; ring
            rw [e2]
            obtain ⟨y, hy⟩ : ∃ y, 3 ^ (2 ^ r * m) = y + 1 :=
              ⟨3 ^ (2 ^ r * m) - 1, by omega⟩
            rw [hy]
            have hsq : (y + 1) * (y + 1) = y * (y + 2) + 1 := by ring
            rw [pow_two, hsq]
            simp only [Nat.add_sub_cancel]
          rw [e, hfact, hq, hLeq]
          ring
  obtain ⟨L, u, hu, hfact, hL0, hLr⟩ := key r m hm
  refine ⟨L, u, hu, by rw [hk_eq]; exact hfact, ?_, ?_, ?_⟩
  · rcases eq_or_ne r 0 with rfl | hr
    · rw [hL0 rfl]
    · rw [hLr (by omega)]; omega
  · intro hodd
    have hr : r = 0 := by
      by_contra hr
      rw [hk_eq] at hodd
      obtain ⟨t, ht⟩ := hodd
      obtain ⟨w, hw⟩ := even_two_pow_mul (m := m) (show 1 ≤ r by omega)
      omega
    exact hL0 hr
  · intro heven
    have hr : 1 ≤ r := by
      by_contra hr
      interval_cases r
      simp at hk_eq
      rw [hk_eq] at heven
      obtain ⟨w, hw⟩ := heven
      obtain ⟨t, ht⟩ := hm
      omega
    have hmult : ∀ r : ℕ, multiplicity 2 (2 ^ r * m) = r := by
      intro r
      induction r with
      | zero => simp [mult_odd hm]
      | succ r ih =>
          have e : 2 ^ (r + 1) * m = 2 * (2 ^ r * m) := by
            rw [pow_succ]; ring
          rw [e, mult_two_mul (mul_ne_zero (pow_ne_zero _ (by norm_num)) (by rintro rfl; simp at hm)), ih]
    rw [hLr hr, hk_eq, hmult r]
    omega

/-- `Q k c = 3^k + |c| = 3^k * (1 + |c|/3^k)`. -/
def Q (k : ℕ) (c : ℤ) : ℤ := 3 ^ k + |c|

theorem Q_nonneg (k : ℕ) (c : ℤ) : 0 ≤ Q k c := by
  unfold Q
  positivity

theorem halve_iter : ∀ (v k : ℕ) (u : ℤ), Steps v (k, 2 ^ v * u) (k, u)
  | 0, k, u => by simpa using Steps.refl (k, u)
  | v + 1, k, u => by
      have heven : Even ((2 : ℤ) ^ (v + 1) * u) :=
        ⟨2 ^ v * u, by rw [pow_succ]; ring⟩
      have hstep : Step (k, 2 ^ (v + 1) * u) (k, 2 ^ v * u) := by
        have h := Step.halve (k := k) heven
        rwa [show (2 : ℤ) ^ (v + 1) * u / 2 = 2 ^ v * u by
          rw [pow_succ]
          have : (2 : ℤ) ^ v * 2 * u = 2 * (2 ^ v * u) := by ring
          rw [this]
          exact Int.mul_ediv_cancel_left _ (by norm_num)] at h
      exact Steps.cons hstep (halve_iter v k u)

theorem factor_int {c : ℤ} (hc : c ≠ 0) :
    ∃ v : ℕ, ∃ u : ℤ, Odd u ∧ c = 2 ^ v * u := by
  obtain ⟨v, m, hm, hfact⟩ :=
    Nat.exists_eq_two_pow_mul_odd (show c.natAbs ≠ 0 by
      rwa [Int.natAbs_ne_zero])
  by_cases hc0 : 0 ≤ c
  · obtain ⟨w, hw⟩ := hm
    refine ⟨v, m, ⟨w, by rw [hw]; push_cast; ring⟩, ?_⟩
    have h1 : c = c.natAbs := (Int.natAbs_of_nonneg hc0).symm
    rw [h1, hfact]
    push_cast
    ring
  · obtain ⟨w, hw⟩ := hm
    refine ⟨v, -m, ⟨-w - 1, by rw [hw]; push_cast; ring⟩, ?_⟩
    have h1 : c = -c.natAbs := by
      have h := Int.ofNat_natAbs_of_nonpos (show c ≤ 0 by omega)
      omega
    rw [h1, hfact]
    push_cast
    ring

theorem lower_Q {k : ℕ} {c : ℤ} (hc : Odd c) :
    2 * Q k ((c - 3 ^ k) / 2) ≤ Q (k + 1) c := by
  have hdvd : (2 : ℤ) ∣ c - 3 ^ k := by
    obtain ⟨u, hu⟩ := hc
    obtain ⟨w, hw⟩ : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
    exact ⟨u - w, by rw [hu, hw]; ring⟩
  have habs : |(c - 3 ^ k) / 2| * 2 = |c - 3 ^ k| := by
    calc |(c - 3 ^ k) / 2| * 2 = |(c - 3 ^ k) / 2| * |(2 : ℤ)| := by norm_num
      _ = |((c - 3 ^ k) / 2) * 2| := (abs_mul _ _).symm
      _ = |c - 3 ^ k| := by rw [Int.ediv_mul_cancel hdvd]
  have htri : |c - 3 ^ k| ≤ |c| + 3 ^ k := by
    calc |c - 3 ^ k| ≤ |c| + |(3 : ℤ) ^ k| := abs_sub c _
      _ = |c| + 3 ^ k := by rw [abs_pow]; norm_num
  unfold Q
  rw [pow_succ]
  linarith [habs, htri, abs_nonneg c]

theorem oddStep_Q {k : ℕ} {c : ℤ} (hc : Even c) :
    2 * Q k ((3 * c + 1 - 3 ^ k) / 2) ≤ 3 * Q k c := by
  have hdvd : (2 : ℤ) ∣ 3 * c + 1 - 3 ^ k := by
    obtain ⟨u, hu⟩ := hc
    obtain ⟨w, hw⟩ : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
    exact ⟨3 * u - w, by rw [hu, hw]; ring⟩
  have habs : |(3 * c + 1 - 3 ^ k) / 2| * 2 = |3 * c + 1 - 3 ^ k| := by
    calc |(3 * c + 1 - 3 ^ k) / 2| * 2
        = |(3 * c + 1 - 3 ^ k) / 2| * |(2 : ℤ)| := by norm_num
      _ = |((3 * c + 1 - 3 ^ k) / 2) * 2| := (abs_mul _ _).symm
      _ = |3 * c + 1 - 3 ^ k| := by rw [Int.ediv_mul_cancel hdvd]
  have htri : |3 * c + 1 - 3 ^ k| ≤ 3 * |c| + 3 ^ k := by
    calc |3 * c + 1 - 3 ^ k| ≤ |3 * c| + |1 - (3 : ℤ) ^ k| := by
          have := abs_add_le (3 * c) (1 - (3 : ℤ) ^ k)
          convert this using 2; ring
      _ ≤ 3 * |c| + 3 ^ k := by
          have h1 : |1 - (3 : ℤ) ^ k| ≤ 3 ^ k := by
            rw [abs_le]
            constructor <;> nlinarith [pow_pos (show (0:ℤ) < 3 by norm_num) k]
          have h2 : |3 * c| = 3 * |c| := by
            rw [abs_mul]; norm_num
          linarith
  unfold Q
  linarith [habs, htri]

theorem halve_iter_Q {k v : ℕ} {u : ℤ} : Q k u ≤ Q k (2 ^ v * u) := by
  unfold Q
  have h1 : (1 : ℤ) ≤ 2 ^ v := one_le_pow₀ (by norm_num)
  have h2 : |(2 : ℤ) ^ v * u| = 2 ^ v * |u| := by
    rw [abs_mul, abs_pow]; norm_num
  nlinarith [abs_nonneg u, h1, h2]

/-- Numerator of the truncated potential U from Paper 06, Section 4. -/
def weight (k : ℕ) (c : ℤ) := max (3*3^k) (Q k c)

/-- One grade reduction: at most `1 + L` steps, `Q` multiplied by
at most `3/4`, where `L = v₂(3^k - 1)`. -/
theorem grade_step_refined {k : ℕ} (hk : 1 ≤ k) (c : ℤ) :
    ∃ s : ℕ, ∃ c' : ℤ, Steps s (k, c) (k - 1, c') ∧
      (s : ℤ) ≤ (if Odd k then 2 else 3 + multiplicity 2 k) ∧
      4 * Q (k - 1) c' ≤ 3 * Q k c ∧
      (Even k → (s = 1 ∧ 2 * Q (k - 1) c' ≤ Q k c) ∨
        3 * Q (k - 1) c' ≤ weight k c) := by
  obtain ⟨L, u0, hu0, hfact, hL1, hLodd, hLeven⟩ := exists_L hk
  have hsbound : ∀ s : ℕ, s ≤ L + 1 →
      (s : ℤ) ≤ (if Odd k then 2 else 3 + multiplicity 2 k) := by
    intro s hs
    rcases Nat.even_or_odd k with heven | hodd
    · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
      have hL := hLeven heven
      have hs' : s ≤ 3 + multiplicity 2 k := by omega
      exact_mod_cast hs'
    · rw [hLodd hodd] at hs
      rw [ite_eq_left hodd]
      exact_mod_cast hs
  by_cases hdiv : (2 : ℤ) ^ (L + 1) ∣ c
  · -- odd-step route: c divisible by 2^(L+1)
    obtain ⟨t, ht⟩ := hdiv
    have hceven : Even c := by
      refine ⟨2 ^ L * t, ?_⟩
      rw [ht, pow_succ]; ring
    set u1 : ℤ := 6 * t - u0 with hu1
    have hu1odd : Odd u1 := by
      obtain ⟨w, hw⟩ := hu0
      exact ⟨3 * t - w - 1, by rw [hu1, hw]; push_cast; ring⟩
    have hc1 : (3 * c + 1 - 3 ^ k) / 2 = 2 ^ (L - 1) * u1 := by
      have hfactZ : (3 : ℤ) ^ k - 1 = 2 ^ L * u0 := by
        have h := congrArg (fun n : ℕ => (n : ℤ)) hfact
        push_cast at h
        have h3 : (1 : ℤ) ≤ 3 ^ k := one_le_pow₀ (by norm_num)
        have hsub : ((3 ^ k - 1 : ℕ) : ℤ) = 3 ^ k - 1 := by
          rw [Nat.cast_sub (by exact_mod_cast h3)]
          simp
        rw [hsub] at h
        exact h
      have hnum : 3 * c + 1 - 3 ^ k = 2 * (2 ^ (L - 1) * u1) := by
        have hL : (2 : ℤ) ^ L = 2 * 2 ^ (L - 1) := by
          conv_lhs => rw [show L = (L - 1) + 1 by omega, pow_succ]
          ring
        have e1 : (3 : ℤ) ^ k = 2 ^ L * u0 + 1 := by linarith [hfactZ]
        rw [ht, hu1, e1, pow_succ, hL]
        ring
      rw [hnum]
      exact Int.mul_ediv_cancel_left _ (by norm_num)
    refine ⟨L + 1, (u1 - 3 ^ (k - 1)) / 2, ?_, hsbound _ le_rfl, ?_⟩
    · have hlower : Step (k, u1) (k - 1, (u1 - 3 ^ (k - 1)) / 2) := by
        have h := Step.lower (k := k - 1) hu1odd
        rwa [Nat.sub_add_cancel hk] at h
      have hsteps : Steps (((L - 1) + 1) + 1) (k, c)
          (k - 1, (u1 - 3 ^ (k - 1)) / 2) := by
        refine Steps.cons (Step.oddStep hceven) ?_
        rw [hc1]
        have htr : Steps ((L - 1) + 1) (k, 2 ^ (L - 1) * u1)
            (k - 1, (u1 - 3 ^ (k - 1)) / 2) :=
          Steps.trans (halve_iter (L - 1) k u1)
            (Steps.cons hlower (Steps.refl _))
        exact htr
      have heq : L + 1 = ((L - 1) + 1) + 1 := by omega
      rw [heq]
      exact hsteps
    · have h1 : 2 * Q (k - 1) ((u1 - 3 ^ (k - 1)) / 2) ≤ Q k u1 := by
        have h := lower_Q (k := k - 1) hu1odd
        rwa [Nat.sub_add_cancel hk] at h
      have h2 : Q k u1 ≤ Q k ((3 * c + 1 - 3 ^ k) / 2) := by
        rw [hc1]
        exact halve_iter_Q
      have h3 := oddStep_Q (k := k) hceven
      refine ⟨by linarith, fun he => Or.inr ?_⟩
      have hL : 3 ≤ L := by
        obtain ⟨q,hq⟩ := three_pow_even_mod_eight he
        obtain ⟨w,hw⟩ := hu0
        by_contra! bad
        interval_cases L <;> norm_num at hfact <;> omega
      have h8 : 8*|u1| ≤ 3*|c|+(3:ℤ)^k := by
        have h : (2:ℤ)^L * u1 = 3*c+1-3^k := by
          have hx : (3:ℤ)^k - 1 = 2^L * u0 := by
            have hg : 1 ≤ 3^k := Nat.one_le_pow _ 3 (by decide)
            have hh : (3:ℤ)^k = 2^L * u0 + 1 := by
              exact_mod_cast (show (3:ℕ)^k = 2^L*u0 + 1 by omega)
            omega
          rw [hu1,ht,pow_succ]
          linarith
        have ge : (8:ℤ) ≤ 2^L := pow_le_pow_right₀ (by norm_num : (1:ℤ)≤2) hL
        have one : (1:ℤ) ≤ 3^k := one_le_pow₀ (by norm_num)
        calc
          _ ≤ 2^L * |u1| := mul_le_mul_of_nonneg_right ge (abs_nonneg _)
          _ = |3*c+1-3^k| := by rw [← h,abs_mul,abs_pow];norm_num
          _ ≤ _ := by simp only [abs_eq_max_neg];omega
      unfold weight
      unfold Q at h1 ⊢
      have pow_nonneg : (0:ℤ) ≤ 3^k := by positivity
      omega
  · -- factor route: halve to odd, then lower
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact hdiv (dvd_zero _)
    obtain ⟨v, u, huodd, hceq⟩ := factor_int hc0
    have hvL : v ≤ L := by
      by_contra hv
      apply hdiv
      refine ⟨2 ^ (v - (L + 1)) * u, ?_⟩
      rw [hceq, ← mul_assoc, ← pow_add]
      congr 2
      omega
    refine ⟨v + 1, (u - 3 ^ (k - 1)) / 2, ?_, hsbound _ (by omega), ?_⟩
    · have hlower : Step (k, u) (k - 1, (u - 3 ^ (k - 1)) / 2) := by
        have h := Step.lower (k := k - 1) huodd
        rwa [Nat.sub_add_cancel hk] at h
      rw [hceq]
      exact Steps.trans (halve_iter v k u)
        (Steps.cons hlower (Steps.refl _))
    · have h1 : 2 * Q (k - 1) ((u - 3 ^ (k - 1)) / 2) ≤ Q k u := by
        have h := lower_Q (k := k - 1) huodd
        rwa [Nat.sub_add_cancel hk] at h
      have h2 : Q k u ≤ Q k c := by
        rw [hceq]
        exact halve_iter_Q
      have h3 := Q_nonneg k c
      refine ⟨by linarith, fun _ => ?_⟩
      by_cases hv : v = 0
      · subst v
        left
        exact ⟨rfl,by simpa [hceq] using h1⟩
      right
      have hu : 2*|u| ≤ |c| := by
        rw [hceq,abs_mul,abs_pow,abs_of_pos (by decide : (0:ℤ)<2)]
        exact mul_le_mul_of_nonneg_right
          (show (2:ℤ) ≤ 2^v from le_self_pow₀ (by decide) hv) (abs_nonneg _)
      unfold weight
      unfold Q at h1 ⊢
      omega

theorem grade_step {k : ℕ} (hk : 1 ≤ k) (c : ℤ) :
    ∃ s : ℕ, ∃ c' : ℤ, Steps s (k, c) (k - 1, c') ∧
      (s : ℤ) ≤ (if Odd k then 2 else 3 + multiplicity 2 k) ∧
      4 * Q (k - 1) c' ≤ 3 * Q k c := by
  obtain ⟨s,d,st,hs,hq,_⟩ := grade_step_refined hk c
  exact ⟨s,d,st,hs,hq⟩

/-- Reduce all grades: word length at most `3k + k/2 - pc k`, and
`4^k (1 + |c_final|) ≤ 3^k Q k c`. -/
theorem reduce_iter : ∀ (k : ℕ) (c : ℤ),
    ∃ s : ℕ, ∃ cf : ℤ, Steps s (k, c) (0, cf) ∧
      (s : ℤ) ≤ 3 * k + ((k / 2 : ℕ) : ℤ) - pc k ∧
      (4 : ℤ) ^ k * (1 + |cf|) ≤ 3 ^ k * Q k c
  | 0, c => ⟨0, c, Steps.refl _, by simp [pc_zero], by simp [Q]⟩
  | k + 1, c => by
      obtain ⟨s1, c', hsteps1, hs1, hQ1⟩ := grade_step (by omega : 1 ≤ k + 1) c
      obtain ⟨s2, cf, hsteps2, hs2, hQ2⟩ := reduce_iter k c'
      refine ⟨s1 + s2, cf, Steps.trans hsteps1 hsteps2, ?_, ?_⟩
      · have hpc := pc_succ k
        rcases Nat.even_or_odd (k + 1) with heven | hodd
        · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)] at hs1
          have hs1' : (s1 : ℤ) ≤ 3 + multiplicity 2 (k + 1) := by
            exact_mod_cast hs1
          have hkmod : k % 2 = 1 := by
            obtain ⟨w, hw⟩ := heven; omega
          have hfloor : ((k + 1) / 2 : ℕ) = k / 2 + 1 := by omega
          rw [hfloor]
          push_cast only [Nat.cast_add, Nat.cast_one]
          omega
        · rw [ite_eq_left hodd] at hs1
          have hs1' : (s1 : ℤ) ≤ 2 := by exact_mod_cast hs1
          have hkmod : k % 2 = 0 := by
            obtain ⟨w, hw⟩ := hodd; omega
          have hfloor : ((k + 1) / 2 : ℕ) = k / 2 := by omega
          have hmult : multiplicity 2 (k + 1) = 0 := mult_odd hodd
          rw [hfloor]
          push_cast only [Nat.cast_add, Nat.cast_one]
          omega
      · have h3k : (0 : ℤ) < 3 ^ k := by positivity
        have hQ1' : 4 * Q k c' ≤ 3 * Q (k + 1) c := by
          simpa using hQ1
        calc (4 : ℤ) ^ (k + 1) * (1 + |cf|)
            = 4 * (4 ^ k * (1 + |cf|)) := by rw [pow_succ]; ring
          _ ≤ 4 * (3 ^ k * Q k c') := by linarith [hQ2]
          _ = 3 ^ k * (4 * Q k c') := by ring
          _ ≤ 3 ^ k * (3 * Q (k + 1) c) :=
              mul_le_mul_of_nonneg_left hQ1' (le_of_lt h3k)
          _ = 3 ^ (k + 1) * Q (k + 1) c := by rw [pow_succ]; ring

/-- One grade-zero batch: `2^s (1+|c'|)^4 ≤ (1+|c|)^4`. -/
theorem batch0 {c : ℤ} (hc : c ≠ 0) :
    ∃ s : ℕ, ∃ c' : ℤ, Steps s (0, c) (0, c') ∧ 1 ≤ s ∧
      (2 : ℤ) ^ s * (1 + |c'|) ^ 4 ≤ (1 + |c|) ^ 4 := by
  rcases Int.even_or_odd c with heven | hodd
  · refine ⟨1, c / 2, Steps.cons (Step.halve heven) (Steps.refl _), le_rfl, ?_⟩
    obtain ⟨u, hu⟩ := heven
    have hu0 : u ≠ 0 := by rintro rfl; simp at hu; exact hc hu
    have h1 : |(c / 2)| = |u| := by rw [hu, show (u + u) / 2 = u by omega]
    have h2 : |c| = 2 * |u| := by
      rw [hu, show u + u = 2 * u by ring, abs_mul]
      norm_num
    rw [h1, h2]
    have ha : (1 : ℤ) ≤ |u| := by
      exact Int.one_le_abs hu0
    nlinarith [sq_nonneg (|u| - 1), sq_nonneg (|u| ^ 2 - 1), ha,
      mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr ha)]
  · -- odd c: orient c ≡ 1 (mod 4) by relabelling if needed
    have hcore : ∀ c : ℤ, Odd c → c % 4 = 1 →
        ∃ s : ℕ, ∃ c' : ℤ, Steps s (0, c) (0, c') ∧ 1 ≤ s ∧
          (2 : ℤ) ^ s * (1 + |c'|) ^ 4 ≤ (1 + |c|) ^ 4 := by
      intro c hodd hc4
      obtain ⟨m, u, huodd, hfact⟩ := factor_int (show 3 * c + 1 ≠ 0 by omega)
      have hm2 : 2 ≤ m := by
        by_contra hm
        interval_cases m
        · obtain ⟨w, hw⟩ := huodd
          omega
        · obtain ⟨w, hw⟩ := huodd
          omega
      set c' : ℤ := (u - 1) / 2 with hc'
      refine ⟨m + 1, c', ?_, by omega, ?_⟩
      · have hraise : Step (0, c) (1, 2 ^ (m - 1) * u) := by
          have h := Step.raise (k := 0) hodd
          have e : (3 * c + 1) / 2 = 2 ^ (m - 1) * u := by
            rw [hfact]
            have hm' : (2 : ℤ) ^ m = 2 * 2 ^ (m - 1) := by
              conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ]
              ring
            rw [hm']
            have : 2 * 2 ^ (m - 1) * u = 2 * (2 ^ (m - 1) * u) := by ring
            rw [this]
            exact Int.mul_ediv_cancel_left _ (by norm_num)
          rwa [e] at h
        have hlower : Step (1, u) (0, c') := by
          have h := Step.lower (k := 0) huodd
          simpa [hc'] using h
        have htr : Steps ((m - 1) + 1) (1, 2 ^ (m - 1) * u) (0, c') :=
          Steps.trans (halve_iter (m - 1) 1 u)
            (Steps.cons hlower (Steps.refl _))
        have hsteps := Steps.cons hraise htr
        have heq : m + 1 = ((m - 1) + 1) + 1 := by omega
        rw [heq]
        exact hsteps
      · -- charge estimate
        set A : ℤ := 1 + |c| with hA
        set B : ℤ := 1 + |c'| with hB
        have hA1 : 1 ≤ A := by rw [hA]; linarith [abs_nonneg c]
        have hB1 : 1 ≤ B := by rw [hB]; linarith [abs_nonneg c']
        have hu0 : u ≠ 0 := by
          obtain ⟨w, hw⟩ := huodd; omega
        have huabs : (1 : ℤ) ≤ |u| := by
          exact Int.one_le_abs hu0
        have hfactabs : (2 : ℤ) ^ m * |u| = |3 * c + 1| := by
          conv_rhs => rw [hfact]
          rw [abs_mul, abs_pow]; norm_num
        have h2m_le : (2 : ℤ) ^ m ≤ |3 * c + 1| := by
          rw [← hfactabs]
          nlinarith [huabs, pow_pos (show (0:ℤ) < 2 by norm_num) m]
        have htri : |3 * c + 1| ≤ 3 * |c| + 1 := by
          calc |3 * c + 1| ≤ |3 * c| + |(1 : ℤ)| := abs_add_le _ _
            _ = 3 * |c| + 1 := by rw [abs_mul]; norm_num
        have hBu : 2 * B ≤ |u| + 3 := by
          have hdvd : (2 : ℤ) ∣ u - 1 := by
            obtain ⟨w, hw⟩ := huodd
            exact ⟨w, by rw [hw]; ring⟩
          have habs : |(u - 1) / 2| * 2 = |u - 1| := by
            calc |(u - 1) / 2| * 2 = |(u - 1) / 2| * |(2 : ℤ)| := by norm_num
              _ = |((u - 1) / 2) * 2| := (abs_mul _ _).symm
              _ = |u - 1| := by rw [Int.ediv_mul_cancel hdvd]
          have htri2 : |u - 1| ≤ |u| + 1 := by
            calc |u - 1| ≤ |u| + |(-1 : ℤ)| := by
                  have := abs_add_le u (-1)
                  convert this using 2; ring
              _ = |u| + 1 := by norm_num
          rw [hB, hc']
          linarith
        by_cases hm4 : 4 ≤ m
        · -- 2^m B ≤ 6A, and 6^4 ≤ 2^(3m-1)
          have hkey : (2 : ℤ) ^ m * B ≤ 6 * A := by
            have h1 : (2 : ℤ) ^ m * (2 * B) ≤ 12 * A := by
              calc (2 : ℤ) ^ m * (2 * B) ≤ 2 ^ m * (|u| + 3) :=
                    mul_le_mul_of_nonneg_left hBu (by positivity)
                _ = |3 * c + 1| + 3 * 2 ^ m := by rw [← hfactabs]; ring
                _ ≤ (3 * |c| + 1) + 3 * (3 * |c| + 1) := by linarith
                _ ≤ 12 * A := by rw [hA]; linarith [abs_nonneg c]
            linarith
          have hpow : (6 : ℤ) ^ 4 ≤ 2 ^ (3 * m - 1) := by
            calc (6 : ℤ) ^ 4 ≤ 2 ^ 11 := by norm_num
              _ ≤ 2 ^ (3 * m - 1) :=
                  pow_le_pow_right₀ (by norm_num) (by omega)
          have hcancel : (2 : ℤ) ^ (3 * m - 1) * (2 ^ (m + 1) * B ^ 4)
              ≤ 2 ^ (3 * m - 1) * A ^ 4 := by
            calc (2 : ℤ) ^ (3 * m - 1) * (2 ^ (m + 1) * B ^ 4)
                = (2 ^ m * B) ^ 4 := by
                  rw [mul_pow, ← pow_mul, ← mul_assoc, ← pow_add]
                  congr 2
                  omega
              _ ≤ (6 * A) ^ 4 :=
                  pow_le_pow_left₀ (by positivity) hkey 4
              _ = 6 ^ 4 * A ^ 4 := by ring
              _ ≤ 2 ^ (3 * m - 1) * A ^ 4 :=
                  mul_le_mul_of_nonneg_right hpow (by positivity)
          have hpos : (0 : ℤ) < 2 ^ (3 * m - 1) := by positivity
          exact le_of_mul_le_mul_left hcancel hpos
        · -- m = 2 or 3: show 2B ≤ A
          have hm23 : m = 2 ∨ m = 3 := by omega
          have h2B : 2 * B ≤ A := by
            have h4u : 4 * |u| ≤ |3 * c + 1| := by
              have h2m : (4 : ℤ) ≤ 2 ^ m := by
                rcases hm23 with rfl | rfl <;> norm_num
              calc 4 * |u| ≤ 2 ^ m * |u| :=
                    mul_le_mul_of_nonneg_right h2m (abs_nonneg u)
                _ = |3 * c + 1| := hfactabs
            by_cases hc1 : 1 ≤ c
            · -- c ≥ 1: u > 0, B = (u+1)/2
              have hu_pos : 0 < u := by
                by_contra hu
                have : 3 * c + 1 ≤ 0 := by
                  rw [hfact]
                  nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) m, hu]
                omega
              have hBeq : 2 * B = u + 1 := by
                rw [hB, hc']
                have h1 : (u - 1) / 2 = (u - 1) / 2 := rfl
                obtain ⟨w, hw⟩ := huodd
                have : |(u - 1) / 2| = (u - 1) / 2 := by
                  rw [abs_of_nonneg]
                  omega
                rw [this]
                omega
              rw [hBeq, hA, abs_of_nonneg (by omega : 0 ≤ c)]
              have : 4 * u ≤ 3 * c + 1 := by
                have := h4u
                rw [abs_of_pos hu_pos, abs_of_nonneg (by omega : 0 ≤ 3 * c + 1)] at this
                exact this
              omega
            · -- c ≤ -3 (odd, c ≡ 1 mod 4, c < 1)
              have hc3 : c ≤ -3 := by omega
              have hu_neg : u < 0 := by
                by_contra hu
                have : 0 ≤ 3 * c + 1 := by
                  rw [hfact]
                  nlinarith [pow_pos (show (0:ℤ) < 2 by norm_num) m, hu]
                omega
              have hBeq : 2 * B = 3 - u := by
                rw [hB, hc']
                obtain ⟨w, hw⟩ := huodd
                have : |(u - 1) / 2| = (1 - u) / 2 := by
                  rw [abs_of_nonpos (by omega : (u - 1) / 2 ≤ 0)]
                  omega
                rw [this]
                omega
              rw [hBeq, hA, abs_of_nonpos (by omega : c ≤ 0)]
              rcases hm23 with rfl | rfl
              · -- m = 2: c ≠ -3, so c ≤ -7
                have hc7 : c ≤ -7 := by
                  by_contra h
                  interval_cases c <;> obtain ⟨w, hw⟩ := huodd <;> omega
                have h4u' : 4 * (-u) ≤ -3 * c - 1 := by
                  have := h4u
                  rw [abs_of_neg hu_neg,
                    abs_of_nonpos (by omega : 3 * c + 1 ≤ 0)] at this
                  omega
                omega
              · -- m = 3: 8|u| ≤ |3c+1|
                have h8u : 8 * (-u) ≤ -3 * c - 1 := by
                  have h : (8 : ℤ) * |u| ≤ |3 * c + 1| := by
                    calc (8 : ℤ) * |u| = 2 ^ 3 * |u| := by norm_num
                      _ ≤ |3 * c + 1| := le_of_eq hfactabs
                  rw [abs_of_neg hu_neg,
                    abs_of_nonpos (by omega : 3 * c + 1 ≤ 0)] at h
                  omega
                omega
          calc (2 : ℤ) ^ (m + 1) * B ^ 4 ≤ 16 * B ^ 4 := by
                have h2m : (2 : ℤ) ^ (m + 1) ≤ 16 := by
                  rcases hm23 with rfl | rfl <;> norm_num
                exact mul_le_mul_of_nonneg_right h2m (by positivity)
            _ = (2 * B) ^ 4 := by ring
            _ ≤ A ^ 4 := pow_le_pow_left₀ (by linarith) h2B 4
    by_cases hc4 : c % 4 = 1
    · exact hcore c hodd hc4
    · have hc4' : (-c) % 4 = 1 := by
        obtain ⟨w, hw⟩ := hodd
        omega
      obtain ⟨s, c', hsteps, hs, hcharge⟩ := hcore (-c) hodd.neg hc4'
      exact ⟨s, c', Steps.swapCons hsteps, hs, by simpa using hcharge⟩

/-- Grade-zero iteration: merge to `(0,0)` with `2^s ≤ (1+|c|)^4`. -/
theorem grade0_iter (c : ℤ) :
    ∃ s : ℕ, Steps s (0, c) (0, 0) ∧ (2 : ℤ) ^ s ≤ (1 + |c|) ^ 4 := by
  induction h : c.natAbs using Nat.strong_induction_on generalizing c with
  | _ n ih =>
    by_cases hc : c = 0
    · exact ⟨0, by rw [hc]; exact Steps.refl _, by rw [hc]; norm_num⟩
    · obtain ⟨s1, c', hsteps1, hs1, hcharge⟩ := batch0 hc
      by_cases hc' : c' = 0
      · refine ⟨s1, by rwa [hc'] at hsteps1, ?_⟩
        rw [hc'] at hcharge
        simpa using hcharge
      · have hlt : c'.natAbs < c.natAbs := by
          by_contra hge
          push Not at hge
          have h1 : (1 + |c|) ^ 4 ≤ (1 + |c'|) ^ 4 := by
            apply pow_le_pow_left₀ (by linarith [abs_nonneg c])
            have : |c| ≤ |c'| := by
              rw [← Int.natCast_natAbs, ← Int.natCast_natAbs]
              exact_mod_cast hge
            linarith
          have h2 : (2 : ℤ) ≤ 2 ^ s1 := by
            calc (2 : ℤ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ s1 := pow_le_pow_right₀ (by norm_num) hs1
          have h3 : (0 : ℤ) < (1 + |c'|) ^ 4 := by positivity
          nlinarith [hcharge, h1, h2, h3]
        obtain ⟨s2, hsteps2, hcharge2⟩ := ih c'.natAbs (by rw [← h]; exact hlt) c' rfl
        refine ⟨s1 + s2, Steps.trans hsteps1 hsteps2, ?_⟩
        calc (2 : ℤ) ^ (s1 + s2) = 2 ^ s1 * 2 ^ s2 := pow_add 2 s1 s2
          _ ≤ 2 ^ s1 * (1 + |c'|) ^ 4 :=
              mul_le_mul_of_nonneg_left hcharge2 (by positivity)
          _ ≤ (1 + |c|) ^ 4 := hcharge

/-- Main bound, integer form: there is a binary suffix of length `s`
merging normalized arms `Y = 3^k X + c`, with
`2^(2s) * 3^(8k) ≤ 2^(17k) * (3^k + |c|)^8`, i.e.
`s ≤ 17k/2 + 4 log₂(1 + |c|/3^k)`. -/
theorem affine_merger_length (k : ℕ) (c : ℤ) :
    ∃ s : ℕ, Steps s (k, c) (0, 0) ∧
      (2 : ℤ) ^ (2 * s) * 3 ^ (8 * k) ≤ 2 ^ (17 * k) * (3 ^ k + |c|) ^ 8 := by
  obtain ⟨spos, cf, hsteps1, hspos, hQ⟩ := reduce_iter k c
  obtain ⟨s0, hsteps2, hcharge⟩ := grade0_iter cf
  refine ⟨spos + s0, Steps.trans hsteps1 hsteps2, ?_⟩
  have hspos2 : 2 * spos ≤ 7 * k := by
    have hpc : (0 : ℤ) ≤ pc k := by positivity
    have hfloor : ((k / 2 : ℕ) : ℤ) ≤ k / 2 + 1 := by
      have h1 : k / 2 ≤ k := Nat.div_le_self k 2
      have h2 : ((k / 2 : ℕ) : ℤ) ≤ k := by exact_mod_cast h1
      omega
    have hfloor2 : 2 * ((k / 2 : ℕ) : ℤ) ≤ k := by
      have h : 2 * (k / 2) ≤ k := Nat.mul_div_le k 2
      exact_mod_cast h
    have : (2 : ℤ) * spos ≤ 7 * k := by linarith [hspos, hpc, hfloor2]
    exact_mod_cast this
  have hQk : Q k c = 3 ^ k + |c| := rfl
  rw [hQk] at hQ
  have hA : (0 : ℤ) ≤ 1 + |cf| := by linarith [abs_nonneg cf]
  have hB : (0 : ℤ) ≤ 3 ^ k + |c| := by positivity
  -- (4^k (1+|cf|))^8 ≤ (3^k (3^k+|c|))^8
  have hpow8 : ((4 : ℤ) ^ k * (1 + |cf|)) ^ 8 ≤ (3 ^ k * (3 ^ k + |c|)) ^ 8 :=
    pow_le_pow_left₀ (by positivity) hQ 8
  have h316 : (3 : ℤ) ^ (16 * k) ≤ 2 ^ (26 * k) := by
    calc (3 : ℤ) ^ (16 * k) = (3 ^ 16) ^ k := by rw [← pow_mul]
      _ ≤ (2 ^ 26) ^ k := pow_le_pow_left₀ (by norm_num) (by norm_num) k
      _ = 2 ^ (26 * k) := by rw [← pow_mul]
  have hcharge2 : (2 : ℤ) ^ (2 * s0) ≤ (1 + |cf|) ^ 8 := by
    calc (2 : ℤ) ^ (2 * s0) = (2 ^ s0) ^ 2 := by rw [← pow_mul]; ring_nf
      _ ≤ ((1 + |cf|) ^ 4) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hcharge 2
      _ = (1 + |cf|) ^ 8 := by rw [← pow_mul]
  have hspos_pow : (2 : ℤ) ^ (2 * spos) ≤ 2 ^ (7 * k) :=
    pow_le_pow_right₀ (by norm_num) hspos2
  -- multiply the three estimates
  have key : (2 : ℤ) ^ (2 * (spos + s0)) * 3 ^ (8 * k)
      ≤ 2 ^ (17 * k) * (3 ^ k + |c|) ^ 8 := by
    have e1 : (2 : ℤ) ^ (2 * (spos + s0))
        = 2 ^ (2 * spos) * 2 ^ (2 * s0) := by
      rw [← pow_add]; congr 1; ring
    rw [e1]
    have step1 : 2 ^ (2 * spos) * 2 ^ (2 * s0) * 3 ^ (8 * k)
        ≤ 2 ^ (7 * k) * (1 + |cf|) ^ 8 * 3 ^ (8 * k) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact mul_le_mul hspos_pow hcharge2 (by positivity) (by positivity)
    refine le_trans step1 ?_
    -- 2^(7k) (1+|cf|)^8 3^(8k) ≤ 2^(17k) (3^k+|c|)^8
    -- via 4^(8k)(1+|cf|)^8 ≤ 3^(8k)(3^k+|c|)^8 and 3^(16k) ≤ 2^(26k)
    have h4 : (4 : ℤ) ^ (8 * k) * (1 + |cf|) ^ 8
        ≤ 3 ^ (8 * k) * (3 ^ k + |c|) ^ 8 := by
      have := hpow8
      rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul] at this
      convert this using 2 <;> ring_nf
    have hcancel : (4 : ℤ) ^ (8 * k)
          * (2 ^ (7 * k) * (1 + |cf|) ^ 8 * 3 ^ (8 * k))
        ≤ 4 ^ (8 * k) * (2 ^ (17 * k) * (3 ^ k + |c|) ^ 8) := by
      calc (4 : ℤ) ^ (8 * k) * (2 ^ (7 * k) * (1 + |cf|) ^ 8 * 3 ^ (8 * k))
          = 2 ^ (7 * k) * 3 ^ (8 * k) * (4 ^ (8 * k) * (1 + |cf|) ^ 8) := by
            ring
        _ ≤ 2 ^ (7 * k) * 3 ^ (8 * k) * (3 ^ (8 * k) * (3 ^ k + |c|) ^ 8) :=
            mul_le_mul_of_nonneg_left h4 (by positivity)
        _ = 2 ^ (7 * k) * 3 ^ (16 * k) * (3 ^ k + |c|) ^ 8 := by
            have e : (3 : ℤ) ^ (16 * k) = 3 ^ (8 * k) * 3 ^ (8 * k) := by
              rw [← pow_add]; congr 1; ring
            rw [e]; ring
        _ ≤ 2 ^ (7 * k) * 2 ^ (26 * k) * (3 ^ k + |c|) ^ 8 := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact mul_le_mul_of_nonneg_left h316 (by positivity)
        _ = 4 ^ (8 * k) * (2 ^ (17 * k) * (3 ^ k + |c|) ^ 8) := by
            have h4eq : (4 : ℤ) ^ (8 * k) = 2 ^ (16 * k) := by
              rw [show (4 : ℤ) = 2 ^ 2 by norm_num, ← pow_mul]
              congr 1
              ring
            rw [h4eq, ← pow_add, ← mul_assoc, ← pow_add]
            congr 2
            ring
    exact le_of_mul_le_mul_left hcancel (by positivity)
  exact key

end AffineMergerLength
