import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import SelectedResults.Proofs.Shared.Shortcut

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionBase`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- The shortcut Collatz map on `ℤ`: `x / 2` for even `x`, `(3 * x + 1) / 2` for odd `x`. -/
def T (x : ℤ) : ℤ :=
  if x % 2 = 0 then x / 2 else (3 * x + 1) / 2

theorem T_of_even {x : ℤ} (h : x % 2 = 0) : T x = x / 2 := by
  unfold T; rw [ite_eq_left h]

theorem T_of_odd {x : ℤ} (h : x % 2 = 1) : T x = (3 * x + 1) / 2 := by
  unfold T; rw [ite_eq_right (by omega)]

theorem T_natCast (n : ℕ) : T (n : ℤ) = (shortcutStep n : ℤ) := by
  by_cases h : n % 2 = 0
  · have hz : (n : ℤ) % 2 = 0 := by omega
    have he : Even n := Nat.even_iff.mpr h
    rw [T_of_even hz, shortcutStep, ite_eq_left he]
    omega
  · have hz : (n : ℤ) % 2 = 1 := by omega
    have he : ¬Even n := by rw [Nat.even_iff]; exact h
    rw [T_of_odd hz, shortcutStep, ite_eq_right he]
    omega

theorem T_iter_natCast : ∀ (k n : ℕ), T^[k] (n : ℤ) = (shortcutStep^[k] n : ℤ)
  | 0, _ => rfl
  | k + 1, n => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, T_natCast, T_iter_natCast k]

theorem T_pos {x : ℤ} (hx : 0 < x) : 0 < T x := by
  unfold T; split_ifs <;> omega

theorem shortcutStep_ge_half (n : ℕ) : n / 2 ≤ shortcutStep n := by
  unfold shortcutStep
  split_ifs <;> omega

/-- `g` is invariant under `shortcutStep` at all inputs `x ≥ D₀`. -/
def FinDefect (g : ℕ → Bool) (D₀ : ℕ) : Prop :=
  ∀ x ≥ D₀, g (shortcutStep x) = g x

/-- `g` has only finitely many defects under `shortcutStep`. -/
def HasFinDefects (g : ℕ → Bool) : Prop :=
  ∃ D₀, FinDefect g D₀

theorem FinDefect.iter_eq {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀)
    {k x : ℕ} (hx : 2 ^ k * D₀ ≤ x) :
    g (shortcutStep^[k] x) = g x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hxD : D₀ ≤ x := by
      have h1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by omega)
      calc D₀ = 1 * D₀ := (Nat.one_mul D₀).symm
        _ ≤ 2 ^ (k + 1) * D₀ := Nat.mul_le_mul_right D₀ h1
        _ ≤ x := hx
    have hx' : 2 ^ k * D₀ ≤ shortcutStep x := by
      have hhalf := shortcutStep_ge_half x
      have h2 : 2 ^ k * D₀ ≤ x / 2 := by
        rw [pow_succ, Nat.mul_right_comm] at hx
        omega
      exact h2.trans hhalf
    rw [ih hx', h x hxD]

/-- Positive upper density of color `c` on positive integers. -/
def HasPosUpperDensity (g : ℕ → Bool) (c : Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ N₀ : ℕ, ∃ N ≥ N₀,
    δ * (N : ℝ) ≤ (((Finset.range N).filter (fun i => g (i + 1) = c)).card : ℝ)

/-- Positive lower density of color `c` on positive integers. -/
def HasPosLowerDensity (g : ℕ → Bool) (c : Bool) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
    δ * (N : ℝ) ≤ (((Finset.range N).filter (fun i => g (i + 1) = c)).card : ℝ)

theorem HasPosLowerDensity.toUpper {g : ℕ → Bool} {c : Bool}
    (h : HasPosLowerDensity g c) : HasPosUpperDensity g c := by
  obtain ⟨δ, hδ, N₀, hN⟩ := h
  exact ⟨δ, hδ, fun M => ⟨max N₀ M, le_max_right _ _, hN _ (le_max_left _ _)⟩⟩

/-- A positive-slope integer affine form `P(n) = a * n + b`. -/
structure AffineForm where
  a : ℕ
  b : ℤ
  ha : 0 < a
deriving DecidableEq

namespace AffineForm

/-- Evaluation of `P` on integers. -/
def eval (P : AffineForm) (n : ℤ) : ℤ := (P.a : ℤ) * n + P.b

/-- Evaluation of `P` on naturals, returning a natural via `Int.toNat`. -/
def evalNat (P : AffineForm) (n : ℕ) : ℕ := (P.eval (n : ℤ)).toNat

/-- One forced `T`-step when the slope `P.a` is even. -/
def stepEven (P : AffineForm) (he : P.a % 2 = 0) : AffineForm :=
  if P.b % 2 = 0 then
    ⟨P.a / 2, P.b / 2, by have := P.ha; omega⟩
  else
    ⟨3 * (P.a / 2), (3 * P.b + 1) / 2, by have := P.ha; omega⟩

theorem stepEven_eval (P : AffineForm) (he : P.a % 2 = 0) (n : ℤ) :
    T (P.eval n) = (P.stepEven he).eval n := by
  unfold eval stepEven
  have ha2 : (P.a : ℤ) = 2 * ((P.a / 2 : ℕ) : ℤ) := by omega
  by_cases hb : P.b % 2 = 0
  · rw [ite_eq_left hb]
    have hmul : (P.a : ℤ) * n = 2 * (((P.a / 2 : ℕ) : ℤ) * n) := by rw [ha2, mul_assoc]
    have hpar : ((P.a : ℤ) * n + P.b) % 2 = 0 := by rw [hmul]; omega
    rw [T_of_even hpar, hmul]
    dsimp only
    omega
  · rw [ite_eq_right hb]
    have hmul : (P.a : ℤ) * n = 2 * (((P.a / 2 : ℕ) : ℤ) * n) := by rw [ha2, mul_assoc]
    have hpar : ((P.a : ℤ) * n + P.b) % 2 = 1 := by rw [hmul]; omega
    rw [T_of_odd hpar, hmul]
    dsimp only
    push_cast
    have h3 : (3 : ℤ) * (2 * ((P.a : ℤ) / 2 * n) + P.b) + 1 =
        2 * (3 * ((P.a : ℤ) / 2) * n) + (3 * P.b + 1) := by ring
    rw [h3]
    omega

/-- Number of factors of 2 in a positive natural number. -/
def twoVal : ℕ → ℕ
  | 0 => 0
  | n + 1 =>
    if (n + 1) % 2 = 0 then twoVal ((n + 1) / 2) + 1 else 0
termination_by n => n

theorem twoVal_pos_odd {n : ℕ} (h : n % 2 = 1) : twoVal n = 0 := by
  cases n with
  | zero => omega
  | succ m => unfold twoVal; simp [show (m + 1) % 2 ≠ 0 by omega]

theorem twoVal_of_even {n : ℕ} (hn : 0 < n) (he : n % 2 = 0) :
    twoVal n = twoVal (n / 2) + 1 := by
  cases n with
  | zero => omega
  | succ m =>
    conv_lhs => unfold twoVal
    simp [he]

theorem twoVal_three_mul (n : ℕ) : twoVal (3 * n) = twoVal n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    cases n with
    | zero => simp [twoVal]
    | succ m =>
      by_cases he : (m + 1) % 2 = 0
      · have h3e : (3 * (m + 1)) % 2 = 0 := by omega
        rw [twoVal_of_even (by omega) h3e, twoVal_of_even (by omega) he,
          show 3 * (m + 1) / 2 = 3 * ((m + 1) / 2) by omega]
        rw [ih ((m + 1) / 2) (by omega)]
      · have ho : (m + 1) % 2 = 1 := by omega
        have h3o : (3 * (m + 1)) % 2 = 1 := by omega
        rw [twoVal_pos_odd h3o, twoVal_pos_odd ho]

theorem twoVal_stepEven (P : AffineForm) (he : P.a % 2 = 0) :
    twoVal (P.stepEven he).a + 1 = twoVal P.a := by
  unfold stepEven
  split_ifs with hb
  · dsimp only
    exact (twoVal_of_even P.ha he).symm
  · dsimp only
    rw [twoVal_three_mul]
    exact (twoVal_of_even P.ha he).symm

/-- Odd-slope normalization `P°` obtained by applying `T` exactly `v₂(P.a)` times. -/
def norm (P : AffineForm) : AffineForm :=
  if he : P.a % 2 = 0 then
    (P.stepEven he).norm
  else
    P
termination_by twoVal P.a
decreasing_by
  have := twoVal_stepEven P he
  omega

theorem norm_odd (P : AffineForm) : P.norm.a % 2 = 1 := by
  induction h : twoVal P.a generalizing P with
  | zero =>
    unfold norm
    split_ifs with he
    · have := twoVal_stepEven P he; omega
    · omega
  | succ k ih =>
    unfold norm
    split_ifs with he
    · apply ih
      have := twoVal_stepEven P he
      omega
    · omega

theorem norm_eval (P : AffineForm) :
    ∀ n : ℤ, T^[twoVal P.a] (P.eval n) = P.norm.eval n := by
  induction h : twoVal P.a generalizing P with
  | zero =>
    intro n
    unfold norm
    split_ifs with he
    · have := twoVal_stepEven P he; omega
    · simp
  | succ k ih =>
    intro n
    unfold norm
    split_ifs with he
    · have hk : twoVal (P.stepEven he).a = k := by
        have := twoVal_stepEven P he; omega
      rw [Function.iterate_succ_apply, stepEven_eval P he n]
      exact ih (P.stepEven he) hk n
    · have ho : P.a % 2 = 1 := by omega
      have := twoVal_pos_odd ho; omega

theorem eval_pos_eventually (P : AffineForm) (M : ℕ) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, (M : ℤ) ≤ P.eval (n : ℤ) := by
  refine ⟨M + P.b.natAbs, fun n hn => ?_⟩
  unfold eval
  have ha1 : (1 : ℤ) ≤ (P.a : ℤ) := by exact_mod_cast P.ha
  have h1 : (n : ℤ) ≤ (P.a : ℤ) * (n : ℤ) := le_mul_of_one_le_left (Nat.cast_nonneg n) ha1
  have h2 : -(P.b.natAbs : ℤ) ≤ P.b := by
    have := neg_le_abs P.b
    rw [← Int.natCast_natAbs] at this
    linarith
  omega

theorem evalNat_cast_eq {P : AffineForm} {n : ℕ} (h : 0 ≤ P.eval (n : ℤ)) :
    (P.evalNat n : ℤ) = P.eval (n : ℤ) :=
  Int.toNat_of_nonneg h

/-- If two affine forms have the same odd-slope normalization `P.norm = Q.norm`,
then any finitely-defective binary label agrees on `P` and `Q` on a tail. -/
theorem same_norm_eventually_eq {g : ℕ → Bool} (hdef : HasFinDefects g)
    {P Q : AffineForm} (heq : P.norm = Q.norm) :
    ∃ N₀ : ℕ, ∀ n ≥ N₀, g (P.evalNat n) = g (Q.evalNat n) := by
  obtain ⟨D₀, hD₀⟩ := hdef
  let kP := twoVal P.a
  let kQ := twoVal Q.a
  obtain ⟨NP, hNP⟩ := P.eval_pos_eventually (2 ^ kP * D₀)
  obtain ⟨NQ, hNQ⟩ := Q.eval_pos_eventually (2 ^ kQ * D₀)
  refine ⟨max NP NQ, fun n hn => ?_⟩
  have hPn : ((2 ^ kP * D₀ : ℕ) : ℤ) ≤ P.eval n := hNP n (le_trans (le_max_left _ _) hn)
  have hQn : ((2 ^ kQ * D₀ : ℕ) : ℤ) ≤ Q.eval n := hNQ n (le_trans (le_max_right _ _) hn)
  have hPn0 : 0 ≤ P.eval n := le_trans (Nat.cast_nonneg _) hPn
  have hQn0 : 0 ≤ Q.eval n := le_trans (Nat.cast_nonneg _) hQn
  have hPnat : 2 ^ kP * D₀ ≤ P.evalNat n := by
    have := evalNat_cast_eq hPn0; omega
  have hQnat : 2 ^ kQ * D₀ ≤ Q.evalNat n := by
    have := evalNat_cast_eq hQn0; omega
  have hstepEq : shortcutStep^[kP] (P.evalNat n) = shortcutStep^[kQ] (Q.evalNat n) := by
    apply Int.ofNat_inj.mp
    rw [← T_iter_natCast, ← T_iter_natCast, evalNat_cast_eq hPn0, evalNat_cast_eq hQn0,
      norm_eval P, norm_eval Q, heq]
  rw [← hD₀.iter_eq hPnat, ← hD₀.iter_eq hQnat, hstepEq]

end AffineForm

/-- Count of `n ∈ [X, 2X)` with `g (P.evalNat n) = c₁` and `g (Q.evalNat n) = c₂`. -/
def orientCount (g : ℕ → Bool) (P Q : AffineForm) (c₁ c₂ : Bool) (X : ℕ) : ℕ :=
  ((Finset.Ico X (2 * X)).filter (fun n => g (P.evalNat n) = c₁ ∧ g (Q.evalNat n) = c₂)).card

/-- Count of unsigned discrepancies `g (P.evalNat n) ≠ g (Q.evalNat n)` on `[X, 2X)`. -/
def discrepCount (g : ℕ → Bool) (P Q : AffineForm) (X : ℕ) : ℕ :=
  ((Finset.Ico X (2 * X)).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card

theorem discrepCount_eq_add (g : ℕ → Bool) (P Q : AffineForm) (X : ℕ) :
    discrepCount g P Q X =
      orientCount g P Q true false X + orientCount g P Q false true X := by
  unfold discrepCount orientCount
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext n
    simp only [Finset.mem_filter, Finset.mem_union]
    cases g (P.evalNat n) <;> cases g (Q.evalNat n) <;> simp
  · rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact Bool.noConfusion (h1.2.1.symm.trans h2.2.1)

/-- Rare orientation bound on all sufficiently large integers `X`. -/
def RareOrient (g : ℕ → Bool) (P Q : AffineForm) (c₁ c₂ : Bool) (B : ℕ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∃ X₀ : ℕ, 2 ≤ X₀ ∧ ∀ X ≥ X₀,
    (orientCount g P Q c₁ c₂ X : ℝ) ≤ C * (X : ℝ) / (Real.log X) ^ B

/-- Rare orientation bound on all sufficiently large dyadic octaves `X = 2^k`
(the exact negation of Hart's `(1)`). -/
def RareOrientDyadic (g : ℕ → Bool) (P Q : AffineForm) (c₁ c₂ : Bool) (B : ℕ) : Prop :=
  ∃ k₀ : ℕ, 2 ≤ k₀ ∧ ∀ k ≥ k₀,
    (orientCount g P Q c₁ c₂ (2 ^ k) : ℝ) ≤ (2 ^ k : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B

/-- Converting dyadic-octave rareness to arbitrary-`X` rareness (up to a constant factor). -/
theorem RareOrientDyadic.toRareOrient {g : ℕ → Bool} {P Q : AffineForm} {c₁ c₂ : Bool} {B : ℕ}
    (h : RareOrientDyadic g P Q c₁ c₂ B) :
    RareOrient g P Q c₁ c₂ B := by
  obtain ⟨k₀, hk₀, hdy⟩ := h
  refine ⟨3 * (2 : ℝ) ^ B, by positivity, 2 ^ (k₀ + 1), ?_, ?_⟩
  · have : 4 ≤ 2 ^ (k₀ + 1) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  · intro X hX
    let k := Nat.log 2 X
    have hXpos : 0 < X := by
      have : 0 < 2 ^ (k₀ + 1) := by positivity
      omega
    have hk_le : 2 ^ k ≤ X := Nat.pow_log_le_self 2 hXpos.ne'
    have hX_lt : X < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by decide) X
    have hk_ge : k₀ + 1 ≤ k := Nat.le_log_of_pow_le (by decide) hX
    have hk1_ge : k₀ ≤ k := by omega
    have hk2_ge : k₀ ≤ k + 1 := by omega
    have hsub :
        (Finset.Ico X (2 * X)).filter (fun n => g (P.evalNat n) = c₁ ∧ g (Q.evalNat n) = c₂) ⊆
        (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter (fun n => g (P.evalNat n) = c₁ ∧ g (Q.evalNat n) = c₂) ∪
        (Finset.Ico (2 ^ (k + 1)) (2 * 2 ^ (k + 1))).filter
          (fun n => g (P.evalNat n) = c₁ ∧ g (Q.evalNat n) = c₂) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_union] at hn ⊢
      by_cases hlt : n < 2 ^ (k + 1)
      · left; exact ⟨⟨by omega, by rw [pow_succ'] at hlt; omega⟩, hn.2⟩
      · right; exact ⟨⟨by omega, by rw [pow_succ'] at hX_lt ⊢; omega⟩, hn.2⟩
    have hcard :
        orientCount g P Q c₁ c₂ X ≤
          orientCount g P Q c₁ c₂ (2 ^ k) + orientCount g P Q c₁ c₂ (2 ^ (k + 1)) :=
      (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    have h1 := hdy k hk1_ge
    have h2 := hdy (k + 1) hk2_ge
    have hlog2pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hlogk_pos : 0 < Real.log ((2 ^ k : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (show 0 < k by omega)
      positivity
    have hlogk1_pos : 0 < Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow]
      have : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
      positivity
    have hlogX_pos : 0 < Real.log (X : ℝ) := by
      apply Real.log_pos
      have : (2 : ℕ) ≤ X := by
        have : 2 ≤ 2 ^ (k₀ + 1) := by
          calc 2 = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ (k₀ + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      exact_mod_cast (show 1 < X by omega)
    have hlog_half : Real.log (X : ℝ) ≤ 2 * Real.log ((2 ^ k : ℕ) : ℝ) := by
      have hXle : (X : ℝ) ≤ ((2 ^ (k + 1) : ℕ) : ℝ) := by exact_mod_cast hX_lt.le
      have h1' : Real.log (X : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) :=
        Real.log_le_log (by exact_mod_cast hXpos) hXle
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1' ⊢
      have hk1 : (k + 1 : ℝ) ≤ 2 * (k : ℝ) := by
        have : 1 ≤ k := by omega
        exact_mod_cast (show k + 1 ≤ 2 * k by omega)
      push_cast at h1'
      nlinarith
    have hlog_le2 : Real.log (X : ℝ) ≤ 2 * Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by
      have hle : Real.log ((2 ^ k : ℕ) : ℝ) ≤ Real.log ((2 ^ (k + 1) : ℕ) : ℝ) := by
        apply Real.log_le_log (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by norm_num) (by omega : k ≤ k + 1)
      linarith
    have hpow1 : (Real.log (X : ℝ)) ^ B ≤ (2 : ℝ) ^ B * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlogX_pos.le hlog_half B
    have hpow2 : (Real.log (X : ℝ)) ^ B ≤ (2 : ℝ) ^ B * (Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) ^ B := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlogX_pos.le hlog_le2 B
    have hdiv1 : ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B ≤
        (2 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      rw [div_le_div_iff₀ (pow_pos hlogk_pos B) (pow_pos hlogX_pos B)]
      have hXge : ((2 ^ k : ℕ) : ℝ) ≤ (X : ℝ) := by exact_mod_cast hk_le
      calc ((2 ^ k : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ B
          ≤ (X : ℝ) * ((2 : ℝ) ^ B * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B) :=
            mul_le_mul hXge hpow1 (by positivity) (by positivity)
        _ = (2 : ℝ) ^ B * (X : ℝ) * (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B := by ring
    have hdiv2 : ((2 ^ (k + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) ^ B ≤
        2 * (2 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by
      rw [div_le_div_iff₀ (pow_pos hlogk1_pos B) (pow_pos hlogX_pos B)]
      have hXge2 : ((2 ^ (k + 1) : ℕ) : ℝ) ≤ 2 * (X : ℝ) := by
        have : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [pow_succ']
        have hXge : 2 ^ k ≤ X := hk_le
        exact_mod_cast (show 2 ^ (k + 1) ≤ 2 * X by omega)
      calc ((2 ^ (k + 1) : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ B
          ≤ (2 * (X : ℝ)) * ((2 : ℝ) ^ B * (Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) ^ B) :=
            mul_le_mul hXge2 hpow2 (by positivity) (by positivity)
        _ = 2 * (2 : ℝ) ^ B * (X : ℝ) * (Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) ^ B := by ring
    have hcardR : (orientCount g P Q c₁ c₂ X : ℝ) ≤
        (orientCount g P Q c₁ c₂ (2 ^ k) : ℝ) + (orientCount g P Q c₁ c₂ (2 ^ (k + 1)) : ℝ) := by
      exact_mod_cast hcard
    have h1' : (orientCount g P Q c₁ c₂ (2 ^ k) : ℝ) ≤
        ((2 ^ k : ℕ) : ℝ) / (Real.log ((2 ^ k : ℕ) : ℝ)) ^ B := by simpa using h1
    have h2' : (orientCount g P Q c₁ c₂ (2 ^ (k + 1)) : ℝ) ≤
        ((2 ^ (k + 1) : ℕ) : ℝ) / (Real.log ((2 ^ (k + 1) : ℕ) : ℝ)) ^ B := by simpa using h2
    calc (orientCount g P Q c₁ c₂ X : ℝ)
        ≤ (2 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B +
          2 * (2 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by linarith
      _ = 3 * (2 : ℝ) ^ B * (X : ℝ) / (Real.log (X : ℝ)) ^ B := by ring

/-- Fixed odd-modulus equidistribution estimate `(2)` of Part II. -/
def OddModEquidist (g : ℕ → Bool) : Prop :=
  ∀ (q : ℕ) [NeZero q], q % 2 = 1 →
  ∀ (f : ZMod q → ℝ), (∑ r : ZMod q, f r = 0) → (∀ r, |f r| ≤ 1) →
  ∀ (A : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
    |∑ x ∈ Finset.Icc 1 X, f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| ≤
      C * (X : ℝ) / (Real.log X) ^ A

/-- Adjacent label changes of `g` up to `N`: `#{1 ≤ n ≤ N : g n ≠ g (n + 1)}`. -/
def adjChanges (g : ℕ → Bool) (N : ℕ) : ℕ :=
  ((Finset.Icc 1 N).filter (fun n => g n ≠ g (n + 1))).card

/-- Summability of adjacent change densities across dyadic scales `2^i`. -/
def SummableAdjChanges (g : ℕ → Bool) : Prop :=
  Summable (fun i : ℕ => (adjChanges g (2 ^ i) : ℝ) / ((2 ^ i : ℕ) : ℝ))

/-- The output of Part I §§2–3 (steering two neighbors `(x, x + 1)` for `J` blocks)
in the exact form consumed by Part I §4 (counting on `[X, 2X)`). -/
structure SteeringGuarantee (P Q : AffineForm) where
  /-- Base exponential constant for the period `H(J) ≤ C_H^J` and failure count. -/
  M₀ : ℕ
  L₁ : ℕ
  hM₀ : 1 ≤ M₀
  hL₁ : 1 ≤ L₁
  /-- Survival contraction rate `0 < η < 1`. -/
  η : ℝ
  hη_pos : 0 < η
  hη_lt : η < 1
  /-- Constants independent of `J` and of the label `g` (except through defect cutoff `D₀`). -/
  C_surv : ℝ
  C_map : ℝ
  hC_surv : 0 ≤ C_surv
  hC_map : 1 ≤ C_map
  /-- For every finitely-defective `g` (defect cutoff `D₀`), every `J ≥ 1`, and every `X`
  large enough (`(D₀ + 1) * C_map^(2*J) ≤ X`), the count of adjacent changes on `[X, 2X)` is
  bounded by alive residues plus at most `2 * J * H` injective failure maps hitting
  discrepancies in `[⌊X / C_map^J⌋, ⌈X * C_map^J⌉]`. -/
  adj_bound :
    ∀ {g : ℕ → Bool} {D₀ : ℕ}, FinDefect g D₀ →
    ∀ J : ℕ, 1 ≤ J →
    ∀ X : ℕ, ((D₀ + 1 : ℕ) : ℝ) * C_map ^ (2 * J) ≤ (X : ℝ) →
      let H := M₀ ^ J * 2 ^ (L₁ * J)
      let lo := Nat.floor ((X : ℝ) / C_map ^ J)
      let hi := Nat.ceil ((X : ℝ) * C_map ^ J)
      (((Finset.Ico X (2 * X)).filter (fun x => g x ≠ g (x + 1))).card : ℝ) ≤
        C_surv * η ^ J * ((X : ℝ) + (H : ℝ)) +
        (2 * J * H : ℝ) *
          (((Finset.Icc lo hi).filter (fun n => g (P.evalNat n) ≠ g (Q.evalNat n))).card : ℝ)

/-- Partial sum of the first `i` gaps of a word `w : Fin n → ℕ`. -/
def gapPrefix {n : ℕ} (w : Fin n → ℕ) (i : ℕ) : ℕ :=
  ∑ h ∈ (Finset.univ : Finset (Fin n)).filter (fun h => h.val < i), w h

/-- Total gap sum `S_n(w) = ∑_{i < n} w i`. -/
def gapSum {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, w i

/-- Integer numerator `N(w) = ∑_{i=0}^{n-1} 3^i * 2^{S_n(w) - S_{i+1}(w)}` so `B_w = N(w) / 2^{S_n(w)}`. -/
def wordNum {n : ℕ} (w : Fin n → ℕ) : ℕ :=
  ∑ i : Fin n, 3 ^ i.val * 2 ^ (gapSum w - gapPrefix w (i.val + 1))

/-- Finite set of positive gap words of length `n` with total sum `s`. -/
def wordsOfSum (n s : ℕ) : Finset (Fin n → ℕ) :=
  (Fintype.piFinset (fun _ : Fin n => Finset.Icc 1 s)).filter (fun w => gapSum w = s)

/-- Residue-class preimage `I_w(y) mod q = ((2^s * y - N(w)) / 3^n) mod q`. -/
def invWordMod (n s q : ℕ) (w : Fin n → ℕ) (y : ℕ) : ZMod q :=
  ((((2 ^ s * y : ℤ) - (wordNum w : ℤ)) / (3 ^ n : ℤ)) : ℤ)

/-- Compatibility `2^s * y ≡ N(w) (mod 3^n)`, equivalent to `y ≡ B_w (mod 3^n)`. -/
def wordCompat (n s : ℕ) (w : Fin n → ℕ) (y : ℕ) : Prop :=
  (2 ^ s * y) % 3 ^ n = wordNum w % 3 ^ n

instance (n s : ℕ) (w : Fin n → ℕ) (y : ℕ) : Decidable (wordCompat n s w y) := by
  unfold wordCompat; infer_instance

/-- The finite transfer operator `L_{n,s} f (y) = 3^n * 2^{-s} * ∑_{w : S_n=s, compat} f(I_w(y))`. -/
noncomputable def transferOp (n s q : ℕ) (f : ZMod q → ℝ) (y : ℕ) : ℝ :=
  ((3 ^ n : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ) *
    ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y), f (invWordMod n s q w y)

theorem wordCompat_periodic (n s q : ℕ) (w : Fin n → ℕ) (y t : ℕ) :
    wordCompat n s w (y + 3 ^ n * q * t) ↔ wordCompat n s w y := by
  unfold wordCompat
  have hmul : 2 ^ s * (y + 3 ^ n * q * t) = 2 ^ s * y + 3 ^ n * (2 ^ s * q * t) := by ring
  rw [hmul, Nat.add_mul_mod_self_left]

theorem invWordMod_periodic (n s q : ℕ) (w : Fin n → ℕ) (y t : ℕ)
    (hc : wordCompat n s w y) :
    invWordMod n s q w (y + 3 ^ n * q * t) = invWordMod n s q w y := by
  unfold invWordMod
  have h3pos : (0 : ℤ) < (3 ^ n : ℤ) := by positivity
  have hdvd : (3 ^ n : ℤ) ∣ (2 ^ s * y : ℤ) - (wordNum w : ℤ) := by
    unfold wordCompat at hc
    have hcZ : ((2 ^ s * y : ℕ) : ℤ) % ((3 ^ n : ℕ) : ℤ) =
        ((wordNum w : ℕ) : ℤ) % ((3 ^ n : ℕ) : ℤ) := by exact_mod_cast hc
    have hmod : (((2 ^ s * y : ℕ) : ℤ) - ((wordNum w : ℕ) : ℤ)) % ((3 ^ n : ℕ) : ℤ) = 0 :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcZ
    push_cast at hmod
    exact Int.dvd_of_emod_eq_zero hmod
  obtain ⟨k, hk⟩ := hdvd
  have h1 : ((2 ^ s * (y + 3 ^ n * q * t : ℕ) : ℤ) - (wordNum w : ℤ)) =
      (3 ^ n : ℤ) * (k + (2 ^ s * t : ℤ) * (q : ℤ)) := by
    push_cast
    linear_combination hk
  rw [h1, hk, Int.mul_ediv_cancel_left _ h3pos.ne', Int.mul_ediv_cancel_left _ h3pos.ne']
  push_cast
  simp

theorem transferOp_periodic (n s q : ℕ) (f : ZMod q → ℝ) (y t : ℕ) :
    transferOp n s q f (y + 3 ^ n * q * t) = transferOp n s q f y := by
  unfold transferOp
  congr 1
  have hfilt : (wordsOfSum n s).filter (fun w => wordCompat n s w (y + 3 ^ n * q * t)) =
      (wordsOfSum n s).filter (fun w => wordCompat n s w y) := by
    ext w
    simp [wordCompat_periodic]
  rw [hfilt]
  apply Finset.sum_congr rfl
  intro w hw
  rw [invWordMod_periodic n s q w y t (Finset.mem_filter.mp hw).2]

/-- The L1 transfer decay estimate `(7)` of Part II §1 (sums over `n ≤ s ≤ 4n`). -/
def TransferDecay : Prop :=
  ∀ (q : ℕ) [NeZero q], q % 2 = 1 →
  ∀ (f : ZMod q → ℝ), (∑ r : ZMod q, f r = 0) → (∀ r, |f r| ≤ 1) →
  ∀ (A : ℕ), ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n →
    ∑ s ∈ Finset.Icc n (4 * n),
      (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
      C / ((n + 1 : ℕ) : ℝ) ^ A

end CollatzConjecture.AffineCriterion
