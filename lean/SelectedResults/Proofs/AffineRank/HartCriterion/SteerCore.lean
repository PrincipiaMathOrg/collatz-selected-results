import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.Division

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionSteerCore`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

theorem natAbs_cast_real (z : ℤ) : (z.natAbs : ℝ) = |(z : ℝ)| := by
  rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]

/-- Elementary upper bound `e^x ≤ 1 + x + 2 x^2` for all `x ≤ 1/2`, proved directly from
`1 - x ≤ e^(-x)`. -/
theorem exp_le_one_add_add_two_sq {x : ℝ} (hx : x ≤ 1 / 2) :
    Real.exp x ≤ 1 + x + 2 * x ^ 2 := by
  have h1 : 1 - x ≤ Real.exp (-x) := by
    have := Real.add_one_le_exp (-x); linarith
  have h2 : 0 < Real.exp x := Real.exp_pos x
  have h3 : (1 - x) * Real.exp x ≤ 1 := by
    rw [Real.exp_neg] at h1
    have := mul_le_mul_of_nonneg_right h1 h2.le
    rwa [inv_mul_cancel₀ h2.ne'] at this
  have h4 : 1 ≤ (1 - x) * (1 + x + 2 * x ^ 2) := by
    nlinarith [sq_nonneg x]
  have hpos : 0 < 1 - x := by linarith
  nlinarith

theorem sqrt_add_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity, ?_⟩
  have hsa := Real.sq_sqrt ha
  have hsb := Real.sq_sqrt hb
  have ha0 := Real.sqrt_nonneg a
  have hb0 := Real.sqrt_nonneg b
  nlinarith

/-- One-step contraction factor `ρ = (1 + √3) / (2√2) < 1` for `√U`. -/
noncomputable def rhoConst : ℝ := (1 + Real.sqrt 3) / (2 * Real.sqrt 2)

theorem rhoConst_pos : 0 < rhoConst := by
  unfold rhoConst
  positivity

theorem rhoConst_lt_one : rhoConst < 1 := by
  unfold rhoConst
  rw [div_lt_one (by positivity)]
  have h3 : Real.sqrt 3 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h2pos : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have h3pos : 0 ≤ Real.sqrt 3 := Real.sqrt_nonneg 3
  nlinarith

theorem half_sqrt_half_add_sqrt_three_halves :
    (Real.sqrt (1 / 2) + Real.sqrt (3 / 2)) / 2 = rhoConst := by
  unfold rhoConst
  rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_div (by norm_num)]
  have h2ne : Real.sqrt 2 ≠ 0 := by positivity
  field_simp [h2ne]

/-- Uniform average of `f` over `a ∈ [0, 2^N)`. -/
noncomputable def avgPow (N : ℕ) (f : ℕ → ℝ) : ℝ :=
  (∑ a ∈ Finset.range (2 ^ N), f a) / ((2 ^ N : ℕ) : ℝ)

theorem avgPow_zero (f : ℕ → ℝ) : avgPow 0 f = f 0 := by
  simp [avgPow]

theorem avgPow_const (N : ℕ) (c : ℝ) : avgPow N (fun _ => c) = c := by
  unfold avgPow
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : ((2 ^ N : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hne]

theorem avgPow_add (N : ℕ) (f g : ℕ → ℝ) :
    avgPow N (fun a => f a + g a) = avgPow N f + avgPow N g := by
  unfold avgPow
  rw [Finset.sum_add_distrib, add_div]

theorem avgPow_const_mul (N : ℕ) (c : ℝ) (f : ℕ → ℝ) :
    avgPow N (fun a => c * f a) = c * avgPow N f := by
  unfold avgPow
  rw [← Finset.mul_sum, mul_div_assoc]

theorem avgPow_mono {N : ℕ} {f g : ℕ → ℝ} (h : ∀ a < 2 ^ N, f a ≤ g a) :
    avgPow N f ≤ avgPow N g := by
  unfold avgPow
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply Finset.sum_le_sum
  intro a ha
  exact h a (Finset.mem_range.mp ha)

theorem sum_range_two_mul (N : ℕ) (f : ℕ → ℝ) :
    ∑ a ∈ Finset.range (2 * N), f a =
      ∑ a' ∈ Finset.range N, (f (2 * a') + f (2 * a' + 1)) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = (2 * N + 1) + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

theorem avgPow_succ (N : ℕ) (f : ℕ → ℝ) :
    avgPow (N + 1) f =
      (avgPow N (fun a' => f (2 * a')) + avgPow N (fun a' => f (2 * a' + 1))) / 2 := by
  unfold avgPow
  rw [pow_succ', sum_range_two_mul, Finset.sum_add_distrib]
  push_cast
  have hne : (2 : ℝ) ^ N ≠ 0 := by positivity
  field_simp [hne]

theorem avgPow_split (L M : ℕ) (f : ℕ → ℝ) :
    avgPow (L + M) f =
      avgPow L (fun u => avgPow M (fun a' => f (u + 2 ^ L * a'))) := by
  induction L generalizing f with
  | zero => simp [avgPow_zero]
  | succ L ih =>
    rw [show L + 1 + M = (L + M) + 1 by omega, avgPow_succ]
    rw [ih (fun a => f (2 * a)), ih (fun a => f (2 * a + 1))]
    rw [avgPow_succ L (fun u => avgPow M (fun a' => f (u + 2 ^ (L + 1) * a')))]
    congr 1
    congr 1
    · congr 1; ext u; congr 1; ext a'
      congr 1; rw [pow_succ']; ring
    · congr 1; ext u; congr 1; ext a'
      congr 1; rw [pow_succ']; ring

/-- Symbolic state of the two arms `(z₀, z₁)` as affine functions of the unread parameter `y`:
`zᵢ(y) = (w^J * 3^{eᵢ}) * y + cᵢ`. -/
structure ArmState where
  e₀ : ℕ
  e₁ : ℕ
  c₀ : ℤ
  c₁ : ℤ
deriving DecidableEq

namespace ArmState

def eval₀ (w J : ℕ) (st : ArmState) (y : ℤ) : ℤ :=
  ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * y + st.c₀

def eval₁ (w J : ℕ) (st : ArmState) (y : ℤ) : ℤ :=
  ((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) * y + st.c₁

def swap (st : ArmState) : ArmState := ⟨st.e₁, st.e₀, st.c₁, st.c₀⟩

@[simp] theorem swap_swap (st : ArmState) : st.swap.swap = st := by
  cases st; rfl

def merged (st : ArmState) : Bool :=
  decide (st.e₀ = st.e₁ ∧ st.c₀ = st.c₁)

def grade (st : ArmState) : ℕ :=
  if st.e₀ ≤ st.e₁ then st.e₁ - st.e₀ else st.e₀ - st.e₁

def offset (st : ArmState) : ℤ :=
  if st.e₀ ≤ st.e₁ then st.c₁ - (3 : ℤ) ^ (st.e₁ - st.e₀) * st.c₀
  else st.c₀ - (3 : ℤ) ^ (st.e₀ - st.e₁) * st.c₁

noncomputable def U (st : ArmState) : ℝ :=
  (st.offset.natAbs : ℝ) / ((3 : ℝ) ^ st.grade)

theorem U_nonneg (st : ArmState) : 0 ≤ st.U := by
  unfold U; positivity

theorem swap_grade (st : ArmState) : st.swap.grade = st.grade := by
  unfold grade swap
  dsimp only
  split_ifs <;> omega

theorem swap_offset_natAbs (st : ArmState) : st.swap.offset.natAbs = st.offset.natAbs := by
  unfold offset swap
  dsimp only
  by_cases h1 : st.e₀ < st.e₁
  · rw [ite_eq_right (by omega), ite_eq_left (by omega)]
  · by_cases h2 : st.e₁ < st.e₀
    · rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    · have heq : st.e₀ = st.e₁ := by omega
      rw [ite_eq_left (by omega), ite_eq_left (by omega), heq]
      simp only [Nat.sub_self, pow_zero, one_mul]
      rw [← Int.natAbs_neg]; congr 1; ring

theorem swap_U (st : ArmState) : st.swap.U = st.U := by
  unfold U; rw [swap_grade, swap_offset_natAbs]

theorem merged_iff_grade_offset (st : ArmState) :
    st.merged = true ↔ st.grade = 0 ∧ st.offset.natAbs = 0 := by
  unfold merged grade offset
  constructor
  · intro h
    simp only [decide_eq_true_eq] at h
    obtain ⟨he, hc⟩ := h
    rw [he, hc]
    simp
  · intro ⟨hg, ho⟩
    simp only [decide_eq_true_eq]
    have he : st.e₀ = st.e₁ := by
      split_ifs at hg <;> omega
    rw [he] at ho
    simp only [le_refl, ↓reduceIte, Nat.sub_self, pow_zero, one_mul, Int.natAbs_eq_zero] at ho
    exact ⟨he, (sub_eq_zero.mp ho).symm⟩

theorem eval_eq_of_merged (w J : ℕ) {st : ArmState} (hm : st.merged = true) (y : ℤ) :
    st.eval₀ w J y = st.eval₁ w J y := by
  unfold merged at hm
  simp only [decide_eq_true_eq] at hm
  unfold eval₀ eval₁
  rw [hm.1, hm.2]

end ArmState

/-- Pre-step integer value on arm 0 when low bit `bit` is revealed. -/
def armVal0 (w J : ℕ) (st : ArmState) (bit : Bool) : ℤ :=
  ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀

/-- Pre-step integer value on arm 1 when low bit `bit` is revealed. -/
def armVal1 (w J : ℕ) (st : ArmState) (bit : Bool) : ℤ :=
  ((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₁

/-- Parity bit (`0` or `1`) of arm 0 when low bit `bit` is revealed. -/
def armPar0 (w J : ℕ) (st : ArmState) (bit : Bool) : ℕ :=
  if armVal0 w J st bit % 2 = 0 then 0 else 1

/-- Parity bit (`0` or `1`) of arm 1 when low bit `bit` is revealed. -/
def armPar1 (w J : ℕ) (st : ArmState) (bit : Bool) : ℕ :=
  if armVal1 w J st bit % 2 = 0 then 0 else 1

/-- One ordinary Collatz step consuming the low bit `bit` of `y`. -/
def stepOrd (w J : ℕ) (st : ArmState) (bit : Bool) : ArmState :=
  { e₀ := st.e₀ + armPar0 w J st bit
    e₁ := st.e₁ + armPar1 w J st bit
    c₀ := T (armVal0 w J st bit)
    c₁ := T (armVal1 w J st bit) }

theorem stepOrd_swap (w J : ℕ) (st : ArmState) (bit : Bool) :
    stepOrd w J st.swap bit = (stepOrd w J st bit).swap := rfl

theorem stepOrd_merged (w J : ℕ) {st : ArmState} (hm : st.merged = true) (bit : Bool) :
    (stepOrd w J st bit).merged = true := by
  unfold ArmState.merged at hm ⊢
  simp only [decide_eq_true_eq] at hm ⊢
  unfold stepOrd armPar0 armPar1 armVal0 armVal1
  simp only [hm.1, hm.2, and_self]

theorem stepOrd_eval₀ (w J : ℕ) (st : ArmState) (bit : Bool) (y' : ℤ) :
    (stepOrd w J st bit).eval₀ w J y' =
      T (st.eval₀ w J (2 * y' + if bit then 1 else 0)) := by
  unfold stepOrd armPar0 ArmState.eval₀
  dsimp only
  set v : ℤ := armVal0 w J st bit
  have hrew : ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (2 * y' + if bit then 1 else 0) + st.c₀ =
      2 * (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * y') + v := by
    dsimp [v, armVal0]; ring
  rw [hrew]
  by_cases hv : v % 2 = 0
  · rw [ite_eq_left hv, add_zero]
    have hpar : (2 * (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * y') + v) % 2 = 0 := by omega
    rw [T_of_even hpar, T_of_even hv]
    omega
  · have hv1 : v % 2 = 1 := by omega
    rw [ite_eq_right hv]
    have hpar : (2 * (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * y') + v) % 2 = 1 := by omega
    rw [T_of_odd hpar, T_of_odd hv1]
    have hpow : ((w ^ J * 3 ^ (st.e₀ + 1) : ℕ) : ℤ) = 3 * ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) := by
      rw [pow_succ]; push_cast; ring
    rw [hpow]
    have h3 : 3 * (2 * (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * y') + v) + 1 =
        2 * (3 * ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * y') + (3 * v + 1) := by ring
    rw [h3]
    omega

theorem slope_odd {w : ℕ} (hw : w % 2 = 1) (J e : ℕ) : (w ^ J * 3 ^ e) % 2 = 1 := by
  have hwJ : w ^ J % 2 = 1 := by
    induction J with
    | zero => rfl
    | succ k ih => rw [pow_succ, Nat.mul_mod, ih, hw]
  rw [Nat.mul_mod, hwJ, pow_three_odd e]

theorem armPar0_le_one (w J : ℕ) (st : ArmState) (bit : Bool) :
    armPar0 w J st bit ≤ 1 := by unfold armPar0; split_ifs <;> omega

theorem armPar1_le_one (w J : ℕ) (st : ArmState) (bit : Bool) :
    armPar1 w J st bit ≤ 1 := by unfold armPar1; split_ifs <;> omega

theorem armPar0_sum {w : ℕ} (hw : w % 2 = 1) (J : ℕ) (st : ArmState) :
    armPar0 w J st false + armPar0 w J st true = 1 := by
  unfold armPar0 armVal0
  simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, zero_add, mul_one]
  have hodd : ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) % 2 = 1 := by exact_mod_cast slope_odd hw J st.e₀
  split_ifs <;> omega

theorem armPar1_sum {w : ℕ} (hw : w % 2 = 1) (J : ℕ) (st : ArmState) :
    armPar1 w J st false + armPar1 w J st true = 1 := by
  exact armPar0_sum hw J st.swap

theorem two_mul_T_eq (v : ℤ) :
    2 * T v = (3 : ℤ) ^ (if v % 2 = 0 then 0 else 1) * v + (if v % 2 = 0 then 0 else 1) := by
  by_cases hv : v % 2 = 0
  · rw [ite_eq_left hv, T_of_even hv]; omega
  · have hv1 : v % 2 = 1 := by omega
    rw [ite_eq_right hv, T_of_odd hv1]; omega

/-- Algebraic offset identity after one ordinary step when `st.e₀ ≤ st.e₁`. -/
theorem stepOrd_offset_le (w J : ℕ) (st : ArmState) (bit : Bool) (hle : st.e₀ ≤ st.e₁) :
    let st' := stepOrd w J st bit
    let a' := armPar0 w J st bit
    let c' := armPar1 w J st bit
    (st'.e₀ ≤ st'.e₁ →
      2 * st'.offset = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ)) ∧
    (st'.e₁ < st'.e₀ →
      st.e₀ = st.e₁ ∧ a' = 1 ∧ c' = 0 ∧ st'.grade = 1 ∧ 2 * st'.offset = 1 - 3 * st.offset) := by
  dsimp only
  set a' := armPar0 w J st bit
  set c' := armPar1 w J st bit
  set v₀ := armVal0 w J st bit
  set v₁ := armVal1 w J st bit
  set st' := stepOrd w J st bit
  have hst'e0 : st'.e₀ = st.e₀ + a' := rfl
  have hst'e1 : st'.e₁ = st.e₁ + c' := rfl
  have hst'c0 : st'.c₀ = T v₀ := rfl
  have hst'c1 : st'.c₁ = T v₁ := rfl
  have hoff : st.offset = st.c₁ - (3 : ℤ) ^ (st.e₁ - st.e₀) * st.c₀ := by
    unfold ArmState.offset; rw [ite_eq_left hle]
  have hv1 : v₁ = (3 : ℤ) ^ (st.e₁ - st.e₀) * v₀ + st.offset := by
    have hpow : ((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) =
        (3 : ℤ) ^ (st.e₁ - st.e₀) * ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) := by
      have : w ^ J * 3 ^ st.e₁ = 3 ^ (st.e₁ - st.e₀) * (w ^ J * 3 ^ st.e₀) := by
        calc w ^ J * 3 ^ st.e₁ = w ^ J * (3 ^ (st.e₁ - st.e₀) * 3 ^ st.e₀) := by
              rw [← pow_add, Nat.sub_add_cancel hle]
          _ = 3 ^ (st.e₁ - st.e₀) * (w ^ J * 3 ^ st.e₀) := by ring
      exact_mod_cast this
    change ((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₁ =
      (3 : ℤ) ^ (st.e₁ - st.e₀) * (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀) +
      st.offset
    rw [hpow, hoff]
    ring
  have h2T0 : 2 * T v₀ = (3 : ℤ) ^ a' * v₀ + (a' : ℤ) := by
    have := two_mul_T_eq v₀
    dsimp [a', armPar0]
    split_ifs at this ⊢ <;> simpa using this
  have h2T1 : 2 * T v₁ = (3 : ℤ) ^ c' * v₁ + (c' : ℤ) := by
    have := two_mul_T_eq v₁
    dsimp [c', armPar1]
    split_ifs at this ⊢ <;> simpa using this
  constructor
  · intro hle'
    have hg' : st'.grade = st'.e₁ - st'.e₀ := by unfold ArmState.grade; rw [ite_eq_left hle']
    have ho' : st'.offset = T v₁ - (3 : ℤ) ^ st'.grade * T v₀ := by
      unfold ArmState.offset; rw [ite_eq_left hle', ← hg', hst'c0, hst'c1]
    have hexp : st'.grade + a' = (st.e₁ - st.e₀) + c' := by omega
    have h3eq : (3 : ℤ) ^ st'.grade * (3 : ℤ) ^ a' = (3 : ℤ) ^ c' * (3 : ℤ) ^ (st.e₁ - st.e₀) := by
      rw [← pow_add, ← pow_add, hexp, Nat.add_comm]
    calc 2 * st'.offset
        = 2 * T v₁ - (3 : ℤ) ^ st'.grade * (2 * T v₀) := by rw [ho']; ring
      _ = ((3 : ℤ) ^ c' * v₁ + (c' : ℤ)) - (3 : ℤ) ^ st'.grade * ((3 : ℤ) ^ a' * v₀ + (a' : ℤ)) := by
          rw [h2T1, h2T0]
      _ = ((3 : ℤ) ^ c' * ((3 : ℤ) ^ (st.e₁ - st.e₀) * v₀ + st.offset) + (c' : ℤ)) -
          ((3 : ℤ) ^ st'.grade * (3 : ℤ) ^ a') * v₀ - (3 : ℤ) ^ st'.grade * (a' : ℤ) := by
          rw [hv1]; ring
      _ = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ) := by
          rw [h3eq]; ring
  · intro hlt'
    have ha_le : a' ≤ 1 := armPar0_le_one w J st bit
    have hc_le : c' ≤ 1 := armPar1_le_one w J st bit
    have heq : st.e₀ = st.e₁ := by omega
    have ha1 : a' = 1 := by omega
    have hc0 : c' = 0 := by omega
    have hg' : st'.grade = 1 := by unfold ArmState.grade; rw [ite_eq_right (by omega)]; omega
    have ho' : st'.offset = T v₀ - 3 * T v₁ := by
      unfold ArmState.offset
      rw [ite_eq_right (by omega), show st'.e₀ - st'.e₁ = 1 by omega, pow_one, hst'c0, hst'c1]
    refine ⟨heq, ha1, hc0, hg', ?_⟩
    rw [heq, Nat.sub_self, pow_zero, one_mul] at hv1
    rw [ha1, pow_one, Nat.cast_one] at h2T0
    rw [hc0, pow_zero, one_mul, Nat.cast_zero, add_zero] at h2T1
    calc 2 * st'.offset
        = 2 * T v₀ - 3 * (2 * T v₁) := by rw [ho']; ring
      _ = (3 * v₀ + 1) - 3 * v₁ := by rw [h2T0, h2T1]
      _ = 1 - 3 * st.offset := by rw [hv1]; ring

/-- One-step bound `U(stepOrd st bit) ≤ (3^(armPar0 st bit) / 2) * U(st) + 1` when `st.e₀ ≤ st.e₁`. -/
theorem stepOrd_U_le (w J : ℕ) (st : ArmState) (bit : Bool) (hle : st.e₀ ≤ st.e₁) :
    (stepOrd w J st bit).U ≤ ((3 : ℝ) ^ armPar0 w J st bit / 2) * st.U + 1 := by
  set a' := armPar0 w J st bit
  set c' := armPar1 w J st bit
  set st' := stepOrd w J st bit
  obtain ⟨hcase1, hcase2⟩ := stepOrd_offset_le w J st bit hle
  have hg : st.grade = st.e₁ - st.e₀ := by unfold ArmState.grade; rw [ite_eq_left hle]
  by_cases hle' : st'.e₀ ≤ st'.e₁
  · have heq : 2 * st'.offset = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ) :=
      hcase1 hle'
    have hg' : st'.grade = st'.e₁ - st'.e₀ := by unfold ArmState.grade; rw [ite_eq_left hle']
    have hst'e0 : st'.e₀ = st.e₀ + a' := rfl
    have hst'e1 : st'.e₁ = st.e₁ + c' := rfl
    have hexp : st'.grade + a' = st.grade + c' := by omega
    have h3pos : (0 : ℝ) < (3 : ℝ) ^ st'.grade := by positivity
    have h3pos0 : (0 : ℝ) < (3 : ℝ) ^ st.grade := by positivity
    have habs_int : |(2 * st'.offset : ℝ)| ≤
        (3 : ℝ) ^ c' * |(st.offset : ℝ)| + |(c' : ℝ) - (3 : ℝ) ^ st'.grade * (a' : ℝ)| := by
      have hcast : (2 * st'.offset : ℝ) =
          (3 : ℝ) ^ c' * (st.offset : ℝ) + ((c' : ℝ) - (3 : ℝ) ^ st'.grade * (a' : ℝ)) := by
        have h := congrArg (Int.cast : ℤ → ℝ) heq
        push_cast at h
        linarith
      rw [hcast]
      calc |(3 : ℝ) ^ c' * (st.offset : ℝ) + ((c' : ℝ) - (3 : ℝ) ^ st'.grade * (a' : ℝ))|
          ≤ |(3 : ℝ) ^ c' * (st.offset : ℝ)| + |(c' : ℝ) - (3 : ℝ) ^ st'.grade * (a' : ℝ)| :=
            abs_add_le _ _
        _ = (3 : ℝ) ^ c' * |(st.offset : ℝ)| + |(c' : ℝ) - (3 : ℝ) ^ st'.grade * (a' : ℝ)| := by
            rw [abs_mul, abs_of_nonneg (by positivity)]
    have hrem : |(c' : ℝ) - (3 : ℝ) ^ st'.grade * (a' : ℝ)| ≤ (3 : ℝ) ^ st'.grade := by
      have h3ge1 : (1 : ℝ) ≤ (3 : ℝ) ^ st'.grade := one_le_pow₀ (by norm_num)
      have ha_cases : a' = 0 ∨ a' = 1 := by have := armPar0_le_one w J st bit; omega
      have hc_cases : c' = 0 ∨ c' = 1 := by have := armPar1_le_one w J st bit; omega
      rcases ha_cases with ha0 | ha1 <;> rcases hc_cases with hc0 | hc1
      · simp [ha0, hc0, h3pos.le]
      · simp [ha0, hc1, h3ge1]
      · simp [ha1, hc0, abs_of_nonneg h3pos.le]
      · simp only [ha1, hc1, Nat.cast_one, mul_one]
        rw [abs_of_nonpos (by linarith)]
        linarith
    have h2abs : |(2 * st'.offset : ℝ)| = 2 * (st'.offset.natAbs : ℝ) := by
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), natAbs_cast_real]
    have hpow_rel : (3 : ℝ) ^ c' / (3 : ℝ) ^ st'.grade = (3 : ℝ) ^ a' / (3 : ℝ) ^ st.grade := by
      rw [div_eq_div_iff h3pos.ne' h3pos0.ne', ← pow_add, ← pow_add,
        Nat.add_comm c' st.grade, Nat.add_comm a' st'.grade, hexp]
    rw [h2abs, ← natAbs_cast_real st.offset] at habs_int
    have hsum_le : 2 * (st'.offset.natAbs : ℝ) ≤
        (3 : ℝ) ^ c' * (st.offset.natAbs : ℝ) + (3 : ℝ) ^ st'.grade := by linarith
    have hdiv := div_le_div_of_nonneg_right hsum_le
      (show (0 : ℝ) ≤ 2 * (3 : ℝ) ^ st'.grade by positivity)
    have hlhs : 2 * (st'.offset.natAbs : ℝ) / (2 * (3 : ℝ) ^ st'.grade) =
        (st'.offset.natAbs : ℝ) / (3 : ℝ) ^ st'.grade := by
      field_simp [h3pos.ne']
    have hrhs : ((3 : ℝ) ^ c' * (st.offset.natAbs : ℝ) + (3 : ℝ) ^ st'.grade) /
        (2 * (3 : ℝ) ^ st'.grade) =
        ((3 : ℝ) ^ a' / 2) * ((st.offset.natAbs : ℝ) / (3 : ℝ) ^ st.grade) + 1 / 2 := by
      have : ((3 : ℝ) ^ c' * (st.offset.natAbs : ℝ) + (3 : ℝ) ^ st'.grade) /
          (2 * (3 : ℝ) ^ st'.grade) =
          ((3 : ℝ) ^ c' / (3 : ℝ) ^ st'.grade) * (st.offset.natAbs : ℝ) / 2 + 1 / 2 := by
        field_simp [h3pos.ne']
      rw [this, hpow_rel]
      ring
    have hU' : st'.U = (st'.offset.natAbs : ℝ) / (3 : ℝ) ^ st'.grade := rfl
    have hU : st.U = (st.offset.natAbs : ℝ) / (3 : ℝ) ^ st.grade := rfl
    change st'.U ≤ ((3 : ℝ) ^ a' / 2) * st.U + 1
    rw [hU', hU]
    linarith
  · have hlt' : st'.e₁ < st'.e₀ := by omega
    obtain ⟨heq, ha1, _, hg', ho2⟩ := hcase2 hlt'
    have hg0 : st.grade = 0 := by omega
    have hcast : 2 * (st'.offset : ℝ) = 1 - 3 * (st.offset : ℝ) := by
      have h := congrArg (Int.cast : ℤ → ℝ) ho2
      push_cast at h; exact h
    have habs : 2 * (st'.offset.natAbs : ℝ) ≤ 1 + 3 * (st.offset.natAbs : ℝ) := by
      have h1 : 2 * (st'.offset.natAbs : ℝ) = |2 * (st'.offset : ℝ)| := by
        rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), natAbs_cast_real]
      rw [h1, hcast, sub_eq_add_neg]
      calc |1 + -(3 * (st.offset : ℝ))|
          ≤ |1| + |-(3 * (st.offset : ℝ))| := abs_add_le _ _
        _ = 1 + 3 * (st.offset.natAbs : ℝ) := by
            rw [abs_neg, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1),
              abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3), natAbs_cast_real]
    have ha1' : a' = 1 := ha1
    have hU' : st'.U = (st'.offset.natAbs : ℝ) / (3 : ℝ) ^ st'.grade := rfl
    have hU : st.U = (st.offset.natAbs : ℝ) / (3 : ℝ) ^ st.grade := rfl
    change st'.U ≤ ((3 : ℝ) ^ a' / 2) * st.U + 1
    rw [hU', hU, hg', hg0, ha1', pow_one, pow_zero, div_one]
    have h0 : (0 : ℝ) ≤ (st.offset.natAbs : ℝ) := Nat.cast_nonneg _
    linarith

/-- One-step worst-case bound `U(stepOrd st bit) + 1 ≤ 2 * (U(st) + 1)`. -/
theorem stepOrd_U_worst (w J : ℕ) (st : ArmState) (bit : Bool) :
    (stepOrd w J st bit).U + 1 ≤ 2 * (st.U + 1) := by
  wlog hle : st.e₀ ≤ st.e₁ generalizing st
  · have hle' : st.swap.e₀ ≤ st.swap.e₁ := by dsimp [ArmState.swap]; omega
    have h := this st.swap hle'
    simpa only [stepOrd_swap, ArmState.swap_U] using h
  have h := stepOrd_U_le w J st bit hle
  have ha : ((3 : ℝ) ^ armPar0 w J st bit / 2) ≤ 3 / 2 := by
    have : armPar0 w J st bit ≤ 1 := armPar0_le_one w J st bit
    have hcases : armPar0 w J st bit = 0 ∨ armPar0 w J st bit = 1 := by omega
    rcases hcases with h0 | h1
    · rw [h0]; norm_num
    · rw [h1]; norm_num
  have hU0 : 0 ≤ st.U := st.U_nonneg
  nlinarith

/-- One-step average `√U` contraction: `𝔼[√U'] ≤ ρ * √U + 1`. -/
theorem stepOrd_avg_sqrtU {w : ℕ} (hw : w % 2 = 1) (J : ℕ) (st : ArmState) :
    (Real.sqrt (stepOrd w J st false).U + Real.sqrt (stepOrd w J st true).U) / 2 ≤
      rhoConst * Real.sqrt st.U + 1 := by
  wlog hle : st.e₀ ≤ st.e₁ generalizing st
  · have hle' : st.swap.e₀ ≤ st.swap.e₁ := by dsimp [ArmState.swap]; omega
    have h := this st.swap hle'
    simpa only [stepOrd_swap, ArmState.swap_U] using h
  set p0 := armPar0 w J st false
  set p1 := armPar0 w J st true
  have hs0 : Real.sqrt (stepOrd w J st false).U ≤ Real.sqrt ((3 : ℝ) ^ p0 / 2) * Real.sqrt st.U + 1 := by
    calc Real.sqrt (stepOrd w J st false).U
        ≤ Real.sqrt (((3 : ℝ) ^ p0 / 2) * st.U + 1) :=
          Real.sqrt_le_sqrt (stepOrd_U_le w J st false hle)
      _ ≤ Real.sqrt (((3 : ℝ) ^ p0 / 2) * st.U) + Real.sqrt 1 :=
          sqrt_add_le (mul_nonneg (by positivity) st.U_nonneg) (by norm_num)
      _ = Real.sqrt ((3 : ℝ) ^ p0 / 2) * Real.sqrt st.U + 1 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_one]
  have hs1 : Real.sqrt (stepOrd w J st true).U ≤ Real.sqrt ((3 : ℝ) ^ p1 / 2) * Real.sqrt st.U + 1 := by
    calc Real.sqrt (stepOrd w J st true).U
        ≤ Real.sqrt (((3 : ℝ) ^ p1 / 2) * st.U + 1) :=
          Real.sqrt_le_sqrt (stepOrd_U_le w J st true hle)
      _ ≤ Real.sqrt (((3 : ℝ) ^ p1 / 2) * st.U) + Real.sqrt 1 :=
          sqrt_add_le (mul_nonneg (by positivity) st.U_nonneg) (by norm_num)
      _ = Real.sqrt ((3 : ℝ) ^ p1 / 2) * Real.sqrt st.U + 1 := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_one]
  have hsum_p : p0 + p1 = 1 := armPar0_sum hw J st
  have hsum_coef : (Real.sqrt ((3 : ℝ) ^ p0 / 2) + Real.sqrt ((3 : ℝ) ^ p1 / 2)) / 2 = rhoConst := by
    have hcases : (p0 = 0 ∧ p1 = 1) ∨ (p0 = 1 ∧ p1 = 0) := by omega
    rcases hcases with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · rw [h0, h1, pow_zero, pow_one]; exact half_sqrt_half_add_sqrt_three_halves
    · rw [h0, h1, pow_zero, pow_one, add_comm]; exact half_sqrt_half_add_sqrt_three_halves
  calc (Real.sqrt (stepOrd w J st false).U + Real.sqrt (stepOrd w J st true).U) / 2
      ≤ ((Real.sqrt ((3 : ℝ) ^ p0 / 2) * Real.sqrt st.U + 1) +
         (Real.sqrt ((3 : ℝ) ^ p1 / 2) * Real.sqrt st.U + 1)) / 2 := by linarith
    _ = ((Real.sqrt ((3 : ℝ) ^ p0 / 2) + Real.sqrt ((3 : ℝ) ^ p1 / 2)) / 2) * Real.sqrt st.U + 1 := by
        ring
    _ = rhoConst * Real.sqrt st.U + 1 := by rw [hsum_coef]

/-- One-step average grade difference is zero: each arm takes an odd step with probability `1/2`. -/
theorem stepOrd_avg_ediff {w : ℕ} (hw : w % 2 = 1) (J : ℕ) (st : ArmState) :
    (((stepOrd w J st false).e₁ : ℝ) - ((stepOrd w J st false).e₀ : ℝ) +
     (((stepOrd w J st true).e₁ : ℝ) - ((stepOrd w J st true).e₀ : ℝ))) / 2 =
    (st.e₁ : ℝ) - (st.e₀ : ℝ) := by
  have ha : (armPar0 w J st false : ℝ) + (armPar0 w J st true : ℝ) = 1 := by
    exact_mod_cast armPar0_sum hw J st
  have hc : (armPar1 w J st false : ℝ) + (armPar1 w J st true : ℝ) = 1 := by
    exact_mod_cast armPar1_sum hw J st
  change (((st.e₁ + armPar1 w J st false : ℕ) : ℝ) - ((st.e₀ + armPar0 w J st false : ℕ) : ℝ) +
    (((st.e₁ + armPar1 w J st true : ℕ) : ℝ) - ((st.e₀ + armPar0 w J st true : ℕ) : ℝ))) / 2 =
    (st.e₁ : ℝ) - (st.e₀ : ℝ)
  push_cast
  linarith

/-- Run `t` ordinary steps using the low `t` bits of `a : ℕ`. -/
def runOrd (w J : ℕ) : ℕ → ArmState → ℕ → ArmState
  | 0, st, _ => st
  | t + 1, st, a => runOrd w J t (stepOrd w J st (decide (a % 2 = 1))) (a / 2)

theorem runOrd_mod (w J : ℕ) : ∀ (t : ℕ) (st : ArmState) (a : ℕ),
    runOrd w J t st (a % 2 ^ t) = runOrd w J t st a
  | 0, _, _ => rfl
  | t + 1, st, a => by
    unfold runOrd
    have h1 : (a % 2 ^ (t + 1)) % 2 = a % 2 :=
      Nat.mod_mod_of_dvd a (dvd_pow_self 2 (by omega))
    have h2 : (a % 2 ^ (t + 1)) / 2 = (a / 2) % 2 ^ t := by
      rw [pow_succ', Nat.mod_mul_right_div_self]
    rw [h1, h2, runOrd_mod w J t]

theorem runOrd_add_mul (w J t : ℕ) (st : ArmState) (u a' : ℕ) :
    runOrd w J t st (u + 2 ^ t * a') = runOrd w J t st u := by
  rw [← runOrd_mod w J t st (u + 2 ^ t * a'), Nat.add_mul_mod_self_left, runOrd_mod]

theorem runOrd_swap (w J : ℕ) : ∀ (t : ℕ) (st : ArmState) (a : ℕ),
    runOrd w J t st.swap a = (runOrd w J t st a).swap
  | 0, _, _ => rfl
  | t + 1, st, a => by simp [runOrd, stepOrd_swap, runOrd_swap w J t]

theorem runOrd_e_bounds (w J : ℕ) : ∀ (t : ℕ) (st : ArmState) (a : ℕ),
    st.e₀ ≤ (runOrd w J t st a).e₀ ∧ (runOrd w J t st a).e₀ ≤ st.e₀ + t ∧
    st.e₁ ≤ (runOrd w J t st a).e₁ ∧ (runOrd w J t st a).e₁ ≤ st.e₁ + t
  | 0, _st, _ => by simp [runOrd]
  | t + 1, st, a => by
    unfold runOrd
    have ih := runOrd_e_bounds w J t (stepOrd w J st (decide (a % 2 = 1))) (a / 2)
    have h0 := armPar0_le_one w J st (decide (a % 2 = 1))
    have h1 := armPar1_le_one w J st (decide (a % 2 = 1))
    have he0 : (stepOrd w J st (decide (a % 2 = 1))).e₀ = st.e₀ + armPar0 w J st (decide (a % 2 = 1)) := rfl
    have he1 : (stepOrd w J st (decide (a % 2 = 1))).e₁ = st.e₁ + armPar1 w J st (decide (a % 2 = 1)) := rfl
    rw [he0, he1] at ih
    omega

theorem runOrd_grade_le (w J t : ℕ) (st : ArmState) (a : ℕ) :
    (runOrd w J t st a).grade ≤ st.grade + t := by
  have hb := runOrd_e_bounds w J t st a
  unfold ArmState.grade
  split_ifs <;> omega

theorem runOrd_U_worst (w J : ℕ) : ∀ (t : ℕ) (st : ArmState) (a : ℕ),
    (runOrd w J t st a).U + 1 ≤ (2 : ℝ) ^ t * (st.U + 1)
  | 0, _st, _ => by simp [runOrd]
  | t + 1, st, a => by
    unfold runOrd
    have ih := runOrd_U_worst w J t (stepOrd w J st (decide (a % 2 = 1))) (a / 2)
    have hstep := stepOrd_U_worst w J st (decide (a % 2 = 1))
    have hpow : (2 : ℝ) ^ (t + 1) = (2 : ℝ) ^ t * 2 := pow_succ 2 t
    rw [hpow]
    nlinarith [show (0 : ℝ) ≤ (2 : ℝ) ^ t by positivity]

theorem runOrd_eval₀ (w J : ℕ) : ∀ (t : ℕ) (st : ArmState) (a : ℕ) (y : ℤ),
    (runOrd w J t st a).eval₀ w J y =
      T^[t] (st.eval₀ w J ((2 : ℤ) ^ t * y + ((a % 2 ^ t : ℕ) : ℤ)))
  | 0, _st, _, _ => by simp [runOrd]
  | t + 1, st, a, y => by
    unfold runOrd
    rw [runOrd_eval₀ w J t, Function.iterate_succ_apply, stepOrd_eval₀]
    apply congrArg (T^[t])
    apply congrArg T
    apply congrArg (st.eval₀ w J)
    have hmod : a % 2 ^ (t + 1) = 2 * ((a / 2) % 2 ^ t) + a % 2 := by
      have h1 : a % 2 ^ (t + 1) = 2 * ((a % 2 ^ (t + 1)) / 2) + (a % 2 ^ (t + 1)) % 2 :=
        (Nat.div_add_mod _ 2).symm
      have h2 : (a % 2 ^ (t + 1)) / 2 = (a / 2) % 2 ^ t := by
        rw [pow_succ', Nat.mod_mul_right_div_self]
      have h3 : (a % 2 ^ (t + 1)) % 2 = a % 2 :=
        Nat.mod_mod_of_dvd a (dvd_pow_self 2 (by omega))
      rw [h1, h2, h3]
    have hmodZ : ((a % 2 ^ (t + 1) : ℕ) : ℤ) =
        2 * (((a / 2) % 2 ^ t : ℕ) : ℤ) + ((a % 2 : ℕ) : ℤ) := by
      exact_mod_cast hmod
    have hbit : (if decide (a % 2 = 1) then (1 : ℤ) else 0) = ((a % 2 : ℕ) : ℤ) := by
      by_cases h : a % 2 = 1
      · simp [h]
      · have h0 : a % 2 = 0 := by omega
        simp [h0]
    rw [hbit, hmodZ, pow_succ']
    ring

theorem runOrd_eval₁ (w J : ℕ) (t : ℕ) (st : ArmState) (a : ℕ) (y : ℤ) :
    (runOrd w J t st a).eval₁ w J y =
      T^[t] (st.eval₁ w J ((2 : ℤ) ^ t * y + ((a % 2 ^ t : ℕ) : ℤ))) := by
  have h := runOrd_eval₀ w J t st.swap a y
  rw [runOrd_swap] at h
  exact h

theorem runOrd_succ_even (w J t : ℕ) (st : ArmState) (a' : ℕ) :
    runOrd w J (t + 1) st (2 * a') = runOrd w J t (stepOrd w J st false) a' := by
  conv_lhs => unfold runOrd
  have h1 : decide ((2 * a') % 2 = 1) = false := by simp
  have h2 : (2 * a') / 2 = a' := by omega
  rw [h1, h2]

theorem runOrd_succ_odd (w J t : ℕ) (st : ArmState) (a' : ℕ) :
    runOrd w J (t + 1) st (2 * a' + 1) = runOrd w J t (stepOrd w J st true) a' := by
  conv_lhs => unfold runOrd
  have h1 : decide ((2 * a' + 1) % 2 = 1) = true := by simp
  have h2 : (2 * a' + 1) / 2 = a' := by omega
  rw [h1, h2]

theorem avgPow_runOrd_sqrtU {w : ℕ} (hw : w % 2 = 1) (J : ℕ) :
    ∀ (t : ℕ) (st : ArmState),
      avgPow t (fun a => Real.sqrt (runOrd w J t st a).U) ≤
        rhoConst ^ t * Real.sqrt st.U + (t : ℝ)
  | 0, _st => by simp [avgPow_zero, runOrd]
  | t + 1, st => by
    rw [avgPow_succ]
    simp only [runOrd_succ_even, runOrd_succ_odd]
    have ih0 := avgPow_runOrd_sqrtU hw J t (stepOrd w J st false)
    have ih1 := avgPow_runOrd_sqrtU hw J t (stepOrd w J st true)
    have havg := stepOrd_avg_sqrtU hw J st
    have hr0 : 0 ≤ rhoConst ^ t := pow_nonneg rhoConst_pos.le t
    have hr1 : rhoConst ^ t ≤ 1 := pow_le_one₀ rhoConst_pos.le rhoConst_lt_one.le
    push_cast
    calc (avgPow t (fun a' => Real.sqrt (runOrd w J t (stepOrd w J st false) a').U) +
          avgPow t (fun a' => Real.sqrt (runOrd w J t (stepOrd w J st true) a').U)) / 2
        ≤ ((rhoConst ^ t * Real.sqrt (stepOrd w J st false).U + (t : ℝ)) +
           (rhoConst ^ t * Real.sqrt (stepOrd w J st true).U + (t : ℝ))) / 2 := by linarith
      _ = rhoConst ^ t * ((Real.sqrt (stepOrd w J st false).U +
            Real.sqrt (stepOrd w J st true).U) / 2) + (t : ℝ) := by ring
      _ ≤ rhoConst ^ t * (rhoConst * Real.sqrt st.U + 1) + (t : ℝ) := by nlinarith
      _ = rhoConst ^ (t + 1) * Real.sqrt st.U + rhoConst ^ t + (t : ℝ) := by rw [pow_succ]; ring
      _ ≤ rhoConst ^ (t + 1) * Real.sqrt st.U + ((t : ℝ) + 1) := by linarith

theorem avgPow_runOrd_ediff {w : ℕ} (hw : w % 2 = 1) (J : ℕ) :
    ∀ (t : ℕ) (st : ArmState),
      avgPow t (fun a => ((runOrd w J t st a).e₁ : ℝ) - ((runOrd w J t st a).e₀ : ℝ)) =
        (st.e₁ : ℝ) - (st.e₀ : ℝ)
  | 0, _st => by simp [avgPow_zero, runOrd]
  | t + 1, st => by
    rw [avgPow_succ]
    simp only [runOrd_succ_even, runOrd_succ_odd]
    rw [avgPow_runOrd_ediff hw J t (stepOrd w J st false),
      avgPow_runOrd_ediff hw J t (stepOrd w J st true)]
    exact stepOrd_avg_ediff hw J st

theorem exists_input_for_modWord_arm1 {P Q : AffineForm} (D : DivisionData P Q)
    {J : ℕ} (hJ : 1 ≤ J) :
    ∀ (word : List Bool) (st : ArmState), D.j ≤ st.e₁ →
      ∃ u : ℕ, u < 2 ^ word.length ∧
        ((runOrd D.red.Q₁.a J word.length st u).c₁ : ZMod D.M) =
          applyModWord D.M word (st.c₁ : ZMod D.M)
  | [], _st, _ => ⟨0, by norm_num, rfl⟩
  | bit_target :: bs, st, he1 => by
    let w := D.red.Q₁.a
    let S₁ : ℕ := w ^ J * 3 ^ st.e₁
    have hS₁_odd : (S₁ : ℤ) % 2 = 1 := by
      exact_mod_cast slope_odd D.red.hQ₁_odd J st.e₁
    have hM_dvd_S₁ : D.M ∣ S₁ := by
      rw [D.hM_def]
      have h1 : 3 ^ D.j ∣ 3 ^ st.e₁ := pow_dvd_pow 3 he1
      have h2 : w ∣ w ^ J := dvd_pow_self w (by omega)
      calc 3 ^ D.j * w = w * 3 ^ D.j := mul_comm _ _
        _ ∣ w ^ J * 3 ^ st.e₁ := Nat.mul_dvd_mul h2 h1
    let u₀ : ℕ := if decide (st.c₁ % 2 ≠ 0) = bit_target then 0 else 1
    let b_step : Bool := decide (u₀ = 1)
    let v₁ : ℤ := (S₁ : ℤ) * (if b_step then 1 else 0) + st.c₁
    have hv₁_par : decide (v₁ % 2 ≠ 0) = bit_target := by
      dsimp [v₁, b_step, u₀]
      cases bit_target
      · by_cases hc : st.c₁ % 2 = 0
        · simp [hc]
        · have hc1 : st.c₁ % 2 = 1 := by omega
          simp only [hc1, one_ne_zero, not_false_eq_true, decide_true, Bool.true_eq_false,
            ↓reduceIte, mul_one]
          have : ((S₁ : ℤ) + st.c₁) % 2 = 0 := by omega
          simp [this]
      · by_cases hc : st.c₁ % 2 = 0
        · simp only [hc, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte,
            decide_true, mul_one]
          have : ((S₁ : ℤ) + st.c₁) % 2 = 1 := by omega
          simp [this]
        · simp [hc]
    have hv₁_mod : (v₁ : ZMod D.M) = (st.c₁ : ZMod D.M) := by
      dsimp [v₁]
      obtain ⟨k, hk⟩ := hM_dvd_S₁
      have hS₁0 : ((S₁ : ℤ) : ZMod D.M) = 0 := by
        rw [hk]; push_cast; simp
      rw [Int.cast_add, Int.cast_mul, hS₁0, zero_mul, zero_add]
    let st' := stepOrd w J st b_step
    have hst'_c1 : (st'.c₁ : ZMod D.M) = modStep D.M bit_target (st.c₁ : ZMod D.M) := by
      change ((T v₁ : ℤ) : ZMod D.M) = modStep D.M bit_target (st.c₁ : ZMod D.M)
      rw [T_cast_zmod D.hM_odd, hv₁_par, hv₁_mod]
    have he1' : D.j ≤ st'.e₁ := by
      change D.j ≤ st.e₁ + armPar1 w J st b_step; omega
    obtain ⟨a', ha'_lt, ha'_eq⟩ := exists_input_for_modWord_arm1 D hJ bs st' he1'
    let u : ℕ := u₀ + 2 * a'
    refine ⟨u, ?_, ?_⟩
    · have hu₀_lt : u₀ < 2 := by dsimp [u₀]; split_ifs <;> omega
      rw [List.length_cons, pow_succ']
      omega
    · have hu_mod : u % 2 = u₀ := by dsimp [u, u₀]; split_ifs <;> omega
      have hu_div : u / 2 = a' := by dsimp [u, u₀]; split_ifs <;> omega
      change ((runOrd w J (bs.length + 1) st u).c₁ : ZMod D.M) = _
      conv_lhs => unfold runOrd
      rw [hu_mod, hu_div]
      change ((runOrd w J bs.length st' a').c₁ : ZMod D.M) =
        applyModWord D.M bs (modStep D.M bit_target (st.c₁ : ZMod D.M))
      rw [ha'_eq, hst'_c1]

def canDivArm1 {P Q : AffineForm} (D : DivisionData P Q) (L₀ : ℕ)
    (st_entry st_after : ArmState) : Bool :=
  decide (st_entry.e₀ + L₀ + D.j < st_entry.e₁ ∧ (D.M : ℤ) ∣ st_after.c₁ - D.r₀)

def canDivArm0 {P Q : AffineForm} (D : DivisionData P Q) (L₀ : ℕ)
    (st_entry st_after : ArmState) : Bool :=
  decide (st_entry.e₁ + L₀ + D.j < st_entry.e₀ ∧ (D.M : ℤ) ∣ st_after.c₀ - D.r₀)

def applyDiv {P Q : AffineForm} (D : DivisionData P Q) (L₀ : ℕ)
    (st_entry st_after : ArmState) : ArmState :=
  if canDivArm1 D L₀ st_entry st_after then
    { st_after with e₁ := st_after.e₁ - D.j, c₁ := (st_after.c₁ - D.b₀) / (3 : ℤ) ^ D.j }
  else if canDivArm0 D L₀ st_entry st_after then
    { st_after with e₀ := st_after.e₀ - D.j, c₀ := (st_after.c₀ - D.b₀) / (3 : ℤ) ^ D.j }
  else
    st_after

def usualBlock {P Q : AffineForm} (D : DivisionData P Q) (L₀ J : ℕ)
    (st : ArmState) (u : ℕ) : ArmState :=
  applyDiv D L₀ st (runOrd D.red.Q₁.a J L₀ st u)

theorem applyDiv_swap {P Q : AffineForm} (D : DivisionData P Q) (L₀ : ℕ)
    (st_entry st_after : ArmState) :
    applyDiv D L₀ st_entry.swap st_after.swap = (applyDiv D L₀ st_entry st_after).swap := by
  unfold applyDiv canDivArm1 canDivArm0 ArmState.swap
  dsimp only
  by_cases h1 : st_entry.e₀ + L₀ + D.j < st_entry.e₁ ∧ (D.M : ℤ) ∣ st_after.c₁ - D.r₀
  · have h0 : ¬ (st_entry.e₁ + L₀ + D.j < st_entry.e₀ ∧ (D.M : ℤ) ∣ st_after.c₀ - D.r₀) := by
      omega
    simp [h1, h0]
  · by_cases h0 : st_entry.e₁ + L₀ + D.j < st_entry.e₀ ∧ (D.M : ℤ) ∣ st_after.c₀ - D.r₀
    · simp [h1, h0]
    · simp [h1, h0]

theorem usualBlock_swap {P Q : AffineForm} (D : DivisionData P Q) (L₀ J : ℕ)
    (st : ArmState) (u : ℕ) :
    usualBlock D L₀ J st.swap u = (usualBlock D L₀ J st u).swap := by
  unfold usualBlock
  rw [runOrd_swap, applyDiv_swap]

theorem applyDiv_sqrtU_le {P Q : AffineForm} (D : DivisionData P Q) (L₀ J : ℕ)
    (st : ArmState) (u : ℕ) :
    Real.sqrt (usualBlock D L₀ J st u).U ≤
      Real.sqrt (runOrd D.red.Q₁.a J L₀ st u).U + Real.sqrt (D.b₀.natAbs : ℝ) := by
  wlog hle : st.e₀ ≤ st.e₁ generalizing st
  · have hle' : st.swap.e₀ ≤ st.swap.e₁ := by dsimp [ArmState.swap]; omega
    have h := this st.swap hle'
    simpa only [usualBlock_swap, runOrd_swap, ArmState.swap_U] using h
  set st_a := runOrd D.red.Q₁.a J L₀ st u with hst_a
  unfold usualBlock applyDiv
  rw [← hst_a]
  have hnot0 : canDivArm0 D L₀ st st_a = false := by
    unfold canDivArm0; simp [show ¬ (st.e₁ + L₀ + D.j < st.e₀) by omega]
  by_cases h1 : canDivArm1 D L₀ st st_a = true
  · rw [ite_eq_left h1]
    unfold canDivArm1 at h1
    simp only [decide_eq_true_eq] at h1
    obtain ⟨hgrade, hdvdM⟩ := h1
    have hbounds : st.e₀ ≤ st_a.e₀ ∧ st_a.e₀ ≤ st.e₀ + L₀ ∧
        st.e₁ ≤ st_a.e₁ ∧ st_a.e₁ ≤ st.e₁ + L₀ := runOrd_e_bounds D.red.Q₁.a J L₀ st u
    have hgt : st_a.e₀ + D.j < st_a.e₁ := by omega
    have hdvd3j : (3 : ℤ) ^ D.j ∣ st_a.c₁ - D.b₀ := (D.div_step_identities hdvdM).1
    set st_d : ArmState :=
      { st_a with e₁ := st_a.e₁ - D.j, c₁ := (st_a.c₁ - D.b₀) / (3 : ℤ) ^ D.j }
    have hg_a : st_a.grade = st_a.e₁ - st_a.e₀ := by
      unfold ArmState.grade; rw [ite_eq_left (by omega)]
    have hg_d : st_d.grade = st_a.grade - D.j := by
      conv_lhs => unfold ArmState.grade
      dsimp [st_d]; rw [ite_eq_left (by omega), hg_a]; omega
    have ho_a : st_a.offset = st_a.c₁ - (3 : ℤ) ^ st_a.grade * st_a.c₀ := by
      unfold ArmState.offset; rw [ite_eq_left (by omega), ← hg_a]
    have ho_d : (3 : ℤ) ^ D.j * st_d.offset = st_a.offset - D.b₀ := by
      have hst_d_off : st_d.offset =
          (st_a.c₁ - D.b₀) / (3 : ℤ) ^ D.j - (3 : ℤ) ^ (st_a.grade - D.j) * st_a.c₀ := by
        unfold ArmState.offset; dsimp [st_d]; rw [ite_eq_left (by omega)]
        rw [show st_a.e₁ - D.j - st_a.e₀ = st_a.grade - D.j by omega]
      rw [hst_d_off, mul_sub, Int.mul_ediv_cancel' hdvd3j, ← mul_assoc, ← pow_add,
        Nat.add_sub_of_le (by omega : D.j ≤ st_a.grade), ho_a]
      ring
    have hU_le : st_d.U ≤ st_a.U + (D.b₀.natAbs : ℝ) := by
      unfold ArmState.U
      have h3a : (3 : ℝ) ^ st_a.grade = (3 : ℝ) ^ D.j * (3 : ℝ) ^ st_d.grade := by
        rw [← pow_add, hg_d, Nat.add_sub_of_le (by omega : D.j ≤ st_a.grade)]
      have h3pos : (0 : ℝ) < (3 : ℝ) ^ D.j := by positivity
      have h3dpos : (0 : ℝ) < (3 : ℝ) ^ st_d.grade := by positivity
      have h3apos : (0 : ℝ) < (3 : ℝ) ^ st_a.grade := by positivity
      have habs : (3 : ℝ) ^ D.j * (st_d.offset.natAbs : ℝ) ≤
          (st_a.offset.natAbs : ℝ) + (D.b₀.natAbs : ℝ) := by
        have hc : (3 : ℝ) ^ D.j * (st_d.offset : ℝ) = (st_a.offset : ℝ) - (D.b₀ : ℝ) := by
          have := congrArg (Int.cast : ℤ → ℝ) ho_d
          push_cast at this; exact this
        rw [natAbs_cast_real, natAbs_cast_real, natAbs_cast_real]
        calc (3 : ℝ) ^ D.j * |(st_d.offset : ℝ)|
            = |(3 : ℝ) ^ D.j * (st_d.offset : ℝ)| := by
                rw [abs_mul, abs_of_nonneg h3pos.le]
          _ = |(st_a.offset : ℝ) - (D.b₀ : ℝ)| := by rw [hc]
          _ ≤ |(st_a.offset : ℝ)| + |(D.b₀ : ℝ)| := abs_sub _ _
      have hdiv := div_le_div_of_nonneg_right habs h3apos.le
      have hlhs : (3 : ℝ) ^ D.j * (st_d.offset.natAbs : ℝ) / (3 : ℝ) ^ st_a.grade =
          (st_d.offset.natAbs : ℝ) / (3 : ℝ) ^ st_d.grade := by
        rw [h3a]; field_simp [h3pos.ne', h3dpos.ne']
      rw [hlhs, add_div] at hdiv
      have hb_le : (D.b₀.natAbs : ℝ) / (3 : ℝ) ^ st_a.grade ≤ (D.b₀.natAbs : ℝ) :=
        div_le_self (Nat.cast_nonneg _) (one_le_pow₀ (by norm_num))
      linarith
    calc Real.sqrt st_d.U
        ≤ Real.sqrt (st_a.U + (D.b₀.natAbs : ℝ)) := Real.sqrt_le_sqrt hU_le
      _ ≤ Real.sqrt st_a.U + Real.sqrt (D.b₀.natAbs : ℝ) :=
          sqrt_add_le st_a.U_nonneg (Nat.cast_nonneg _)
  · rw [ite_eq_right h1, hnot0, ite_eq_right (by decide)]
    linarith [Real.sqrt_nonneg (D.b₀.natAbs : ℝ)]

/-- Grade contraction for a usual block when `st.grade > L₀ + D.j`. -/
theorem usualBlock_avg_exp_high {P Q : AffineForm} (D : DivisionData P Q)
    {L₀ : ℕ} (hL₀ : 1 ≤ L₀)
    (hreach : ∀ x : ZMod D.M, ∃ w : List Bool, w.length = L₀ ∧ applyModWord D.M w x = (D.r₀ : ZMod D.M))
    {J : ℕ} (hJ : 1 ≤ J) (st : ArmState)
    (he0 : D.j ≤ st.e₀) (he1 : D.j ≤ st.e₁) (hhi : L₀ + D.j < st.grade) :
    let D_bound : ℕ := L₀ + D.j
    let δ : ℝ := (D.j : ℝ) / (4 * ((2 ^ L₀ : ℕ) : ℝ) * ((D_bound : ℝ) ^ 2))
    let lam_h : ℝ := 1 - (1 / 2) * δ * ((D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ))
    avgPow L₀ (fun u => Real.exp (δ * ((usualBlock D L₀ J st u).grade : ℝ))) ≤
      lam_h * Real.exp (δ * (st.grade : ℝ)) := by
  dsimp only
  wlog hle : st.e₀ ≤ st.e₁ generalizing st
  · have hle' : st.swap.e₀ ≤ st.swap.e₁ := by dsimp [ArmState.swap]; omega
    have h := this st.swap he1 he0 (by rwa [ArmState.swap_grade]) hle'
    simpa only [usualBlock_swap, ArmState.swap_grade] using h
  set D_bound : ℕ := L₀ + D.j
  set δ : ℝ := (D.j : ℝ) / (4 * ((2 ^ L₀ : ℕ) : ℝ) * ((D_bound : ℝ) ^ 2))
  set lam_h : ℝ := 1 - (1 / 2) * δ * ((D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ))
  have hDpos : (0 : ℝ) < (D_bound : ℝ) := by
    have : 1 ≤ D_bound := by dsimp [D_bound]; omega
    exact_mod_cast this
  have hjpos : (0 : ℝ) < (D.j : ℝ) := by exact_mod_cast D.hj
  have h2Lpos : (0 : ℝ) < ((2 ^ L₀ : ℕ) : ℝ) := by positivity
  have hδ_pos : 0 < δ := by dsimp [δ]; positivity
  have hδD_le : δ * (D_bound : ℝ) ≤ 1 / 2 := by
    dsimp [δ]
    have h1 : (D.j : ℝ) ≤ (D_bound : ℝ) := by exact_mod_cast (show D.j ≤ D_bound by omega)
    have h2 : (2 : ℝ) ≤ ((2 ^ L₀ : ℕ) : ℝ) := by
      have : 2 ≤ 2 ^ L₀ := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ L₀ := Nat.pow_le_pow_right (by omega) hL₀
      exact_mod_cast this
    rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  have hg_st : st.grade = st.e₁ - st.e₀ := by unfold ArmState.grade; rw [ite_eq_left hle]
  have hstrict : st.e₀ + L₀ + D.j < st.e₁ := by omega
  let hit (u : ℕ) : ℝ :=
    if (D.M : ℤ) ∣ (runOrd D.red.Q₁.a J L₀ st u).c₁ - D.r₀ then 1 else 0
  let Δ (u : ℕ) : ℝ :=
    (((runOrd D.red.Q₁.a J L₀ st u).e₁ : ℝ) - ((runOrd D.red.Q₁.a J L₀ st u).e₀ : ℝ) -
      ((st.e₁ : ℝ) - (st.e₀ : ℝ))) - (D.j : ℝ) * hit u
  have hgrade_eq : ∀ u : ℕ, ((usualBlock D L₀ J st u).grade : ℝ) = (st.grade : ℝ) + Δ u := by
    intro u
    set st_a := runOrd D.red.Q₁.a J L₀ st u with hst_a
    have hb : st.e₀ ≤ st_a.e₀ ∧ st_a.e₀ ≤ st.e₀ + L₀ ∧
        st.e₁ ≤ st_a.e₁ ∧ st_a.e₁ ≤ st.e₁ + L₀ := runOrd_e_bounds D.red.Q₁.a J L₀ st u
    have hnot0 : canDivArm0 D L₀ st st_a = false := by
      unfold canDivArm0; simp [show ¬ (st.e₁ + L₀ + D.j < st.e₀) by omega]
    unfold usualBlock applyDiv
    rw [← hst_a]
    by_cases hdiv : (D.M : ℤ) ∣ st_a.c₁ - D.r₀
    · have hcan1 : canDivArm1 D L₀ st st_a = true := by
        unfold canDivArm1; simp [hstrict, hdiv]
      rw [ite_eq_left hcan1]
      conv_lhs => unfold ArmState.grade
      dsimp only
      rw [ite_eq_left (by omega)]
      have hcast1 : ((st_a.e₁ - D.j - st_a.e₀ : ℕ) : ℝ) =
          (st_a.e₁ : ℝ) - (D.j : ℝ) - (st_a.e₀ : ℝ) := by
        have h2 : D.j ≤ st_a.e₁ := by omega
        have h3 : st_a.e₀ ≤ st_a.e₁ - D.j := by omega
        rw [Nat.cast_sub h3, Nat.cast_sub h2]
      have hcast2 : (st.grade : ℝ) = (st.e₁ : ℝ) - (st.e₀ : ℝ) := by
        rw [hg_st, Nat.cast_sub hle]
      rw [hcast1, hcast2]
      dsimp [Δ, hit]
      rw [← hst_a, ite_eq_left hdiv]
      ring
    · have hcan1 : canDivArm1 D L₀ st st_a = false := by
        unfold canDivArm1; simp [hdiv]
      rw [ite_eq_right (by simp [hcan1]), hnot0, ite_eq_right (by decide)]
      conv_lhs => unfold ArmState.grade
      rw [ite_eq_left (by omega)]
      have hcast1 : ((st_a.e₁ - st_a.e₀ : ℕ) : ℝ) = (st_a.e₁ : ℝ) - (st_a.e₀ : ℝ) :=
        Nat.cast_sub (by omega)
      have hcast2 : (st.grade : ℝ) = (st.e₁ : ℝ) - (st.e₀ : ℝ) := by
        rw [hg_st, Nat.cast_sub hle]
      rw [hcast1, hcast2]
      dsimp [Δ, hit]
      rw [← hst_a, ite_eq_right hdiv]
      ring
  have hΔ_bound : ∀ u : ℕ, |Δ u| ≤ (D_bound : ℝ) := by
    intro u
    set st_a := runOrd D.red.Q₁.a J L₀ st u with hst_a
    have hb : st.e₀ ≤ st_a.e₀ ∧ st_a.e₀ ≤ st.e₀ + L₀ ∧
        st.e₁ ≤ st_a.e₁ ∧ st_a.e₁ ≤ st.e₁ + L₀ := runOrd_e_bounds D.red.Q₁.a J L₀ st u
    have hord_le : |(st_a.e₁ : ℝ) - (st_a.e₀ : ℝ) - ((st.e₁ : ℝ) - (st.e₀ : ℝ))| ≤ (L₀ : ℝ) := by
      rw [abs_le]
      have h1 : (st.e₀ : ℝ) ≤ (st_a.e₀ : ℝ) := by exact_mod_cast hb.1
      have h2 : (st_a.e₀ : ℝ) ≤ (st.e₀ : ℝ) + (L₀ : ℝ) := by exact_mod_cast hb.2.1
      have h3 : (st.e₁ : ℝ) ≤ (st_a.e₁ : ℝ) := by exact_mod_cast hb.2.2.1
      have h4 : (st_a.e₁ : ℝ) ≤ (st.e₁ : ℝ) + (L₀ : ℝ) := by exact_mod_cast hb.2.2.2
      constructor <;> linarith
    have hhit_le : |(D.j : ℝ) * hit u| ≤ (D.j : ℝ) := by
      dsimp [hit]
      split_ifs
      · rw [mul_one, abs_of_nonneg hjpos.le]
      · simp [hjpos.le]
    calc |Δ u|
        ≤ |(st_a.e₁ : ℝ) - (st_a.e₀ : ℝ) - ((st.e₁ : ℝ) - (st.e₀ : ℝ))| + |(D.j : ℝ) * hit u| :=
          abs_sub _ _
      _ ≤ (L₀ : ℝ) + (D.j : ℝ) := add_le_add hord_le hhit_le
      _ = (D_bound : ℝ) := by dsimp [D_bound]; push_cast; rfl
  have hexp_pt : ∀ u : ℕ, Real.exp (δ * Δ u) ≤ 1 + δ * Δ u + 2 * δ ^ 2 * (D_bound : ℝ) ^ 2 := by
    intro u
    have hΔu : δ * Δ u ≤ 1 / 2 := by
      have := (abs_le.mp (hΔ_bound u)).2
      nlinarith
    have hsq : (δ * Δ u) ^ 2 ≤ δ ^ 2 * (D_bound : ℝ) ^ 2 := by
      rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg δ)
      have := abs_le.mp (hΔ_bound u)
      nlinarith
    have h1 := exp_le_one_add_add_two_sq hΔu
    linarith
  have hhit_avg : 1 / ((2 ^ L₀ : ℕ) : ℝ) ≤ avgPow L₀ hit := by
    obtain ⟨w_reach, hw_len, hw_eq⟩ := hreach (st.c₁ : ZMod D.M)
    obtain ⟨u_star, hu_lt, hu_eq⟩ := exists_input_for_modWord_arm1 D hJ w_reach st he1
    rw [hw_len] at hu_lt hu_eq
    have hdvd_star : (D.M : ℤ) ∣ (runOrd D.red.Q₁.a J L₀ st u_star).c₁ - D.r₀ := by
      rw [hw_eq] at hu_eq
      have h0 : (((runOrd D.red.Q₁.a J L₀ st u_star).c₁ - D.r₀ : ℤ) : ZMod D.M) = 0 := by
        rw [Int.cast_sub, hu_eq, sub_self]
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
    have hstar_one : hit u_star = 1 := by dsimp [hit]; rw [ite_eq_left hdvd_star]
    unfold avgPow
    apply div_le_div_of_nonneg_right _ h2Lpos.le
    calc (1 : ℝ) = hit u_star := hstar_one.symm
      _ ≤ ∑ u ∈ Finset.range (2 ^ L₀), hit u := by
          apply Finset.single_le_sum (fun u _ => by dsimp [hit]; split_ifs <;> norm_num)
          exact Finset.mem_range.mpr hu_lt
  have hΔ_avg : avgPow L₀ Δ ≤ -(D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ) := by
    have hfun : Δ = fun u =>
        (((runOrd D.red.Q₁.a J L₀ st u).e₁ : ℝ) - ((runOrd D.red.Q₁.a J L₀ st u).e₀ : ℝ)) +
        (-((st.e₁ : ℝ) - (st.e₀ : ℝ)) + (-(D.j : ℝ)) * hit u) := by
      funext u; dsimp [Δ]; ring
    have hrew : avgPow L₀ Δ =
        (avgPow L₀ (fun u => ((runOrd D.red.Q₁.a J L₀ st u).e₁ : ℝ) -
            ((runOrd D.red.Q₁.a J L₀ st u).e₀ : ℝ)) - ((st.e₁ : ℝ) - (st.e₀ : ℝ))) -
        (D.j : ℝ) * avgPow L₀ hit := by
      rw [hfun, avgPow_add, avgPow_add, avgPow_const, avgPow_const_mul]
      ring
    rw [hrew, avgPow_runOrd_ediff D.red.hQ₁_odd J L₀ st, sub_self, zero_sub]
    have hmul := mul_le_mul_of_nonneg_left hhit_avg hjpos.le
    rw [mul_one_div] at hmul
    rw [neg_div]
    linarith
  have hfactor : avgPow L₀ (fun u => Real.exp (δ * Δ u)) ≤ lam_h := by
    have h1 := avgPow_mono (N := L₀) (fun u _ => hexp_pt u)
    have h2 : avgPow L₀ (fun u => 1 + δ * Δ u + 2 * δ ^ 2 * (D_bound : ℝ) ^ 2) =
        1 + δ * avgPow L₀ Δ + 2 * δ ^ 2 * (D_bound : ℝ) ^ 2 := by
      have hrew : (fun u => 1 + δ * Δ u + 2 * δ ^ 2 * (D_bound : ℝ) ^ 2) =
          (fun u => (1 + 2 * δ ^ 2 * (D_bound : ℝ) ^ 2) + δ * Δ u) := by funext u; ring
      rw [hrew, avgPow_add, avgPow_const, avgPow_const_mul]
      ring
    rw [h2] at h1
    have h3 : 2 * δ ^ 2 * (D_bound : ℝ) ^ 2 = (1 / 2) * δ * ((D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ)) := by
      dsimp [δ]
      field_simp [h2Lpos.ne', hDpos.ne']
      ring
    have h4 : δ * avgPow L₀ Δ ≤ -δ * ((D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ)) := by
      have := mul_le_mul_of_nonneg_left hΔ_avg hδ_pos.le
      have hneg : δ * (-(D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ)) =
          -δ * ((D.j : ℝ) / ((2 ^ L₀ : ℕ) : ℝ)) := by ring
      linarith
    dsimp [lam_h]
    linarith
  have hpull : avgPow L₀ (fun u => Real.exp (δ * ((usualBlock D L₀ J st u).grade : ℝ))) =
      Real.exp (δ * (st.grade : ℝ)) * avgPow L₀ (fun u => Real.exp (δ * Δ u)) := by
    rw [← avgPow_const_mul]
    congr 1; ext u
    rw [hgrade_eq u, mul_add, Real.exp_add]
  rw [hpull, mul_comm]
  exact mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le

/-- Pure relative step on `(h, b') : ℕ × ℤ` corresponding to Hart's two-bullet merger rule. -/
def relMergeStep (p : ℕ × ℤ) : ℕ × ℤ :=
  match p.1 with
  | 0 =>
    if p.2 = 0 then (0, 0)
    else if (p.2.natAbs : ℤ) % 2 = 0 then (0, (p.2.natAbs : ℤ) / 2)
    else (1, (3 * (p.2.natAbs : ℤ) + 1) / 2)
  | h + 1 =>
    if p.2 = 0 then (h + 1, (1 - (3 : ℤ) ^ (h + 1)) / 2)
    else if p.2 % 2 = 0 then (h + 1, p.2 / 2)
    else (h, (p.2 - (3 : ℤ) ^ h) / 2)

theorem relMergeStep_zero_zero : relMergeStep (0, 0) = (0, 0) := rfl

theorem relMergeStep_iter_zero_zero (k : ℕ) : relMergeStep^[k] (0, 0) = (0, 0) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, relMergeStep_zero_zero, ih]

theorem relMergeStep_reach_odd (h : ℕ) : ∀ (n : ℕ) (b : ℤ), b.natAbs = n → b ≠ 0 →
    ∃ k : ℕ, ∃ b_odd : ℤ, b_odd % 2 ≠ 0 ∧ relMergeStep^[k] (h + 1, b) = (h + 1, b_odd) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro b hbn hbne
    by_cases hev : b % 2 = 0
    · have hstep : relMergeStep (h + 1, b) = (h + 1, b / 2) := by
        unfold relMergeStep; dsimp only; rw [ite_eq_right hbne, ite_eq_left hev]
      have hb2_ne : b / 2 ≠ 0 := by omega
      have hb2_lt : (b / 2).natAbs < n := by omega
      obtain ⟨k, b_odd, hodd, hk⟩ := ih (b / 2).natAbs hb2_lt (b / 2) rfl hb2_ne
      refine ⟨k + 1, b_odd, hodd, ?_⟩
      rw [Function.iterate_succ_apply, hstep, hk]
    · exact ⟨0, b, hev, rfl⟩

theorem relMergeStep_reach_odd_pos : ∀ (n : ℕ), 1 ≤ n →
    ∃ k : ℕ, ∃ d : ℕ, 1 ≤ d ∧ d ≤ n ∧ d % 2 = 1 ∧
      relMergeStep^[k] (1, (n : ℤ)) = (1, (d : ℤ)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn
    by_cases hev : n % 2 = 0
    · have hstep : relMergeStep (1, (n : ℤ)) = (1, ((n / 2 : ℕ) : ℤ)) := by
        unfold relMergeStep; dsimp only
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]
        rfl
      have hpos : 1 ≤ n / 2 := by omega
      have hlt : n / 2 < n := by omega
      obtain ⟨k, d, hd1, hdle, hdodd, hk⟩ := ih (n / 2) hlt hpos
      refine ⟨k + 1, d, hd1, by omega, hdodd, ?_⟩
      rw [Function.iterate_succ_apply, hstep, hk]
    · exact ⟨0, n, hn, le_refl n, by omega, rfl⟩

theorem relMergeStep_decrease_grade (h : ℕ) (b : ℤ) :
    ∃ k : ℕ, ∃ b' : ℤ, relMergeStep^[k] (h + 1, b) = (h, b') := by
  by_cases hb0 : b = 0
  · subst hb0
    have hstep0 : relMergeStep (h + 1, 0) = (h + 1, (1 - (3 : ℤ) ^ (h + 1)) / 2) := rfl
    have hne : (1 - (3 : ℤ) ^ (h + 1)) / 2 ≠ 0 := by
      have h3 : (3 : ℤ) ≤ (3 : ℤ) ^ (h + 1) := by
        calc (3 : ℤ) = (3 : ℤ) ^ 1 := by norm_num
          _ ≤ (3 : ℤ) ^ (h + 1) := pow_le_pow_right₀ (by norm_num) (by omega)
      omega
    obtain ⟨k, b_odd, hodd, hk⟩ :=
      relMergeStep_reach_odd h ((1 - (3 : ℤ) ^ (h + 1)) / 2).natAbs _ rfl hne
    have hodd_ne : b_odd ≠ 0 := by intro h0; subst h0; simp at hodd
    have hstep1 : relMergeStep (h + 1, b_odd) = (h, (b_odd - (3 : ℤ) ^ h) / 2) := by
      unfold relMergeStep; dsimp only; rw [ite_eq_right hodd_ne, ite_eq_right hodd]
    refine ⟨k + 2, (b_odd - (3 : ℤ) ^ h) / 2, ?_⟩
    rw [show k + 2 = (k + 1) + 1 by omega, Function.iterate_succ_apply, hstep0,
      Function.iterate_succ_apply', hk, hstep1]
  · obtain ⟨k, b_odd, hodd, hk⟩ := relMergeStep_reach_odd h b.natAbs b rfl hb0
    have hodd_ne : b_odd ≠ 0 := by intro h0; subst h0; simp at hodd
    have hstep1 : relMergeStep (h + 1, b_odd) = (h, (b_odd - (3 : ℤ) ^ h) / 2) := by
      unfold relMergeStep; dsimp only; rw [ite_eq_right hodd_ne, ite_eq_right hodd]
    refine ⟨k + 1, (b_odd - (3 : ℤ) ^ h) / 2, ?_⟩
    rw [Function.iterate_succ_apply', hk, hstep1]

theorem relMergeStep_reach_zero_grade : ∀ (h : ℕ) (b : ℤ),
    ∃ k : ℕ, ∃ b' : ℤ, relMergeStep^[k] (h, b) = (0, b')
  | 0, b => ⟨0, b, rfl⟩
  | h + 1, b => by
    obtain ⟨k₁, b₁, hk₁⟩ := relMergeStep_decrease_grade h b
    obtain ⟨k₂, b₂, hk₂⟩ := relMergeStep_reach_zero_grade h b₁
    refine ⟨k₂ + k₁, b₂, ?_⟩
    rw [Function.iterate_add_apply, hk₁, hk₂]

theorem relMergeStep_from_zero : ∀ (D : ℕ) (b : ℤ), b.natAbs = D →
    ∃ k : ℕ, relMergeStep^[k] (0, b) = (0, 0) := by
  intro D
  induction D using Nat.strong_induction_on with
  | ind D ih =>
    intro b hD
    cases D with
    | zero =>
      have hb0 : b = 0 := Int.natAbs_eq_zero.mp hD
      subst hb0; exact ⟨0, rfl⟩
    | succ m =>
      have hbne : b ≠ 0 := fun h => by subst h; simp at hD
      by_cases hev : (m + 1) % 2 = 0
      · have hstep : relMergeStep (0, b) = (0, (((m + 1 : ℕ) : ℤ) / 2)) := by
          unfold relMergeStep; dsimp only
          rw [ite_eq_right hbne, hD, ite_eq_left (by omega)]
        have hlt : (((m + 1 : ℕ) : ℤ) / 2).natAbs < m + 1 := by omega
        obtain ⟨k, hk⟩ := ih (((m + 1 : ℕ) : ℤ) / 2).natAbs hlt _ rfl
        refine ⟨k + 1, ?_⟩
        rw [Function.iterate_succ_apply, hstep, hk]
      · have hstep : relMergeStep (0, b) = (1, (3 * ((m + 1 : ℕ) : ℤ) + 1) / 2) := by
          unfold relMergeStep; dsimp only
          rw [ite_eq_right hbne, hD, ite_eq_right (by omega)]
        let M : ℕ := (3 * (m + 1) + 1) / 2
        have hM_cast : (M : ℤ) = (3 * ((m + 1 : ℕ) : ℤ) + 1) / 2 := by dsimp [M]
        have hM_pos : 1 ≤ M := by dsimp [M]; omega
        obtain ⟨k₁, d, hd1, hdle, hdodd, hk₁⟩ := relMergeStep_reach_odd_pos M hM_pos
        have hstep2 : relMergeStep (1, (d : ℤ)) = (0, ((d : ℤ) - 1) / 2) := by
          unfold relMergeStep; dsimp only
          rw [ite_eq_right (by omega), ite_eq_right (by omega), pow_zero]
        have hlt : (((d : ℤ) - 1) / 2).natAbs < m + 1 := by
          have : d ≤ (3 * (m + 1) + 1) / 2 := hdle
          omega
        obtain ⟨k₂, hk₂⟩ := ih (((d : ℤ) - 1) / 2).natAbs hlt _ rfl
        refine ⟨k₂ + (k₁ + 2), ?_⟩
        rw [Function.iterate_add_apply, show k₁ + 2 = (k₁ + 1) + 1 by omega,
          Function.iterate_succ_apply, hstep, ← hM_cast,
          Function.iterate_succ_apply', hk₁, hstep2, hk₂]

theorem relMergeStep_terminates (p : ℕ × ℤ) :
    ∃ k : ℕ, relMergeStep^[k] p = (0, 0) := by
  obtain ⟨k₁, b', hk₁⟩ := relMergeStep_reach_zero_grade p.1 p.2
  obtain ⟨k₂, hk₂⟩ := relMergeStep_from_zero b'.natAbs b' rfl
  refine ⟨k₂ + k₁, ?_⟩
  rw [Function.iterate_add_apply, hk₁, hk₂]

/-- Deterministic single-bit merger choice on `ArmState`. -/
def mergeBit (st : ArmState) : Bool :=
  if st.e₀ = st.e₁ then
    if st.c₀ = st.c₁ then false
    else decide (min st.c₀ st.c₁ % 2 ≠ 0)
  else
    let c_low := if st.e₀ ≤ st.e₁ then st.c₀ else st.c₁
    let b' := st.offset
    if b' = 0 then decide (c_low % 2 = 0)
    else if b' % 2 = 0 then decide (c_low % 2 ≠ 0)
    else decide (c_low % 2 = 0)

def mergeStep (w J : ℕ) (st : ArmState) : ArmState :=
  stepOrd w J st (mergeBit st)

/-- Bit-packed natural number encoding `k` steps of `mergeBit`. -/
def mergeWord (w J : ℕ) : ℕ → ArmState → ℕ
  | 0, _ => 0
  | k + 1, st =>
    (if mergeBit st then 1 else 0) + 2 * mergeWord w J k (mergeStep w J st)

theorem mergeWord_lt (w J : ℕ) : ∀ (k : ℕ) (st : ArmState), mergeWord w J k st < 2 ^ k
  | 0, _ => by simp [mergeWord]
  | k + 1, st => by
    unfold mergeWord
    have ih := mergeWord_lt w J k (mergeStep w J st)
    rw [pow_succ']
    split_ifs <;> omega

theorem runOrd_mergeWord (w J : ℕ) : ∀ (k : ℕ) (st : ArmState),
    runOrd w J k st (mergeWord w J k st) = (mergeStep w J)^[k] st
  | 0, _ => rfl
  | k + 1, st => by
    unfold mergeWord
    conv_lhs => unfold runOrd
    rw [Function.iterate_succ_apply]
    have hmod : decide (((if mergeBit st then 1 else 0) + 2 * mergeWord w J k (mergeStep w J st)) % 2 = 1) =
        mergeBit st := by
      cases mergeBit st <;> simp
    have hdiv : ((if mergeBit st then 1 else 0) + 2 * mergeWord w J k (mergeStep w J st)) / 2 =
        mergeWord w J k (mergeStep w J st) := by
      cases mergeBit st
      · simp
      · simp; omega
    rw [hmod, hdiv]
    exact runOrd_mergeWord w J k (mergeStep w J st)

theorem mergeBit_swap (st : ArmState) : mergeBit st.swap = mergeBit st := by
  unfold mergeBit ArmState.swap
  dsimp only
  by_cases he : st.e₀ = st.e₁
  · have he' : st.e₁ = st.e₀ := he.symm
    rw [ite_eq_left he', ite_eq_left he]
    by_cases hc : st.c₀ = st.c₁
    · rw [ite_eq_left hc.symm, ite_eq_left hc]
    · rw [ite_eq_right (Ne.symm hc), ite_eq_right hc, min_comm]
  · have he' : st.e₁ ≠ st.e₀ := Ne.symm he
    rw [ite_eq_right he', ite_eq_right he]
    have hlow : (if st.e₁ ≤ st.e₀ then st.c₁ else st.c₀) =
        (if st.e₀ ≤ st.e₁ then st.c₀ else st.c₁) := by split_ifs <;> omega
    have hoff : (ArmState.mk st.e₁ st.e₀ st.c₁ st.c₀).offset = st.offset := by
      unfold ArmState.offset; dsimp only; split_ifs <;> omega
    rw [hlow, hoff]

theorem mergeStep_swap (w J : ℕ) (st : ArmState) :
    mergeStep w J st.swap = (mergeStep w J st).swap := by
  unfold mergeStep
  rw [mergeBit_swap, stepOrd_swap]

/-- Relative-state equivalence between `ArmState` and `ℕ × ℤ`. -/
def RelEq (p q : ℕ × ℤ) : Prop :=
  p.1 = q.1 ∧ (if p.1 = 0 then p.2.natAbs = q.2.natAbs else p.2 = q.2)

theorem relMergeStep_respects {p q : ℕ × ℤ} (h : RelEq p q) :
    RelEq (relMergeStep p) (relMergeStep q) := by
  rcases p with ⟨h1, b1⟩; rcases q with ⟨h2, b2⟩
  obtain ⟨hh, hb⟩ := h
  dsimp only at hh hb
  subst hh
  cases h1 with
  | zero =>
    simp only [↓reduceIte] at hb
    unfold relMergeStep; dsimp only
    by_cases hb1 : b1 = 0
    · subst hb1
      have hb2 : b2 = 0 := Int.natAbs_eq_zero.mp hb.symm
      subst hb2; exact ⟨rfl, rfl⟩
    · have hb2 : b2 ≠ 0 := fun h0 => hb1 (Int.natAbs_eq_zero.mp (by rw [hb, h0]; rfl))
      rw [ite_eq_right hb1, ite_eq_right hb2, hb]
      exact ⟨rfl, by split_ifs <;> rfl⟩
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte] at hb
    subst hb
    exact ⟨rfl, by split_ifs <;> rfl⟩

/-- `mergeStep` simulates `relMergeStep` on `(st.grade, st.offset)`. -/
theorem mergeStep_simulates {w : ℕ} (hw : w % 2 = 1) (J : ℕ) (st : ArmState) :
    RelEq ((mergeStep w J st).grade, (mergeStep w J st).offset)
      (relMergeStep (st.grade, st.offset)) := by
  wlog hle : st.e₀ ≤ st.e₁ generalizing st
  · have hle' : st.swap.e₀ ≤ st.swap.e₁ := by dsimp [ArmState.swap]; omega
    have h := this st.swap hle'
    rw [mergeStep_swap] at h
    have hrel_in : RelEq (st.swap.grade, st.swap.offset) (st.grade, st.offset) := by
      refine ⟨st.swap_grade, ?_⟩
      split_ifs with hg
      · exact st.swap_offset_natAbs
      · unfold ArmState.offset ArmState.swap
        have hne : st.e₀ ≠ st.e₁ := by
          unfold ArmState.grade ArmState.swap at hg; dsimp only at hg; split_ifs at hg <;> omega
        dsimp only; split_ifs <;> omega
    have hrel_out : RelEq ((mergeStep w J st).grade, (mergeStep w J st).offset)
        ((mergeStep w J st).swap.grade, (mergeStep w J st).swap.offset) := by
      refine ⟨(mergeStep w J st).swap_grade.symm, ?_⟩
      split_ifs with hg
      · exact (mergeStep w J st).swap_offset_natAbs.symm
      · unfold ArmState.offset ArmState.swap
        have hne : (mergeStep w J st).e₀ ≠ (mergeStep w J st).e₁ := by
          unfold ArmState.grade at hg; split_ifs at hg <;> omega
        dsimp only; split_ifs <;> omega
    have h1 := relMergeStep_respects hrel_in
    refine ⟨hrel_out.1.trans (h.1.trans h1.1), ?_⟩
    have hh1 := hrel_out.1; have hh2 := h.1; have hh3 := h1.1
    have h2 := hrel_out.2; have h3 := h.2; have h4 := h1.2
    split_ifs at h2 h3 h4 ⊢ <;> omega
  set bit := mergeBit st
  set st' := mergeStep w J st with hst'_def
  set v₀ := armVal0 w J st bit
  set v₁ := armVal1 w J st bit
  set a' := armPar0 w J st bit
  set c' := armPar1 w J st bit
  have hst'_eq : st' = stepOrd w J st bit := rfl
  have hS0_odd : ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) % 2 = 1 := by have := slope_odd hw J st.e₀; omega
  have hS1_odd : ((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) % 2 = 1 := by have := slope_odd hw J st.e₁; omega
  obtain ⟨hcase1, hcase2⟩ := stepOrd_offset_le w J st bit hle
  have hg : st.grade = st.e₁ - st.e₀ := by unfold ArmState.grade; rw [ite_eq_left hle]
  have hoff : st.offset = st.c₁ - (3 : ℤ) ^ (st.e₁ - st.e₀) * st.c₀ := by
    unfold ArmState.offset; rw [ite_eq_left hle]
  have h3odd : ((3 : ℤ) ^ (st.e₁ - st.e₀)) % 2 = 1 := by
    exact_mod_cast pow_three_odd (st.e₁ - st.e₀)
  have hpar_rel : v₁ % 2 = (v₀ + st.offset) % 2 := by
    have hv1 : v₁ = (3 : ℤ) ^ (st.e₁ - st.e₀) * v₀ + st.offset := by
      have hpow : ((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) =
          (3 : ℤ) ^ (st.e₁ - st.e₀) * ((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) := by
        have : w ^ J * 3 ^ st.e₁ = 3 ^ (st.e₁ - st.e₀) * (w ^ J * 3 ^ st.e₀) := by
          rw [mul_left_comm, ← pow_add, Nat.sub_add_cancel hle]
        exact_mod_cast this
      change ((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₁ =
        (3 : ℤ) ^ (st.e₁ - st.e₀) * (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀) +
        st.offset
      rw [hpow, hoff]; ring
    rw [hv1, Int.add_emod, Int.mul_emod ((3 : ℤ) ^ _), h3odd]
    omega
  have hmake_even : ∀ (S : ℕ) (c : ℤ), (S : ℤ) % 2 = 1 →
      ((S : ℤ) * (if decide (c % 2 ≠ 0) then 1 else 0) + c) % 2 = 0 := by
    intro S c hS
    by_cases h : c % 2 = 0
    · simp [h]
    · simp [h]; omega
  have hmake_odd : ∀ (S : ℕ) (c : ℤ), (S : ℤ) % 2 = 1 →
      ((S : ℤ) * (if decide (c % 2 = 0) then 1 else 0) + c) % 2 = 1 := by
    intro S c hS
    by_cases h : c % 2 = 0
    · simp [h]; omega
    · simp [h]; omega
  by_cases he : st.e₀ = st.e₁
  · have hg0 : st.grade = 0 := by omega
    have hoff0 : st.offset = st.c₁ - st.c₀ := by rw [hoff, he, Nat.sub_self, pow_zero, one_mul]
    by_cases hc : st.c₀ = st.c₁
    · have hm : st.merged = true := by unfold ArmState.merged; simp [he, hc]
      have hm' := stepOrd_merged w J hm bit
      obtain ⟨hg', ho'⟩ := (ArmState.merged_iff_grade_offset st').mp hm'
      have ho0 : st.offset = 0 := by omega
      rw [hg0, ho0, relMergeStep_zero_zero]
      exact ⟨hg', by simp [hg', ho']⟩
    · have ho_ne : st.offset ≠ 0 := by omega
      have hbit : bit = decide (min st.c₀ st.c₁ % 2 ≠ 0) := by
        dsimp [bit]; unfold mergeBit; rw [ite_eq_left he, ite_eq_right hc]
      rw [hg0]
      unfold relMergeStep; dsimp only
      rw [ite_eq_right ho_ne]
      by_cases hev : st.offset % 2 = 0
      · have hev_abs : (st.offset.natAbs : ℤ) % 2 = 0 := by omega
        rw [ite_eq_left hev_abs]
        have hv0 : v₀ % 2 = 0 := by
          change (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀) % 2 = 0
          rw [hbit]
          by_cases hmin : st.c₀ ≤ st.c₁
          · rw [min_eq_left hmin]; exact hmake_even _ st.c₀ hS0_odd
          · rw [min_eq_right (le_of_not_ge hmin)]
            have hpar_c : st.c₀ % 2 = st.c₁ % 2 := by omega
            have hdec : decide (st.c₁ % 2 ≠ 0) = decide (st.c₀ % 2 ≠ 0) := by rw [hpar_c]
            rw [hdec]; exact hmake_even _ st.c₀ hS0_odd
        have hv1 : v₁ % 2 = 0 := by omega
        have ha0 : a' = 0 := by dsimp [a', armPar0]; rw [ite_eq_left hv0]
        have hc0 : c' = 0 := by dsimp [c', armPar1]; rw [ite_eq_left hv1]
        have hle' : st'.e₀ ≤ st'.e₁ := by change st.e₀ + a' ≤ st.e₁ + c'; omega
        have hg' : st'.grade = 0 := by
          unfold ArmState.grade; rw [ite_eq_left hle']
          change st.e₁ + c' - (st.e₀ + a') = 0; omega
        have ho2 : 2 * st'.offset = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ) :=
          hcase1 hle'
        rw [ha0, hc0] at ho2
        simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, mul_zero, sub_zero] at ho2
        refine ⟨hg', ?_⟩
        rw [ite_eq_left hg']
        dsimp only; omega
      · have hodd_abs : (st.offset.natAbs : ℤ) % 2 ≠ 0 := by omega
        rw [ite_eq_right hodd_abs]
        by_cases hmin : st.c₀ ≤ st.c₁
        · have hv0 : v₀ % 2 = 0 := by
            change (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀) % 2 = 0
            rw [hbit, min_eq_left hmin]; exact hmake_even _ st.c₀ hS0_odd
          have hv1 : v₁ % 2 = 1 := by omega
          have ha0 : a' = 0 := by dsimp [a', armPar0]; rw [ite_eq_left hv0]
          have hc1 : c' = 1 := by dsimp [c', armPar1]; rw [ite_eq_right (by omega)]
          have hle' : st'.e₀ ≤ st'.e₁ := by change st.e₀ + a' ≤ st.e₁ + c'; omega
          have hg' : st'.grade = 1 := by
            unfold ArmState.grade; rw [ite_eq_left hle']
            change st.e₁ + c' - (st.e₀ + a') = 1; omega
          have ho2 : 2 * st'.offset = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ) :=
            hcase1 hle'
          rw [ha0, hc1] at ho2
          simp only [pow_one, Nat.cast_one, Nat.cast_zero, mul_zero, sub_zero] at ho2
          have hpos : (st.offset.natAbs : ℤ) = st.offset := by omega
          refine ⟨hg', ?_⟩
          rw [ite_eq_right (by omega), hpos]
          dsimp only; omega
        · have hv1 : v₁ % 2 = 0 := by
            change (((w ^ J * 3 ^ st.e₁ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₁) % 2 = 0
            rw [hbit, min_eq_right (le_of_not_ge hmin)]; exact hmake_even _ st.c₁ hS1_odd
          have hv0 : v₀ % 2 = 1 := by omega
          have ha1 : a' = 1 := by dsimp [a', armPar0]; rw [ite_eq_right (by omega)]
          have hc0 : c' = 0 := by dsimp [c', armPar1]; rw [ite_eq_left hv1]
          have hlt' : st'.e₁ < st'.e₀ := by change st.e₁ + c' < st.e₀ + a'; omega
          obtain ⟨_, _, _, hg', ho2⟩ := hcase2 hlt'
          change st'.grade = 1 at hg'
          change 2 * st'.offset = 1 - 3 * st.offset at ho2
          have hneg : (st.offset.natAbs : ℤ) = -st.offset := by omega
          refine ⟨hg', ?_⟩
          rw [ite_eq_right (by omega), hneg]
          dsimp only; omega
  · -- Positive grade `st.e₀ < st.e₁`
    set k : ℕ := st.grade - 1
    have hgk : st.grade = k + 1 := by omega
    rw [hgk]
    unfold relMergeStep; dsimp only
    by_cases hb0 : st.offset = 0
    · rw [ite_eq_left hb0]
      have hbit : bit = decide (st.c₀ % 2 = 0) := by
        dsimp [bit]; unfold mergeBit
        rw [ite_eq_right he, ite_eq_left hle, ite_eq_left hb0]
      have hv0 : v₀ % 2 = 1 := by
        change (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀) % 2 = 1
        rw [hbit]; exact hmake_odd _ st.c₀ hS0_odd
      have hv1 : v₁ % 2 = 1 := by omega
      have ha1 : a' = 1 := by dsimp [a', armPar0]; rw [ite_eq_right (by omega)]
      have hc1 : c' = 1 := by dsimp [c', armPar1]; rw [ite_eq_right (by omega)]
      have hle' : st'.e₀ ≤ st'.e₁ := by change st.e₀ + a' ≤ st.e₁ + c'; omega
      have hg' : st'.grade = k + 1 := by
        unfold ArmState.grade; rw [ite_eq_left hle']
        change st.e₁ + c' - (st.e₀ + a') = k + 1; omega
      have ho2 : 2 * st'.offset = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ) :=
        hcase1 hle'
      rw [ha1, hc1, hb0, hg'] at ho2
      simp only [mul_zero, zero_add, Nat.cast_one, mul_one] at ho2
      refine ⟨hg', ?_⟩
      rw [ite_eq_right (by omega)]
      dsimp only; omega
    · rw [ite_eq_right hb0]
      by_cases hev : st.offset % 2 = 0
      · rw [ite_eq_left hev]
        have hbit : bit = decide (st.c₀ % 2 ≠ 0) := by
          dsimp [bit]; unfold mergeBit
          rw [ite_eq_right he, ite_eq_left hle, ite_eq_right hb0, ite_eq_left hev]
        have hv0 : v₀ % 2 = 0 := by
          change (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀) % 2 = 0
          rw [hbit]; exact hmake_even _ st.c₀ hS0_odd
        have hv1 : v₁ % 2 = 0 := by omega
        have ha0 : a' = 0 := by dsimp [a', armPar0]; rw [ite_eq_left hv0]
        have hc0 : c' = 0 := by dsimp [c', armPar1]; rw [ite_eq_left hv1]
        have hle' : st'.e₀ ≤ st'.e₁ := by change st.e₀ + a' ≤ st.e₁ + c'; omega
        have hg' : st'.grade = k + 1 := by
          unfold ArmState.grade; rw [ite_eq_left hle']
          change st.e₁ + c' - (st.e₀ + a') = k + 1; omega
        have ho2 : 2 * st'.offset = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ) :=
          hcase1 hle'
        rw [ha0, hc0] at ho2
        simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, mul_zero, sub_zero] at ho2
        refine ⟨hg', ?_⟩
        rw [ite_eq_right (by omega)]
        dsimp only; omega
      · rw [ite_eq_right hev]
        have hbit : bit = decide (st.c₀ % 2 = 0) := by
          dsimp [bit]; unfold mergeBit
          rw [ite_eq_right he, ite_eq_left hle, ite_eq_right hb0, ite_eq_right hev]
        have hv0 : v₀ % 2 = 1 := by
          change (((w ^ J * 3 ^ st.e₀ : ℕ) : ℤ) * (if bit then 1 else 0) + st.c₀) % 2 = 1
          rw [hbit]; exact hmake_odd _ st.c₀ hS0_odd
        have hv1 : v₁ % 2 = 0 := by omega
        have ha1 : a' = 1 := by dsimp [a', armPar0]; rw [ite_eq_right (by omega)]
        have hc0 : c' = 0 := by dsimp [c', armPar1]; rw [ite_eq_left hv1]
        have hle' : st'.e₀ ≤ st'.e₁ := by change st.e₀ + a' ≤ st.e₁ + c'; omega
        have hg' : st'.grade = k := by
          unfold ArmState.grade; rw [ite_eq_left hle']
          change st.e₁ + c' - (st.e₀ + a') = k; omega
        have ho2 : 2 * st'.offset = (3 : ℤ) ^ c' * st.offset + (c' : ℤ) - (3 : ℤ) ^ st'.grade * (a' : ℤ) :=
          hcase1 hle'
        rw [ha1, hc0, hg'] at ho2
        simp only [pow_zero, one_mul, Nat.cast_zero, add_zero, Nat.cast_one, mul_one] at ho2
        refine ⟨hg', ?_⟩
        dsimp only
        split_ifs <;> omega

theorem mergeStep_iter_simulates {w : ℕ} (hw : w % 2 = 1) (J : ℕ) :
    ∀ (k : ℕ) (st : ArmState),
      RelEq (((mergeStep w J)^[k] st).grade, ((mergeStep w J)^[k] st).offset)
        (relMergeStep^[k] (st.grade, st.offset))
  | 0, _st => ⟨rfl, by split_ifs <;> rfl⟩
  | k + 1, st => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have h1 := mergeStep_simulates hw J st
    have h2 := mergeStep_iter_simulates hw J k (mergeStep w J st)
    have hresp : ∀ (m : ℕ) {p q : ℕ × ℤ}, RelEq p q →
        RelEq (relMergeStep^[m] p) (relMergeStep^[m] q) := by
      intro m
      induction m with
      | zero => intro _ _ hp; exact hp
      | succ m ihm =>
        intro p q hp
        rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
        exact ihm (relMergeStep_respects hp)
    have h3 := hresp k h1
    refine ⟨h2.1.trans h3.1, ?_⟩
    have ha := h2.1; have hb := h3.1; have hc := h2.2; have hd := h3.2
    split_ifs at hc hd ⊢ <;> omega

end CollatzConjecture.AffineCriterion
