import SelectedResults.Proofs.MovingPieces.DenominatorBound
import SelectedResults.Proofs.MovingPieces.Fourier

/-! Paper 04. Bound the contribution of the common factor using rational
heights. The arithmetic input concerns the remaining divisor. -/
namespace SelectedResults.MovingPieces
open CollatzConjecture.ValleyOptimization Height Polynomial Real Finset
open scoped Classical

private theorem horner (a : ℕ → ℚ) (x : ℚ) (n : ℕ) (B : ℝ)
    (h : ∀ i ≤ n, logHeight₁ (a i) ≤ B) :
    logHeight₁ (∑ i ∈ range (n+1), a i * x^i) ≤
      n * logHeight₁ x + (n+1:ℝ) * B + n * (totalWeight ℚ * log 2) := by
  induction n generalizing a with
  | zero => simpa using h 0 le_rfl
  | succ n ih =>
    let y := ∑ i ∈ range (n+1), a (i+1) * x^i
    have step : (∑ i ∈ range (n+1+1), a i * x^i) = y*x + a 0 := by
      simp [sum_range_succ' (fun i => a i * x^i) (n+1),y,sum_mul,pow_succ,mul_assoc]
    have tail : logHeight₁ y ≤ _ := ih (fun i => a (i+1)) (fun i hi => h _ (by omega))
    rw [step]
    push_cast
    linarith [logHeight₁_add_le (y*x) (a 0), logHeight₁_mul_le y x, h 0 (by omega)]

private theorem ratio_height {w : Word} (hc : Contracts w) :
    logHeight₁ ((2:ℚ)^S w / 3^K w) = S w * log 2 := by
  let p := (2:ℤ)^S w
  let q := (3:ℤ)^K w
  have hq : 0 < q := by unfold q; positivity
  have cop : p.natAbs.Coprime q.natAbs := by
    simpa [p,q] using Nat.Coprime.pow (S w) (K w) (by decide : Nat.Coprime 2 3)
  have den := Rat.den_div_eq_of_coprime hq cop
  have de : ((p:ℚ)/q).den = 3^K w := by unfold q at den ⊢; exact_mod_cast den
  have eq : (2:ℚ)^S w / 3^K w = (p:ℚ)/q := by simp [p,q]
  rw [eq,Rat.logHeight₁_eq_log_max,de,Rat.num_div_eq_of_coprime hq cop]
  have num : p.natAbs = 2^S w := by simp [p]
  rw [num,max_eq_left hc.le,Nat.cast_pow,Nat.cast_ofNat,log_pow]

/-- Numerators of the two quotients after removing the common factor. -/
def residual (w : Word) (x : ℚ) : ℕ :=
  Nat.gcd ((D w:ℚ) / 3^K w / x).num.natAbs ((P w:ℚ) / 3^K w / x).num.natAbs

private theorem clear (a b n : ℕ) (hb : 0 < b) (x : ℚ) (hx : x ≠ 0)
    (dvd : n ∣ a) (cop : n.Coprime b) :
    n ∣ x.num.natAbs * ((a:ℚ)/b/x).num.natAbs := by
  let y := (a:ℚ)/b/x
  have e : (x.num:ℚ) / x.den * (y.num / (y.den:ℚ)) = (a:ℚ)/b := by
    rw [Rat.num_div_den,Rat.num_div_den,mul_comm]
    exact div_mul_cancel₀ _ hx
  rw [div_mul_div_comm,div_eq_div_iff (by positivity) (by positivity)] at e
  have ei : x.num * y.num * (b:ℤ) = (a:ℤ) * ((x.den:ℤ)*y.den) := by exact_mod_cast e
  have en := congrArg Int.natAbs ei
  simp only [Int.natAbs_mul,Int.natAbs_natCast] at en
  apply cop.dvd_of_dvd_mul_right
  change n ∣ x.num.natAbs * y.num.natAbs * b
  rw [en]
  exact dvd_mul_of_dvd_left dvd _

private theorem cancel {w : Word} (hc : Contracts w) {x : ℚ} (hx : x ≠ 0) :
    0 < residual w x ∧ G w ∣ x.num.natAbs * residual w x := by
  have cop : (G w).Coprime (3^K w) := by
    apply Nat.Coprime.of_dvd_left (Nat.gcd_dvd_left _ _)
    rw [← Nat.coprime_add_self_left,add_comm,hc.balance]
    exact Nat.Coprime.pow _ _ (by decide : Nat.Coprime 2 3)
  unfold residual
  constructor
  · apply Nat.gcd_pos_of_pos_left
    have pos := hc.pos
    exact Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr (div_ne_zero (by positivity) hx))
  · rw [← Nat.gcd_mul_left]
    have h := clear (D w) (3^K w) (G w) (by positivity) x hx (Nat.gcd_dvd_left _ _) cop
    have p := clear (P w) (3^K w) (G w) (by positivity) x hx (Nat.gcd_dvd_right _ _) cop
    push_cast at h p
    exact Nat.dvd_gcd h p

/-- Data needed from the character reduction and the gcd estimate at a
single word. The polynomial H is the common factor. The residual gcd
uses the numerators of F/H and G/H. All losses use natural logarithms.
The optional condition records what a root of H would imply. -/
def FactorData (w : Word) (r : ℕ) (err : ℝ) (rootTest : Prop := True) : Prop :=
  ∃ (d : ℕ) (_ : NeZero d) (a : ZMod d → ℂ) (z : ℂ) (H : ℚ[X]) (c t : ℚ) (B : ℝ),
    z ≠ 0 ∧ c ≠ 0 ∧ (c:ℂ) * z^d = 1 ∧ c*t^d = (2:ℚ)^S w / 3^K w ∧
    (∃ j, a j ≠ 0) ∧ (univ.filter fun j => a j ≠ 0).card ≤ r ∧
    H.map (algebraMap ℚ ℂ) ∣ X^d - Polynomial.C (z^d) ∧
    H.map (algebraMap ℚ ℂ) ∣ ∑ j, Polynomial.C (a j) * X^j.val ∧
    (∀ i ≤ H.natDegree, logHeight₁ (H.coeff i) ≤ B) ∧
    H.eval t ≠ 0 ∧ (0 < H.natDegree → rootTest) ∧
    logHeight₁ c + (H.natDegree+1:ℝ) * B + H.natDegree * (totalWeight ℚ * log 2) +
      log (residual w (H.eval t)) ≤ err

private theorem ht_pos (t : ℚ) : 0 ≤ logHeight₁ t := by
  rw [Rat.logHeight₁_eq_log_max]
  apply log_nonneg
  exact_mod_cast le_max_of_le_right t.den_pos

/-- The finite inequality used in both asymptotic arguments. -/
theorem factor_bound {w : Word} {r l : ℕ} {err : ℝ} {test : Prop} (hc : Contracts w)
    (hr : 0 < r) (data : FactorData w l err test) (count : l = r ∨ (r = 1 ∧ ¬ test)) :
    log (G w) ≤ (1-1/(r:ℝ)) * (S w * log 2) + err := by
  obtain ⟨d,hd,a,z,H,c,t,B,hz,hc0,_,ratio,nz,sparse,hF,hQ,coeff,hn,rootTest,loss⟩ := data
  let u := residual w (H.eval t)
  have hnum := Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hn)
  obtain ⟨hu,dvd⟩ := cancel hc hn
  change 0 < u at hu
  have size := sparse_factor hz a nz sparse _ hF hQ
  rw [natDegree_map_eq_of_injective (algebraMap ℚ ℂ).injective] at size
  have dr : (H.natDegree:ℝ)*r + d ≤ (d:ℝ)*r := by
    rcases count with e | ⟨rfl,impossible⟩
    · subst l; exact_mod_cast size
    · have zero : H.natDegree = 0 := Nat.eq_zero_of_not_pos (fun pos => impossible (rootTest pos))
      simp [zero]
  have rr : (0:ℝ) < r := by exact_mod_cast hr
  have le : (H.natDegree:ℝ) ≤ (1-1/(r:ℝ))*d := by
    field_simp
    linarith
  have ht : (d:ℝ) * logHeight₁ t ≤ S w * log 2 + logHeight₁ c := by
    have h := logHeight₁_mul_le ((2:ℚ)^S w / 3^K w) c⁻¹
    rw [ratio_height hc,logHeight₁_inv,← ratio,mul_comm c,mul_assoc,
      mul_inv_cancel₀ hc0,mul_one,logHeight₁_pow] at h
    exact h
  have height : (H.natDegree:ℝ) * logHeight₁ t ≤
      (1-1/(r:ℝ)) * (S w * log 2) + logHeight₁ c := by
    apply (mul_le_mul_of_nonneg_right le (ht_pos t)).trans
    rw [mul_assoc]
    have u1 : 0 ≤ 1-1/(r:ℝ) := sub_nonneg.mpr (one_div_le_one_div_of_le
      (by norm_num : (0:ℝ)<1) (by exact_mod_cast hr) |>.trans (by norm_num))
    have u2 : 1-1/(r:ℝ) ≤ 1 := sub_le_self _ (by positivity)
    apply (mul_le_mul_of_nonneg_left ht u1).trans
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (ht_pos c) u2)
  have eval := horner H.coeff t H.natDegree B coeff
  rw [← eval_eq_sum_range] at eval
  have g : 0 < G w := Nat.gcd_pos_of_pos_left _ hc.pos
  have ineq : (G w:ℝ) ≤ ((H.eval t).num.natAbs:ℝ)*u :=
    by exact_mod_cast Nat.le_of_dvd (Nat.mul_pos hnum hu) dvd
  have logs := log_le_log (by positivity) ineq
  rw [log_mul (by positivity) (by positivity)] at logs
  have num : log (H.eval t).num.natAbs ≤ logHeight₁ (H.eval t) := by
    rw [Rat.logHeight₁_eq_log_max]
    exact log_le_log (by positivity) (Nat.cast_le.mpr (le_max_left _ _))
  linarith only [logs,num,eval,height,loss]

end SelectedResults.MovingPieces
