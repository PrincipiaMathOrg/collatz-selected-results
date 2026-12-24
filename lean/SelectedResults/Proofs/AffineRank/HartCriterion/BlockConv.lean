import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.Energy

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionBlockConv`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

/-- Deviation of a finite measure `μ` on `ZMod M` from the uniform measure of the same total mass. -/
noncomputable def zmodDev {M : ℕ} [NeZero M] (μ : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  μ x - (∑ y : ZMod M, μ y) / (M : ℝ)

/-- Additive convolution on `ZMod M`. -/
def zmodConv {M : ℕ} [NeZero M] (μ ν : ZMod M → ℝ) (x : ZMod M) : ℝ :=
  ∑ y : ZMod M, μ y * ν (x - y)

/-- `L1` norm on `ZMod M`. -/
noncomputable def zmodL1 {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : ℝ :=
  ∑ x : ZMod M, |f x|

theorem zmodL1_nonneg {M : ℕ} [NeZero M] (f : ZMod M → ℝ) : 0 ≤ zmodL1 f :=
  Finset.sum_nonneg (fun _ _ => abs_nonneg _)

theorem sum_zmodDev {M : ℕ} [NeZero M] (μ : ZMod M → ℝ) :
    ∑ x : ZMod M, zmodDev μ x = 0 := by
  unfold zmodDev
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
  have hM : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  field_simp [hM]
  ring

theorem sum_zmodConv {M : ℕ} [NeZero M] (μ ν : ZMod M → ℝ) :
    ∑ x : ZMod M, zmodConv μ ν x = (∑ x : ZMod M, μ x) * (∑ y : ZMod M, ν y) := by
  unfold zmodConv
  rw [Finset.sum_comm, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  rw [← Finset.mul_sum]
  congr 1
  exact Equiv.sum_comp (Equiv.subRight y) ν

theorem zmodDev_conv_left {M : ℕ} [NeZero M] (μ ν : ZMod M → ℝ) :
    zmodDev (zmodConv μ ν) = zmodConv (zmodDev μ) ν := by
  funext x
  unfold zmodDev
  rw [sum_zmodConv]
  unfold zmodConv
  have hsub :
      ∑ y : ZMod M, (μ y - (∑ z : ZMod M, μ z) / (M : ℝ)) * ν (x - y) =
        (∑ y : ZMod M, μ y * ν (x - y)) -
          (∑ z : ZMod M, μ z) / (M : ℝ) * (∑ y : ZMod M, ν (x - y)) := by
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hsub]
  have hshift : ∑ y : ZMod M, ν (x - y) = ∑ y : ZMod M, ν y :=
    Equiv.sum_comp (Equiv.subLeft x) ν
  rw [hshift]
  ring

theorem zmodDev_conv {M : ℕ} [NeZero M] (μ ν : ZMod M → ℝ) :
    zmodDev (zmodConv μ ν) = zmodConv (zmodDev μ) (zmodDev ν) := by
  rw [zmodDev_conv_left]
  funext x
  unfold zmodConv
  have hsub :
      ∑ y : ZMod M, zmodDev μ y * zmodDev ν (x - y) =
        (∑ y : ZMod M, zmodDev μ y * ν (x - y)) -
          (∑ y : ZMod M, zmodDev μ y) * ((∑ z : ZMod M, ν z) / (M : ℝ)) := by
    have hpt : ∀ y : ZMod M, zmodDev μ y * zmodDev ν (x - y) =
        zmodDev μ y * ν (x - y) - zmodDev μ y * ((∑ z : ZMod M, ν z) / (M : ℝ)) := by
      intro y; unfold zmodDev; ring
    simp_rw [hpt]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [hsub, sum_zmodDev μ, zero_mul, sub_zero]

theorem zmodL1_conv_le {M : ℕ} [NeZero M] (f g : ZMod M → ℝ) :
    zmodL1 (zmodConv f g) ≤ zmodL1 f * zmodL1 g := by
  unfold zmodL1 zmodConv
  calc ∑ x : ZMod M, |∑ y : ZMod M, f y * g (x - y)|
      ≤ ∑ x : ZMod M, ∑ y : ZMod M, |f y * g (x - y)| :=
        Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ y : ZMod M, ∑ x : ZMod M, |f y| * |g (x - y)| := by
        simp_rw [abs_mul]
        exact Finset.sum_comm
    _ = ∑ y : ZMod M, |f y| * (∑ x : ZMod M, |g (x - y)|) := by
        simp_rw [← Finset.mul_sum]
    _ = (∑ y : ZMod M, |f y|) * (∑ z : ZMod M, |g z|) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro y _
        congr 1
        exact Equiv.sum_comp (Equiv.subRight y) (fun z => |g z|)

theorem zmodL1_dev_conv_le {M : ℕ} [NeZero M] (μ ν : ZMod M → ℝ) :
    zmodL1 (zmodDev (zmodConv μ ν)) ≤ zmodL1 (zmodDev μ) * zmodL1 (zmodDev ν) := by
  rw [zmodDev_conv]
  exact zmodL1_conv_le (zmodDev μ) (zmodDev ν)

theorem zmodL1_dev_conv_le_nonneg {M : ℕ} [NeZero M] (μ ν : ZMod M → ℝ)
    (hν : ∀ y, 0 ≤ ν y) :
    zmodL1 (zmodDev (zmodConv μ ν)) ≤ zmodL1 (zmodDev μ) * (∑ y : ZMod M, ν y) := by
  rw [zmodDev_conv_left]
  calc zmodL1 (zmodConv (zmodDev μ) ν)
      ≤ zmodL1 (zmodDev μ) * zmodL1 ν := zmodL1_conv_le (zmodDev μ) ν
    _ = zmodL1 (zmodDev μ) * (∑ y : ZMod M, ν y) := by
        congr 1
        unfold zmodL1
        apply Finset.sum_congr rfl
        intro y _
        exact abs_of_nonneg (hν y)

theorem zmodL1_dev_conv_le_lower {M : ℕ} [NeZero M] (μ ν : ZMod M → ℝ) (c : ℝ)
    (hν : ∀ y, c ≤ ν y) :
    zmodL1 (zmodDev (zmodConv μ ν)) ≤
      zmodL1 (zmodDev μ) * ((∑ y : ZMod M, ν y) - (M : ℝ) * c) := by
  let τ : ZMod M → ℝ := fun y => ν y - c
  have hτ_nn : ∀ y, 0 ≤ τ y := fun y => sub_nonneg.mpr (hν y)
  have hconv_eq : zmodDev (zmodConv μ ν) = zmodConv (zmodDev μ) τ := by
    rw [zmodDev_conv_left]
    funext x
    unfold zmodConv τ
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, sum_zmodDev μ, zero_mul, sub_zero]
  rw [hconv_eq]
  calc zmodL1 (zmodConv (zmodDev μ) τ)
      ≤ zmodL1 (zmodDev μ) * zmodL1 τ := zmodL1_conv_le (zmodDev μ) τ
    _ = zmodL1 (zmodDev μ) * ((∑ y : ZMod M, ν y) - (M : ℝ) * c) := by
        congr 1
        unfold zmodL1
        have habs : ∑ y : ZMod M, |τ y| = ∑ y : ZMod M, (ν y - c) :=
          Finset.sum_congr rfl (fun y _ => abs_of_nonneg (hτ_nn y))
        rw [habs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card,
          nsmul_eq_mul]

theorem zmodL1_dev_smul {M : ℕ} [NeZero M] {a : ℝ} (ha : 0 ≤ a) (μ : ZMod M → ℝ) :
    zmodL1 (zmodDev (fun x => a * μ x)) = a * zmodL1 (zmodDev μ) := by
  unfold zmodL1 zmodDev
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  dsimp only
  rw [← Finset.mul_sum, mul_div_assoc, ← mul_sub, abs_mul, abs_of_nonneg ha]

theorem zmodL1_dev_comp_equiv {M : ℕ} [NeZero M] (e : ZMod M ≃ ZMod M) (μ : ZMod M → ℝ) :
    zmodL1 (zmodDev (fun x => μ (e x))) = zmodL1 (zmodDev μ) := by
  unfold zmodL1 zmodDev
  have hsum : ∑ y : ZMod M, μ (e y) = ∑ y : ZMod M, μ y := Equiv.sum_comp e μ
  simp_rw [hsum]
  exact Equiv.sum_comp e (fun x => |μ x - (∑ y : ZMod M, μ y) / (M : ℝ)|)

theorem zmodL1_dev_sum_le {ι : Type*} {M : ℕ} [NeZero M] (s : Finset ι)
    (μ : ι → ZMod M → ℝ) :
    zmodL1 (zmodDev (fun x => ∑ i ∈ s, μ i x)) ≤ ∑ i ∈ s, zmodL1 (zmodDev (μ i)) := by
  unfold zmodL1 zmodDev
  have hrew : ∀ x : ZMod M,
      (∑ i ∈ s, μ i x) - (∑ y : ZMod M, ∑ i ∈ s, μ i y) / (M : ℝ) =
        ∑ i ∈ s, (μ i x - (∑ y : ZMod M, μ i y) / (M : ℝ)) := by
    intro x
    rw [Finset.sum_comm, Finset.sum_div, ← Finset.sum_sub_distrib]
  simp_rw [hrew]
  calc ∑ x : ZMod M, |∑ i ∈ s, (μ i x - (∑ y : ZMod M, μ i y) / (M : ℝ))|
      ≤ ∑ x : ZMod M, ∑ i ∈ s, |μ i x - (∑ y : ZMod M, μ i y) / (M : ℝ)| :=
        Finset.sum_le_sum (fun x _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ i ∈ s, ∑ x : ZMod M, |μ i x - (∑ y : ZMod M, μ i y) / (M : ℝ)| :=
        Finset.sum_comm

theorem zmodL1_dev_dirac_le {M : ℕ} [NeZero M] (c : ZMod M) :
    zmodL1 (zmodDev (fun x : ZMod M => if x = c then (1 : ℝ) else 0)) ≤ 2 := by
  unfold zmodL1 zmodDev
  have hsum : ∑ y : ZMod M, (if y = c then (1 : ℝ) else 0) = 1 := by simp
  simp_rw [hsum]
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  have h1M_nn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  have h1M : (1 : ℝ) / (M : ℝ) ≤ 1 := by
    rw [div_le_one hMpos]
    exact_mod_cast (NeZero.one_le : 1 ≤ M)
  calc ∑ x : ZMod M, |(if x = c then (1 : ℝ) else 0) - 1 / (M : ℝ)|
      ≤ ∑ x : ZMod M, ((if x = c then (1 : ℝ) else 0) + 1 / (M : ℝ)) := by
        apply Finset.sum_le_sum; intro x _
        split_ifs
        · rw [abs_of_nonneg (by linarith)]; linarith
        · rw [zero_sub, abs_neg, abs_of_nonneg h1M_nn]; linarith
    _ = (∑ x : ZMod M, if x = c then (1 : ℝ) else 0) + ∑ _x : ZMod M, (1 : ℝ) / (M : ℝ) :=
        Finset.sum_add_distrib
    _ = 1 + (M : ℝ) * (1 / (M : ℝ)) := by
        rw [hsum, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    _ = 2 := by field_simp [hMpos.ne']; ring

/-- Pushforward of a weighted finite type into `ZMod M`. -/
def pushMeas {α : Type*} [Fintype α] {M : ℕ} (w : α → ℝ) (X : α → ZMod M) (x : ZMod M) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => X a = x), w a

theorem pushMeas_nonneg {α : Type*} [Fintype α] {M : ℕ} {w : α → ℝ} (hw : ∀ a, 0 ≤ w a)
    (X : α → ZMod M) (x : ZMod M) : 0 ≤ pushMeas w X x :=
  Finset.sum_nonneg (fun a _ => hw a)

theorem sum_pushMeas {α : Type*} [Fintype α] {M : ℕ} [NeZero M] (w : α → ℝ) (X : α → ZMod M) :
    ∑ x : ZMod M, pushMeas w X x = ∑ a : α, w a := by
  classical
  unfold pushMeas
  rw [← Finset.sum_biUnion]
  · congr 1; ext a; simp
  · intro x₁ _ x₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro a ha₁ ha₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha₁ ha₂
    exact hne (ha₁.symm.trans ha₂)

theorem pushMeas_prod_add {α β : Type*} [Fintype α] [Fintype β] {M : ℕ} [NeZero M]
    (wA : α → ℝ) (wB : β → ℝ) (XA : α → ZMod M) (XB : β → ZMod M) :
    pushMeas (fun p : α × β => wA p.1 * wB p.2) (fun p => XA p.1 + XB p.2) =
      zmodConv (pushMeas wA XA) (pushMeas wB XB) := by
  classical
  funext x
  unfold pushMeas zmodConv
  have h1 : ∀ y : ZMod M,
      (∑ a ∈ Finset.univ.filter (fun a => XA a = y), wA a) *
        (∑ b ∈ Finset.univ.filter (fun b => XB b = x - y), wB b) =
      ∑ p ∈ (Finset.univ.filter (fun a => XA a = y)) ×ˢ
          (Finset.univ.filter (fun b => XB b = x - y)), wA p.1 * wB p.2 := by
    intro y
    rw [Finset.sum_mul_sum, Finset.sum_product]
  simp_rw [h1]
  rw [← Finset.sum_biUnion]
  · congr 1
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_product]
    constructor
    · intro h
      refine ⟨XA a, rfl, ?_⟩
      rw [← h]; ring
    · rintro ⟨y, hy, hxy⟩
      rw [hy, hxy]; ring
  · intro y₁ _ y₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hp₁ hp₂
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.1.symm.trans hp₂.1)

/-- Pushforward of an independent `Fin m`-indexed product of weighted finite types. -/
def pushMeasFin (m : ℕ) (A : Fin m → Type*) [∀ i, Fintype (A i)] {M : ℕ}
    (w : ∀ i, A i → ℝ) (X : ∀ i, A i → ZMod M) (x : ZMod M) : ℝ :=
  pushMeas (fun a : ∀ i, A i => ∏ i : Fin m, w i (a i)) (fun a => ∑ i : Fin m, X i (a i)) x

theorem pushMeasFin_zero (A : Fin 0 → Type*) [∀ i, Fintype (A i)] {M : ℕ}
    (w : ∀ i, A i → ℝ) (X : ∀ i, A i → ZMod M) (x : ZMod M) :
    pushMeasFin 0 A w X x = if x = 0 then 1 else 0 := by
  classical
  have hpred : (Finset.univ : Finset (∀ i : Fin 0, A i)).filter
      (fun a => (∑ i : Fin 0, X i (a i)) = x) =
      if x = 0 then {fun i => Fin.elim0 i} else ∅ := by
    split_ifs with hx
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.sum_univ_zero, hx, true_iff]
      exact funext (fun i => Fin.elim0 i)
    · ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      rw [Fin.sum_univ_zero]
      exact Ne.symm hx
  unfold pushMeasFin pushMeas
  rw [hpred]
  split_ifs
  · simp
  · simp

theorem pushMeasFin_succ (m : ℕ) (A : Fin (m + 1) → Type*) [∀ i, Fintype (A i)] {M : ℕ} [NeZero M]
    (w : ∀ i, A i → ℝ) (X : ∀ i, A i → ZMod M) :
    pushMeasFin (m + 1) A w X =
      zmodConv (pushMeasFin m (fun i => A i.castSucc) (fun i => w i.castSucc) (fun i => X i.castSucc))
        (pushMeas (w (Fin.last m)) (X (Fin.last m))) := by
  classical
  unfold pushMeasFin
  rw [← pushMeas_prod_add]
  funext x
  unfold pushMeas
  let e : (∀ i : Fin (m + 1), A i) ≃ (∀ i : Fin m, A i.castSucc) × A (Fin.last m) :=
    { toFun := fun a => (fun i => a i.castSucc, a (Fin.last m))
      invFun := fun p i => Fin.lastCases p.2 p.1 i
      left_inv := fun a => by
        funext i
        refine Fin.lastCases ?_ ?_ i <;> simp
      right_inv := fun ⟨a, b⟩ => by
        ext
        · simp
        · simp }
  refine Finset.sum_bij (fun a _ => e a) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← ha, Fin.sum_univ_castSucc]
    rfl
  · intro a₁ _ a₂ _ h
    exact e.injective h
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [Fin.sum_univ_castSucc]
    have h1 : ∀ i : Fin m, e.symm p i.castSucc = p.1 i := fun i => by simp [e]
    have h2 : e.symm p (Fin.last m) = p.2 := by simp [e]
    simpa [h1, h2] using hp
  · intro a _
    rw [Fin.prod_univ_castSucc]
    rfl

/-- `m`-fold `L1` deviation product bound for `m ≥ 1`. -/
theorem zmodL1_dev_pushMeasFin_le {m : ℕ} (hm : 1 ≤ m)
    (A : Fin m → Type*) [∀ i, Fintype (A i)] {M : ℕ} [NeZero M]
    (w : ∀ i, A i → ℝ) (X : ∀ i, A i → ZMod M) :
    zmodL1 (zmodDev (pushMeasFin m A w X)) ≤
      ∏ i : Fin m, zmodL1 (zmodDev (pushMeas (w i) (X i))) := by
  induction m with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero =>
      rw [Fin.prod_univ_one]
      have heq : pushMeasFin 1 A w X = pushMeas (w 0) (X 0) := by
        funext x
        unfold pushMeasFin pushMeas
        let e : (∀ i : Fin 1, A i) ≃ A 0 :=
          { toFun := fun a => a 0
            invFun := fun b i => cast (congrArg A (Fin.eq_zero i).symm) b
            left_inv := fun a => by
              funext i
              have hi : i = 0 := Fin.eq_zero i
              subst hi
              rfl
            right_inv := fun b => rfl }
        refine Finset.sum_bij (fun a _ => e a) ?_ ?_ ?_ ?_
        · intro a ha
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one] at ha ⊢
          exact ha
        · intro a₁ _ a₂ _ h; exact e.injective h
        · intro b hb
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
          exact ⟨e.symm b, by simp [e, hb], rfl⟩
        · intro a _
          simp [e]
      rw [heq]
    | succ r =>
      rw [pushMeasFin_succ, Fin.prod_univ_castSucc]
      exact (zmodL1_dev_conv_le _ _).trans
        (mul_le_mul_of_nonneg_right (ih (by omega) _ _ _) (zmodL1_nonneg _))

/-- `K`-fold `L1` deviation contraction bound starting from a point mass `δ_0`. -/
theorem zmodL1_dev_pushMeasFin_contraction {K : ℕ}
    (A : Fin K → Type*) [∀ i, Fintype (A i)] {M : ℕ} [NeZero M]
    (w : ∀ i, A i → ℝ) (X : ∀ i, A i → ZMod M) (c : Fin K → ℝ)
    (hc_nn : ∀ i, 0 ≤ c i)
    (hstep : ∀ (i : Fin K) (μ : ZMod M → ℝ),
      zmodL1 (zmodDev (zmodConv μ (pushMeas (w i) (X i)))) ≤ zmodL1 (zmodDev μ) * c i) :
    zmodL1 (zmodDev (pushMeasFin K A w X)) ≤ 2 * ∏ i : Fin K, c i := by
  induction K with
  | zero =>
    simp only [Fin.prod_univ_zero, mul_one]
    have h0 : pushMeasFin 0 A w X = fun x : ZMod M => if x = 0 then (1 : ℝ) else 0 :=
      funext (pushMeasFin_zero A w X)
    rw [h0]
    exact zmodL1_dev_dirac_le 0
  | succ k ih =>
    rw [pushMeasFin_succ, Fin.prod_univ_castSucc, ← mul_assoc]
    have h1 := hstep (Fin.last k)
      (pushMeasFin k (fun i => A i.castSucc) (fun i => w i.castSucc) (fun i => X i.castSucc))
    have h2 := ih (fun i => A i.castSucc) (fun i => w i.castSucc) (fun i => X i.castSucc)
      (fun i => c i.castSucc) (fun i => hc_nn i.castSucc) (fun i => hstep i.castSucc)
    exact h1.trans (mul_le_mul_of_nonneg_right h2 (hc_nn (Fin.last k)))

/-- The `(k + 1)`-st trit (0-indexed position `k`) of `z : ZMod (3 ^ (k + 1))`. -/
def topTrit (k : ℕ) (z : ZMod (3 ^ (k + 1))) : ZMod 3 :=
  ((z.val / 3 ^ k : ℕ) : ZMod 3)

/-- Reassemble `z : ZMod (3 ^ (k + 1))` from its lower `k` trits `z₀` and top trit `t`. -/
def fromLowTrit (k : ℕ) (z₀ : ZMod (3 ^ k)) (t : ZMod 3) : ZMod (3 ^ (k + 1)) :=
  ((z₀.val + 3 ^ k * t.val : ℕ) : ZMod (3 ^ (k + 1)))

theorem zmodThreeProj_fromLowTrit (k : ℕ) (z₀ : ZMod (3 ^ k)) (t : ZMod 3) :
    zmodThreeProj k (fromLowTrit k z₀ t) = z₀ := by
  unfold zmodThreeProj zmodThreeProjLe fromLowTrit
  rw [map_natCast, Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero,
    ZMod.natCast_zmod_val]

theorem topTrit_fromLowTrit (k : ℕ) (z₀ : ZMod (3 ^ k)) (t : ZMod 3) :
    topTrit k (fromLowTrit k z₀ t) = t := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  unfold topTrit fromLowTrit
  have hlt : z₀.val + 3 ^ k * t.val < 3 ^ (k + 1) := by
    have h1 := z₀.val_lt
    have h2 := t.val_lt
    calc z₀.val + 3 ^ k * t.val
        < 3 ^ k + 3 ^ k * t.val := by omega
      _ = 3 ^ k * (t.val + 1) := by ring
      _ ≤ 3 ^ k * 3 := Nat.mul_le_mul_left _ (by omega)
      _ = 3 ^ (k + 1) := by rw [pow_succ]
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv : (z₀.val + 3 ^ k * t.val) / 3 ^ k = t.val := by
    rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt z₀.val_lt, zero_add]
  rw [hdiv, ZMod.natCast_zmod_val]

theorem fromLowTrit_proj_topTrit (k : ℕ) (z : ZMod (3 ^ (k + 1))) :
    fromLowTrit k (zmodThreeProj k z) (topTrit k z) = z := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  unfold fromLowTrit topTrit zmodThreeProj zmodThreeProjLe
  have hmod : (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) z).val =
      z.val % 3 ^ k := by
    have h1 : ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k)) z =
        ((z.val : ℕ) : ZMod (3 ^ k)) := by
      rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 3 (Nat.le_succ k)) (ZMod (3 ^ k))),
        ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast]
  have hlt : z.val / 3 ^ k < 3 :=
    Nat.div_lt_of_lt_mul (lt_of_lt_of_eq z.val_lt (pow_succ 3 k))
  rw [hmod, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
  have hdiv : z.val % 3 ^ k + 3 ^ k * (z.val / 3 ^ k) = z.val := by
    rw [add_comm]; exact Nat.div_add_mod z.val (3 ^ k)
  rw [hdiv, ZMod.natCast_zmod_val]

/-- Bijection `ZMod (3 ^ (k + 1)) ≃ ZMod (3 ^ k) × ZMod 3`. -/
def zmodTritEquiv (k : ℕ) : ZMod (3 ^ (k + 1)) ≃ ZMod (3 ^ k) × ZMod 3 where
  toFun z := (zmodThreeProj k z, topTrit k z)
  invFun p := fromLowTrit k p.1 p.2
  left_inv := fromLowTrit_proj_topTrit k
  right_inv p := Prod.ext (zmodThreeProj_fromLowTrit k p.1 p.2) (topTrit_fromLowTrit k p.1 p.2)

theorem topTrit_add_mul_three_pow (k : ℕ) (z : ZMod (3 ^ (k + 1))) (t : ZMod 3) :
    topTrit k (z + (3 ^ k : ZMod (3 ^ (k + 1))) * (t.val : ZMod (3 ^ (k + 1)))) =
      topTrit k z + t := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  let z₀ := zmodThreeProj k z
  let t₀ := topTrit k z
  have hz : z = fromLowTrit k z₀ t₀ := (fromLowTrit_proj_topTrit k z).symm
  have hsum :
      z + (3 ^ k : ZMod (3 ^ (k + 1))) * (t.val : ZMod (3 ^ (k + 1))) =
        fromLowTrit k z₀ (t₀ + t) := by
    rw [hz]
    unfold fromLowTrit
    have hmod3 : (t₀ + t).val = (t₀.val + t.val) % 3 := by
      have : ((t₀.val + t.val : ℕ) : ZMod 3) = t₀ + t := by push_cast; simp
      rw [← this, ZMod.val_natCast]
    set q := (t₀.val + t.val) / 3
    have hq : t₀.val + t.val = (t₀ + t).val + 3 * q := by
      have := Nat.div_add_mod (t₀.val + t.val) 3
      omega
    have hnat :
        z₀.val + 3 ^ k * t₀.val + 3 ^ k * t.val =
          (z₀.val + 3 ^ k * (t₀ + t).val) + 3 ^ (k + 1) * q := by
      calc z₀.val + 3 ^ k * t₀.val + 3 ^ k * t.val
          = z₀.val + 3 ^ k * (t₀.val + t.val) := by ring
        _ = z₀.val + 3 ^ k * ((t₀ + t).val + 3 * q) := by rw [hq]
        _ = (z₀.val + 3 ^ k * (t₀ + t).val) + (3 ^ k * 3) * q := by ring
        _ = (z₀.val + 3 ^ k * (t₀ + t).val) + 3 ^ (k + 1) * q := by rw [← pow_succ]
    calc ((z₀.val + 3 ^ k * t₀.val : ℕ) : ZMod (3 ^ (k + 1))) +
          (3 ^ k : ZMod (3 ^ (k + 1))) * (t.val : ZMod (3 ^ (k + 1)))
        = ((z₀.val + 3 ^ k * t₀.val + 3 ^ k * t.val : ℕ) : ZMod (3 ^ (k + 1))) := by
          push_cast; rfl
      _ = (((z₀.val + 3 ^ k * (t₀ + t).val) + 3 ^ (k + 1) * q : ℕ) : ZMod (3 ^ (k + 1))) := by
          rw [hnat]
      _ = ((z₀.val + 3 ^ k * (t₀ + t).val : ℕ) : ZMod (3 ^ (k + 1))) := by
          rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
  rw [hsum, topTrit_fromLowTrit]

theorem three_pow_mul_split {a k : ℕ} (ha : a ≤ k) (z : ZMod (3 ^ (k + 1))) :
    (3 : ZMod (3 ^ (k + 1))) ^ a * z =
      (3 : ZMod (3 ^ (k + 1))) ^ a *
          ((zmodThreeProjLe (by omega : k - a ≤ k + 1) z).val : ZMod (3 ^ (k + 1))) +
        (3 : ZMod (3 ^ (k + 1))) ^ k *
          ((topTrit (k - a) (zmodThreeProjLe (by omega : k - a + 1 ≤ k + 1) z)).val :
            ZMod (3 ^ (k + 1))) := by
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ (k - a + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ (k - a)) := ⟨by positivity⟩
  set z_blk := zmodThreeProjLe (by omega : k - a + 1 ≤ k + 1) z
  set z_low := zmodThreeProjLe (by omega : k - a ≤ k + 1) z
  have hz_low : zmodThreeProj (k - a) z_blk = z_low :=
    zmodThreeProjLe_comp (Nat.le_succ (k - a)) (by omega) z
  have hblk_val : z_blk.val = z_low.val + 3 ^ (k - a) * (topTrit (k - a) z_blk).val := by
    have h1 := fromLowTrit_proj_topTrit (k - a) z_blk
    rw [hz_low] at h1
    unfold fromLowTrit at h1
    have hlt : z_low.val + 3 ^ (k - a) * (topTrit (k - a) z_blk).val < 3 ^ (k - a + 1) := by
      have h1' := z_low.val_lt
      have h2' := (topTrit (k - a) z_blk).val_lt
      calc z_low.val + 3 ^ (k - a) * (topTrit (k - a) z_blk).val
          < 3 ^ (k - a) + 3 ^ (k - a) * (topTrit (k - a) z_blk).val := by omega
        _ = 3 ^ (k - a) * ((topTrit (k - a) z_blk).val + 1) := by ring
        _ ≤ 3 ^ (k - a) * 3 := Nat.mul_le_mul_left _ (by omega)
        _ = 3 ^ (k - a + 1) := by rw [pow_succ]
    have hv := congrArg ZMod.val h1
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt] at hv
    exact hv.symm
  have hmod : z.val % 3 ^ (k - a + 1) = z_blk.val := by
    have h1 : z_blk = ((z.val : ℕ) : ZMod (3 ^ (k - a + 1))) := by
      unfold z_blk zmodThreeProjLe
      rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : k - a + 1 ≤ k + 1))
          (ZMod (3 ^ (k - a + 1)))), ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast]
  set q := z.val / 3 ^ (k - a + 1)
  have hq : z.val = z_blk.val + 3 ^ (k - a + 1) * q := by
    have hdiv : 3 ^ (k - a + 1) * q + z.val % 3 ^ (k - a + 1) = z.val :=
      Nat.div_add_mod z.val (3 ^ (k - a + 1))
    rw [hmod] at hdiv
    exact hdiv.symm.trans (Nat.add_comm _ _)
  have hpow1 : 3 ^ a * 3 ^ (k - a) = 3 ^ k := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have hpow2 : 3 ^ a * 3 ^ (k - a + 1) = 3 ^ (k + 1) := by
    rw [← pow_add, show a + (k - a + 1) = k + 1 by omega]
  have hnat :
      3 ^ a * z.val =
        (3 ^ a * z_low.val + 3 ^ k * (topTrit (k - a) z_blk).val) + 3 ^ (k + 1) * q := by
    calc 3 ^ a * z.val
        = 3 ^ a * (z_low.val + 3 ^ (k - a) * (topTrit (k - a) z_blk).val +
            3 ^ (k - a + 1) * q) := by rw [hq, hblk_val]
      _ = (3 ^ a * z_low.val + (3 ^ a * 3 ^ (k - a)) * (topTrit (k - a) z_blk).val) +
            (3 ^ a * 3 ^ (k - a + 1)) * q := by ring
      _ = (3 ^ a * z_low.val + 3 ^ k * (topTrit (k - a) z_blk).val) + 3 ^ (k + 1) * q := by
            rw [hpow1, hpow2]
  calc (3 : ZMod (3 ^ (k + 1))) ^ a * z
      = ((3 ^ a * z.val : ℕ) : ZMod (3 ^ (k + 1))) := by push_cast; simp
    _ = (((3 ^ a * z_low.val + 3 ^ k * (topTrit (k - a) z_blk).val) +
          3 ^ (k + 1) * q : ℕ) : ZMod (3 ^ (k + 1))) := by rw [hnat]
    _ = ((3 ^ a * z_low.val + 3 ^ k * (topTrit (k - a) z_blk).val : ℕ) : ZMod (3 ^ (k + 1))) := by
        rw [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, zero_mul, add_zero]
    _ = (3 : ZMod (3 ^ (k + 1))) ^ a * (z_low.val : ZMod (3 ^ (k + 1))) +
          (3 : ZMod (3 ^ (k + 1))) ^ k * ((topTrit (k - a) z_blk).val : ZMod (3 ^ (k + 1))) := by
        push_cast; rfl

theorem three_pow_mul_zmod3_cast (k : ℕ) (c : ZMod (3 ^ (k + 1))) (t : ZMod 3) :
    c * ((3 : ZMod (3 ^ (k + 1))) ^ k * (t.val : ZMod (3 ^ (k + 1)))) =
      (3 : ZMod (3 ^ (k + 1))) ^ k *
        ((((zmodThreeProjLe (by omega : 1 ≤ k + 1) c) * (t : ZMod (3 ^ 1))).val : ℕ) :
          ZMod (3 ^ (k + 1))) := by
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ 1) := ⟨by positivity⟩
  set u : ZMod 3 := zmodThreeProjLe (by omega : 1 ≤ k + 1) c
  have hc_mod : c.val % 3 = u.val := by
    have h1 : u = ((c.val : ℕ) : ZMod 3) := by
      unfold u zmodThreeProjLe
      rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : 1 ≤ k + 1)) (ZMod (3 ^ 1))),
        ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast]
  have hprod_mod : (c.val * t.val) % 3 = (u * t).val := by
    have h1 : ((c.val * t.val : ℕ) : ZMod 3) = u * t := by
      have hc3 : (c.val : ZMod 3) = u := by
        rw [← ZMod.natCast_zmod_val u, ← hc_mod]
        exact (ZMod.natCast_mod c.val 3).symm
      push_cast
      rw [hc3, ZMod.natCast_zmod_val]
    rw [← h1, ZMod.val_natCast]
  set q := c.val * t.val / 3
  have hq : c.val * t.val = (u * t).val + 3 * q := by
    have := Nat.div_add_mod (c.val * t.val) 3
    omega
  have hnat : 3 ^ k * (c.val * t.val) = 3 ^ k * (u * t).val + 3 ^ (k + 1) * q := by
    calc 3 ^ k * (c.val * t.val)
        = 3 ^ k * ((u * t).val + 3 * q) := by rw [hq]
      _ = 3 ^ k * (u * t).val + (3 ^ k * 3) * q := by ring
      _ = 3 ^ k * (u * t).val + 3 ^ (k + 1) * q := by rw [← pow_succ]
  calc c * ((3 : ZMod (3 ^ (k + 1))) ^ k * (t.val : ZMod (3 ^ (k + 1))))
      = ((3 ^ k * (c.val * t.val) : ℕ) : ZMod (3 ^ (k + 1))) := by
        push_cast; simp; ring
    _ = ((3 ^ k * (u * t).val + 3 ^ (k + 1) * q : ℕ) : ZMod (3 ^ (k + 1))) := by rw [hnat]
    _ = ((3 ^ k * (u * t).val : ℕ) : ZMod (3 ^ (k + 1))) := by
        rw [Nat.cast_add, Nat.cast_mul (3 ^ (k + 1)) q, ZMod.natCast_self, zero_mul, add_zero]
    _ = (3 : ZMod (3 ^ (k + 1))) ^ k * ((u * t).val : ZMod (3 ^ (k + 1))) := by
        push_cast; rfl

theorem three_pow_mul_low_only {a k : ℕ} (ha : a ≤ k) (z : ZMod (3 ^ k)) :
    (3 : ZMod (3 ^ k)) ^ a * z =
      (3 : ZMod (3 ^ k)) ^ a *
        ((zmodThreeProjLe (by omega : k - a ≤ k) z).val : ZMod (3 ^ k)) := by
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : NeZero (3 ^ (k - a)) := ⟨by positivity⟩
  set z_low := zmodThreeProjLe (by omega : k - a ≤ k) z
  have hmod : z.val % 3 ^ (k - a) = z_low.val := by
    have h1 : z_low = ((z.val : ℕ) : ZMod (3 ^ (k - a))) := by
      unfold z_low zmodThreeProjLe
      rw [← map_natCast (ZMod.castHom (Nat.pow_dvd_pow 3 (by omega : k - a ≤ k))
          (ZMod (3 ^ (k - a)))), ZMod.natCast_zmod_val]
    rw [h1, ZMod.val_natCast]
  set q := z.val / 3 ^ (k - a)
  have hq : z.val = z_low.val + 3 ^ (k - a) * q := by
    rw [← hmod, add_comm]
    exact (Nat.div_add_mod z.val (3 ^ (k - a))).symm
  have hpow : 3 ^ a * 3 ^ (k - a) = 3 ^ k := by rw [← pow_add, Nat.add_sub_cancel' ha]
  have hnat : 3 ^ a * z.val = 3 ^ a * z_low.val + 3 ^ k * q := by
    calc 3 ^ a * z.val
        = 3 ^ a * (z_low.val + 3 ^ (k - a) * q) := by rw [hq]
      _ = 3 ^ a * z_low.val + (3 ^ a * 3 ^ (k - a)) * q := by ring
      _ = 3 ^ a * z_low.val + 3 ^ k * q := by rw [hpow]
  calc (3 : ZMod (3 ^ k)) ^ a * z
      = ((3 ^ a * z.val : ℕ) : ZMod (3 ^ k)) := by push_cast; simp
    _ = ((3 ^ a * z_low.val + 3 ^ k * q : ℕ) : ZMod (3 ^ k)) := by rw [hnat]
    _ = ((3 ^ a * z_low.val : ℕ) : ZMod (3 ^ k)) := by
        rw [Nat.cast_add, Nat.cast_mul (3 ^ k) q, ZMod.natCast_self, zero_mul, add_zero]
    _ = (3 : ZMod (3 ^ k)) ^ a * (z_low.val : ZMod (3 ^ k)) := by push_cast; rfl

/-- Rewrite `tritTV` in terms of `zmodL1 (zmodDev ...)` over lower trits `z₀ : ZMod (3 ^ k)`. -/
theorem tritTV_eq_sum_zmodL1_dev (G l D k : ℕ) [NeZero D] :
    tritTV G l D k =
      ∑ s ∈ Finset.range (l * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ k),
        zmodL1 (zmodDev (fun t : ZMod 3 => capHist G l D (k + 1) s d (fromLowTrit k z₀ t))) := by
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  unfold tritTV tritTVOn capHist
  apply Finset.sum_congr rfl; intro s _
  apply Finset.sum_congr rfl; intro d _
  rw [← Equiv.sum_comp (zmodTritEquiv k).symm]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro z₀ _
  unfold zmodL1 zmodDev
  have hsum :
      ∑ t : ZMod 3, capHistOn G l D (k + 1) (fun _ => True) s d (fromLowTrit k z₀ t) =
        capHistOn G l D k (fun _ => True) s d z₀ := by
    rw [← sum_fiber_capHistOn_succ (fun _ => True) s d z₀]
    refine Finset.sum_bij (fun t _ => fromLowTrit k z₀ t) ?_ ?_ ?_ ?_
    · intro t _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, zmodThreeProj_fromLowTrit k z₀ t⟩
    · intro t₁ _ t₂ _ h
      have := congrArg (topTrit k) h
      simpa [topTrit_fromLowTrit] using this
    · intro z hz
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
      refine ⟨topTrit k z, Finset.mem_univ _, ?_⟩
      rw [← hz]
      exact fromLowTrit_proj_topTrit k z
    · intro _ _; rfl
  apply Finset.sum_congr rfl; intro t _
  change |capHistOn G l D (k + 1) (fun _ => True) s d (fromLowTrit k z₀ t) -
      capHistOn G l D k (fun _ => True) s d (zmodThreeProj k (fromLowTrit k z₀ t)) / 3| =
    |capHistOn G l D (k + 1) (fun _ => True) s d (fromLowTrit k z₀ t) -
      (∑ y : ZMod 3, capHistOn G l D (k + 1) (fun _ => True) s d (fromLowTrit k z₀ y)) / (3 : ℝ)|
  rw [zmodThreeProj_fromLowTrit, hsum]

/-- Specification of `m` pairwise-disjoint contiguous blocks `[a i, a i + l i)` inside `Fin n`. -/
structure BlockSpec (n m : ℕ) where
  a : Fin m → ℕ
  l : Fin m → ℕ
  hfit : ∀ i, a i + l i ≤ n
  hdisj : ∀ i j, i ≠ j → a i + l i ≤ a j ∨ a j + l j ≤ a i

namespace BlockSpec

/-- Exterior indices of `Fin n` not belonging to any block. -/
def Ext {n m : ℕ} (B : BlockSpec n m) : Type :=
  { p : Fin n // ∀ i : Fin m, ¬ (B.a i ≤ p.val ∧ p.val < B.a i + B.l i) }

instance {n m : ℕ} (B : BlockSpec n m) : Fintype B.Ext := by
  unfold Ext; infer_instance

instance {n m : ℕ} (B : BlockSpec n m) : DecidableEq B.Ext := by
  unfold Ext; infer_instance

/-- Decompose a word `w : Fin n → Fin G` into its exterior letters and `m` block slices. -/
noncomputable def wordEquiv {n m G : ℕ} (B : BlockSpec n m) :
    (Fin n → Fin G) ≃ (B.Ext → Fin G) × (∀ i : Fin m, Fin (B.l i) → Fin G) where
  toFun w := (fun e => w e.1, fun i j => w ⟨B.a i + j.val, by have := B.hfit i; omega⟩)
  invFun p idx :=
    if h : ∃ i : Fin m, B.a i ≤ idx.val ∧ idx.val < B.a i + B.l i then
      p.2 h.choose ⟨idx.val - B.a h.choose, by have := h.choose_spec; omega⟩
    else
      p.1 ⟨idx, fun i hi => h ⟨i, hi⟩⟩
  left_inv w := by
    funext idx
    dsimp only
    split_ifs with h
    · have hi := h.choose_spec
      congr 1
      apply Fin.ext
      dsimp only
      omega
    · rfl
  right_inv p := by
    rcases p with ⟨ext, blk⟩
    apply Prod.ext
    · funext ⟨idx, hidx⟩
      dsimp only
      have hneg : ¬ ∃ i : Fin m, B.a i ≤ idx.val ∧ idx.val < B.a i + B.l i := by
        rintro ⟨i, hi⟩; exact hidx i hi
      rw [dite_eq_right hneg]
    · funext i j
      dsimp only
      have hex : ∃ i' : Fin m, B.a i' ≤ B.a i + j.val ∧ B.a i + j.val < B.a i' + B.l i' :=
        ⟨i, by omega, by omega⟩
      rw [dite_eq_left hex]
      have hspec := hex.choose_spec
      have heq : hex.choose = i := by
        by_contra hne
        rcases B.hdisj hex.choose i hne with h1 | h2 <;> omega
      have h1 : blk hex.choose ⟨B.a i + j.val - B.a hex.choose, by omega⟩ =
          blk i ⟨B.a i + j.val - B.a i, by omega⟩ := by
        generalize_proofs hp1 hp2
        revert hp1
        rw [heq]
        intro _
        rfl
      rw [h1]
      congr 1
      apply Fin.ext
      dsimp only
      omega

/-- Partition any sum over `Fin n` into exterior indices plus the `m` disjoint blocks. -/
theorem sum_fin_split {n m : ℕ} (B : BlockSpec n m) {β : Type*} [AddCommMonoid β]
    (f : Fin n → β) :
    ∑ p : Fin n, f p =
      (∑ e : B.Ext, f e.1) +
        ∑ i : Fin m, ∑ j : Fin (B.l i), f ⟨B.a i + j.val, by have := B.hfit i; omega⟩ := by
  let inBlk : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun p : Fin n => B.a i ≤ p.val ∧ p.val < B.a i + B.l i)
  let extSet : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n => ∀ i : Fin m, ¬ (B.a i ≤ p.val ∧ p.val < B.a i + B.l i))
  have hblk_disj : ∀ i₁ ∈ (Finset.univ : Finset (Fin m)), ∀ i₂ ∈ (Finset.univ : Finset (Fin m)),
      i₁ ≠ i₂ → Disjoint (inBlk i₁) (inBlk i₂) := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [inBlk, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases B.hdisj i₁ i₂ hne with h1 | h2 <;> omega
  have hdisj_ext : Disjoint extSet (Finset.univ.biUnion inBlk) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [extSet, inBlk, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hp₁ hp₂
    rcases hp₂ with ⟨i, hi⟩
    exact hp₁ i hi
  have hunion : (Finset.univ : Finset (Fin n)) = extSet ∪ Finset.univ.biUnion inBlk := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, extSet, inBlk, Finset.mem_filter, true_and,
      Finset.mem_biUnion, true_iff]
    by_cases h : ∃ i : Fin m, B.a i ≤ p.val ∧ p.val < B.a i + B.l i
    · right; exact h
    · left; intro i hi; exact h ⟨i, hi⟩
  rw [hunion, Finset.sum_union hdisj_ext, Finset.sum_biUnion hblk_disj]
  congr 1
  · refine Finset.sum_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
    · intro _ _; rfl
  · apply Finset.sum_congr rfl; intro i _
    refine Finset.sum_bij (fun p hp =>
        ⟨p.val - B.a i, by have := (Finset.mem_filter.mp hp).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hv := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨B.a i + j.val, by have := B.hfit i; omega⟩, ?_, ?_⟩
      · simp only [inBlk, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply Fin.ext; dsimp only; omega
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      congr 1; apply Fin.ext; dsimp only; omega

/-- Product version of `sum_fin_split` for `capWordProb`. -/
theorem capWordProb_split {n m G : ℕ} (B : BlockSpec n m) (w : Fin n → Fin G) :
    capWordProb G n w =
      (∏ e : B.Ext, capProb G ((B.wordEquiv w).1 e)) *
        ∏ i : Fin m, capWordProb G (B.l i) ((B.wordEquiv w).2 i) := by
  let inBlk : Fin m → Finset (Fin n) := fun i =>
    Finset.univ.filter (fun p : Fin n => B.a i ≤ p.val ∧ p.val < B.a i + B.l i)
  let extSet : Finset (Fin n) :=
    Finset.univ.filter (fun p : Fin n => ∀ i : Fin m, ¬ (B.a i ≤ p.val ∧ p.val < B.a i + B.l i))
  have hblk_disj : ∀ i₁ ∈ (Finset.univ : Finset (Fin m)), ∀ i₂ ∈ (Finset.univ : Finset (Fin m)),
      i₁ ≠ i₂ → Disjoint (inBlk i₁) (inBlk i₂) := by
    intro i₁ _ i₂ _ hne
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [inBlk, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
    rcases B.hdisj i₁ i₂ hne with h1 | h2 <;> omega
  have hdisj_ext : Disjoint extSet (Finset.univ.biUnion inBlk) := by
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [extSet, inBlk, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hp₁ hp₂
    rcases hp₂ with ⟨i, hi⟩
    exact hp₁ i hi
  have hunion : (Finset.univ : Finset (Fin n)) = extSet ∪ Finset.univ.biUnion inBlk := by
    ext p
    simp only [Finset.mem_univ, Finset.mem_union, extSet, inBlk, Finset.mem_filter, true_and,
      Finset.mem_biUnion, true_iff]
    by_cases h : ∃ i : Fin m, B.a i ≤ p.val ∧ p.val < B.a i + B.l i
    · right; exact h
    · left; intro i hi; exact h ⟨i, hi⟩
  unfold capWordProb
  rw [hunion, Finset.prod_union hdisj_ext, Finset.prod_biUnion hblk_disj]
  congr 1
  · refine Finset.prod_bij (fun p hp => ⟨p, (Finset.mem_filter.mp hp).2⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ _ p₂ _ h; exact congrArg Subtype.val h
    · intro e _; exact ⟨e.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.2⟩, rfl⟩
    · intro _ _; rfl
  · apply Finset.prod_congr rfl; intro i _
    refine Finset.prod_bij (fun p hp =>
        ⟨p.val - B.a i, by have := (Finset.mem_filter.mp hp).2; omega⟩) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      have h1 := (Finset.mem_filter.mp hp₁).2
      have h2 := (Finset.mem_filter.mp hp₂).2
      have hv := Fin.mk.inj h
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨B.a i + j.val, by have := B.hfit i; omega⟩, ?_, ?_⟩
      · simp only [inBlk, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      · apply Fin.ext; dsimp only; omega
    · intro p hp
      have h1 := (Finset.mem_filter.mp hp).2
      dsimp only [wordEquiv]
      congr 2; apply Fin.ext; dsimp only; omega

/-- Prefix sum at any boundary `p` not strictly inside any block depends only on exterior letters
and block totals. -/
theorem gapPrefix_boundary {n m G : ℕ} (B : BlockSpec n m) (w : Fin n → Fin G)
    (p : ℕ) (hb : ∀ j : Fin m, p ≤ B.a j ∨ B.a j + B.l j ≤ p) :
    gapPrefix (toWord w) p =
      (∑ e ∈ (Finset.univ : Finset B.Ext).filter (fun e => e.1.val < p),
          (((B.wordEquiv w).1 e).val + 1)) +
        ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => B.a j + B.l j ≤ p),
          gapSum (toWord ((B.wordEquiv w).2 j)) := by
  unfold gapPrefix
  rw [Finset.sum_filter, B.sum_fin_split]
  congr 1
  · rw [Finset.sum_filter]
    rfl
  · rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : B.a j + B.l j ≤ p
    · rw [ite_eq_left hj]
      unfold gapSum toWord
      apply Finset.sum_congr rfl
      intro r _
      have hlt : B.a j + r.val < p := by omega
      simp [hlt, wordEquiv]
    · rw [ite_eq_right hj]
      have hle : p ≤ B.a j := by rcases hb j with h1 | h2 <;> [exact h1; exact absurd h2 hj]
      apply Finset.sum_eq_zero
      intro r _
      have hnot : ¬ (B.a j + r.val < p) := by omega
      simp [hnot]

/-- Prefix sum inside block `i` splits as prefix up to `B.a i` plus internal block prefix. -/
theorem gapPrefix_in_block {n m G : ℕ} (B : BlockSpec n m) (w : Fin n → Fin G)
    (i : Fin m) (r : Fin (B.l i)) :
    gapPrefix (toWord w) (B.a i + r.val + 1) =
      gapPrefix (toWord w) (B.a i) + gapPrefix (toWord ((B.wordEquiv w).2 i)) (r.val + 1) := by
  unfold gapPrefix
  have hdisj :
      Disjoint ((Finset.univ : Finset (Fin n)).filter (fun h => h.val < B.a i))
        ((Finset.univ : Finset (Fin n)).filter (fun h => B.a i ≤ h.val ∧ h.val < B.a i + r.val + 1)) := by
    rw [Finset.disjoint_left]
    intro h h1 h2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    omega
  have hunion :
      (Finset.univ : Finset (Fin n)).filter (fun h => h.val < B.a i + r.val + 1) =
        (Finset.univ : Finset (Fin n)).filter (fun h => h.val < B.a i) ∪
        (Finset.univ : Finset (Fin n)).filter (fun h => B.a i ≤ h.val ∧ h.val < B.a i + r.val + 1) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  rw [hunion, Finset.sum_union hdisj]
  congr 1
  refine Finset.sum_bij (fun h hh =>
      ⟨h.val - B.a i, by have := (Finset.mem_filter.mp hh).2; omega⟩) ?_ ?_ ?_ ?_
  · intro h hh
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hh ⊢
    omega
  · intro h₁ hh₁ h₂ hh₂ heq
    have h1 := (Finset.mem_filter.mp hh₁).2
    have h2 := (Finset.mem_filter.mp hh₂).2
    have hv := Fin.mk.inj heq
    exact Fin.ext (by omega)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
    refine ⟨⟨B.a i + j.val, by have := B.hfit i; omega⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    · apply Fin.ext; dsimp only; omega
  · intro h hh
    have h1 := (Finset.mem_filter.mp hh).2
    change (w h).val + 1 = (w ⟨B.a i + (h.val - B.a i), by have := B.hfit i; omega⟩).val + 1
    have heq : h = ⟨B.a i + (h.val - B.a i), by have := B.hfit i; omega⟩ :=
      Fin.ext (show h.val = B.a i + (h.val - B.a i) by omega)
    exact congrArg (fun x => (w x).val + 1) heq

/-- Odd-modulus decomposition of `wordBMod M` across exterior letters and `m` disjoint blocks. -/
theorem wordBMod_split {n m G M : ℕ} (hM : M % 2 = 1) (B : BlockSpec n m) (w : Fin n → Fin G) :
    wordBMod M (toWord w) =
      (∑ e : B.Ext, (3 : ZMod M) ^ e.1.val * (twoInvMod M) ^ (gapPrefix (toWord w) (e.1.val + 1))) +
      ∑ i : Fin m,
        (3 : ZMod M) ^ (B.a i) * (twoInvMod M) ^ (gapPrefix (toWord w) (B.a i)) *
          wordBMod M (toWord ((B.wordEquiv w).2 i)) := by
  rw [wordBMod_eq_sum hM, B.sum_fin_split]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [wordBMod_eq_sum hM, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hp := B.gapPrefix_in_block w i j
  dsimp only at hp ⊢
  rw [hp, pow_add, pow_add]
  ring

end BlockSpec

/-- **Equation `(9)`**: Disjoint-block convolution upper bound on `tritTV`. -/
theorem tritTV_le_prod_blocks {G n D m : ℕ} [NeZero D] (hD : D % 2 = 1) (hG : 1 ≤ G)
    (hm : 1 ≤ m) (B : BlockSpec n m) (k : ℕ) (ha : ∀ i, B.a i ≤ k) :
    tritTV G n D k ≤ ∏ i : Fin m, tritTV G (B.l i) D (k - B.a i) := by
  classical
  have : NeZero (3 ^ (k + 1)) := ⟨by positivity⟩
  have : NeZero (3 ^ k) := ⟨by positivity⟩
  have : ∀ i : Fin m, NeZero (3 ^ (k - B.a i)) := fun _ => ⟨by positivity⟩
  have : ∀ i : Fin m, NeZero (3 ^ (k - B.a i + 1)) := fun _ => ⟨by positivity⟩
  -- Revealed data type: exterior letters + per-block (sum, D-residue, lower trits).
  let Triple : Fin m → Type := fun i =>
    Fin (B.l i * G + 1) × ZMod D × ZMod (3 ^ (k - B.a i))
  let Rev : Type := (B.Ext → Fin G) × (∀ i : Fin m, Triple i)
  let fibType : (i : Fin m) → Triple i → Type := fun i tr =>
    { b : Fin (B.l i) → Fin G //
      gapSum (toWord b) = tr.1.val ∧
      wordBMod D (toWord b) = tr.2.1 ∧
      wordBMod (3 ^ (k - B.a i)) (toWord b) = tr.2.2 }
  -- Helper: boundary prefix sum computed purely from `r : Rev`.
  let prefOf (r : Rev) (p : ℕ) : ℕ :=
    (∑ e ∈ (Finset.univ : Finset B.Ext).filter (fun e => e.1.val < p), ((r.1 e).val + 1)) +
      ∑ j ∈ (Finset.univ : Finset (Fin m)).filter (fun j => B.a j + B.l j ≤ p), (r.2 j).1.val
  have hpref_eq : ∀ (w : Fin n → Fin G) (r : Rev)
      (hext : (B.wordEquiv w).1 = r.1)
      (hsums : ∀ i, gapSum (toWord ((B.wordEquiv w).2 i)) = (r.2 i).1.val)
      (p : ℕ) (hb : ∀ j : Fin m, p ≤ B.a j ∨ B.a j + B.l j ≤ p),
      gapPrefix (toWord w) p = prefOf r p := by
    intro w r hext hsums p hb
    rw [B.gapPrefix_boundary w p hb]
    unfold prefOf
    congr 1
    · apply Finset.sum_congr rfl; intro e _; rw [hext]
    · apply Finset.sum_congr rfl; intro j _; exact hsums j
  have hb_block : ∀ i j : Fin m, B.a i ≤ B.a j ∨ B.a j + B.l j ≤ B.a i := by
    intro i j
    by_cases hij : i = j
    · left; subst hij; exact le_rfl
    · rcases B.hdisj i j hij with h1 | h2
      · left; omega
      · right; exact h2
  have hb_ext : ∀ (e : B.Ext) (j : Fin m), e.1.val + 1 ≤ B.a j ∨ B.a j + B.l j ≤ e.1.val + 1 := by
    intro e j
    have he := e.2 j
    omega
  -- Total sum, D-residue, lower-k trits, carry, and block units determined by `r : Rev`.
  let sumOf (r : Rev) : ℕ :=
    (∑ e : B.Ext, ((r.1 e).val + 1)) + ∑ i : Fin m, (r.2 i).1.val
  let dOf (r : Rev) : ZMod D :=
    (∑ e : B.Ext, (3 : ZMod D) ^ e.1.val * (twoInvMod D) ^ (prefOf r (e.1.val + 1))) +
      ∑ i : Fin m, (3 : ZMod D) ^ (B.a i) * (twoInvMod D) ^ (prefOf r (B.a i)) * (r.2 i).2.1
  let zLowOf (r : Rev) : ZMod (3 ^ k) :=
    (∑ e : B.Ext, (3 : ZMod (3 ^ k)) ^ e.1.val * (twoInvMod (3 ^ k)) ^ (prefOf r (e.1.val + 1))) +
      ∑ i : Fin m,
        (3 : ZMod (3 ^ k)) ^ (B.a i) * (twoInvMod (3 ^ k)) ^ (prefOf r (B.a i)) *
          ((r.2 i).2.2.val : ZMod (3 ^ k))
  let fixedZ (r : Rev) : ZMod (3 ^ (k + 1)) :=
    (∑ e : B.Ext, (3 : ZMod (3 ^ (k + 1))) ^ e.1.val *
        (twoInvMod (3 ^ (k + 1))) ^ (prefOf r (e.1.val + 1))) +
      ∑ i : Fin m,
        (3 : ZMod (3 ^ (k + 1))) ^ (B.a i) * (twoInvMod (3 ^ (k + 1))) ^ (prefOf r (B.a i)) *
          ((r.2 i).2.2.val : ZMod (3 ^ (k + 1)))
  let carryOf (r : Rev) : ZMod 3 := topTrit k (fixedZ r)
  let unitOf (r : Rev) (i : Fin m) : ZMod 3 :=
    (twoInvMod 3) ^ (prefOf r (B.a i))
  let extWeight (ext : B.Ext → Fin G) : ℝ := ∏ e : B.Ext, capProb G (ext e)
  -- For a word `w`, its revealed tuple `revOf w : Rev`.
  let revOf (w : Fin n → Fin G) : Rev :=
    ((B.wordEquiv w).1, fun i =>
      (⟨gapSum (toWord ((B.wordEquiv w).2 i)),
        Nat.lt_succ_of_le (gapSum_toWord_le ((B.wordEquiv w).2 i))⟩,
       wordBMod D (toWord ((B.wordEquiv w).2 i)),
       wordBMod (3 ^ (k - B.a i)) (toWord ((B.wordEquiv w).2 i))))
  -- Verify `revOf w` determines `gapSum`, `wordBMod D`, `wordBMod (3^k)`, and `topTrit k`.
  have hsum_rev : ∀ w : Fin n → Fin G, gapSum (toWord w) = sumOf (revOf w) := by
    intro w
    unfold gapSum toWord sumOf revOf
    rw [B.sum_fin_split]
    rfl
  have hd_rev : ∀ w : Fin n → Fin G, wordBMod D (toWord w) = dOf (revOf w) := by
    intro w
    rw [B.wordBMod_split hD w]
    unfold dOf
    congr 1
    · apply Finset.sum_congr rfl; intro e _
      rw [hpref_eq w (revOf w) rfl (fun _ => rfl) (e.1.val + 1) (hb_ext e)]
    · apply Finset.sum_congr rfl; intro i _
      rw [hpref_eq w (revOf w) rfl (fun _ => rfl) (B.a i) (hb_block i)]
  have hzlow_rev : ∀ w : Fin n → Fin G, wordBMod (3 ^ k) (toWord w) = zLowOf (revOf w) := by
    intro w
    rw [B.wordBMod_split (three_pow_odd k) w]
    unfold zLowOf
    congr 1
    · apply Finset.sum_congr rfl; intro e _
      rw [hpref_eq w (revOf w) rfl (fun _ => rfl) (e.1.val + 1) (hb_ext e)]
    · apply Finset.sum_congr rfl; intro i _
      rw [hpref_eq w (revOf w) rfl (fun _ => rfl) (B.a i) (hb_block i)]
      have h3 := three_pow_mul_low_only (ha i) (wordBMod (3 ^ k) (toWord ((B.wordEquiv w).2 i)))
      rw [zmodThreeProjLe_wordBMod] at h3
      calc (3 : ZMod (3 ^ k)) ^ B.a i * (twoInvMod (3 ^ k)) ^ prefOf (revOf w) (B.a i) *
            wordBMod (3 ^ k) (toWord ((B.wordEquiv w).2 i))
          = (twoInvMod (3 ^ k)) ^ prefOf (revOf w) (B.a i) *
              ((3 : ZMod (3 ^ k)) ^ B.a i * wordBMod (3 ^ k) (toWord ((B.wordEquiv w).2 i))) := by
              ring
        _ = (twoInvMod (3 ^ k)) ^ prefOf (revOf w) (B.a i) *
              ((3 : ZMod (3 ^ k)) ^ B.a i *
                ((wordBMod (3 ^ (k - B.a i)) (toWord ((B.wordEquiv w).2 i))).val : ZMod (3 ^ k))) := by
              rw [h3]
        _ = (3 : ZMod (3 ^ k)) ^ B.a i * (twoInvMod (3 ^ k)) ^ prefOf (revOf w) (B.a i) *
              ((wordBMod (3 ^ (k - B.a i)) (toWord ((B.wordEquiv w).2 i))).val : ZMod (3 ^ k)) := by
              ring
  have htrit_rev : ∀ w : Fin n → Fin G,
      topTrit k (wordBMod (3 ^ (k + 1)) (toWord w)) =
        carryOf (revOf w) +
          ∑ i : Fin m, unitOf (revOf w) i *
            topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i))) := by
    intro w
    have hsplit :
        wordBMod (3 ^ (k + 1)) (toWord w) =
          fixedZ (revOf w) +
            (3 : ZMod (3 ^ (k + 1))) ^ k *
              ((∑ i : Fin m, unitOf (revOf w) i *
                  topTrit (k - B.a i)
                    (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i)))).val :
                ZMod (3 ^ (k + 1))) := by
      rw [B.wordBMod_split (three_pow_odd (k + 1)) w]
      have hterm : ∀ i : Fin m,
          (3 : ZMod (3 ^ (k + 1))) ^ B.a i *
              (twoInvMod (3 ^ (k + 1))) ^ gapPrefix (toWord w) (B.a i) *
              wordBMod (3 ^ (k + 1)) (toWord ((B.wordEquiv w).2 i)) =
          (3 : ZMod (3 ^ (k + 1))) ^ B.a i *
              (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i) *
              (((revOf w).2 i).2.2.val : ZMod (3 ^ (k + 1))) +
          (3 : ZMod (3 ^ (k + 1))) ^ k *
              ((unitOf (revOf w) i *
                topTrit (k - B.a i)
                  (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i)))).val :
                ZMod (3 ^ (k + 1))) := by
        intro i
        rw [hpref_eq w (revOf w) rfl (fun _ => rfl) (B.a i) (hb_block i)]
        have h3 := three_pow_mul_split (ha i)
          (wordBMod (3 ^ (k + 1)) (toWord ((B.wordEquiv w).2 i)))
        rw [zmodThreeProjLe_wordBMod, zmodThreeProjLe_wordBMod] at h3
        have hc_cast :
            zmodThreeProjLe (by omega : 1 ≤ k + 1)
              ((twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i)) =
            (unitOf (revOf w) i : ZMod (3 ^ 1)) := by
          unfold zmodThreeProjLe unitOf
          rw [map_pow, zmod_castHom_twoInvMod _ (three_pow_odd (k + 1))]
        have hmul3 := three_pow_mul_zmod3_cast k
          ((twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i))
          (topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i))))
        rw [hc_cast] at hmul3
        calc (3 : ZMod (3 ^ (k + 1))) ^ B.a i *
              (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i) *
              wordBMod (3 ^ (k + 1)) (toWord ((B.wordEquiv w).2 i))
            = (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i) *
                ((3 : ZMod (3 ^ (k + 1))) ^ B.a i *
                  wordBMod (3 ^ (k + 1)) (toWord ((B.wordEquiv w).2 i))) := by ring
          _ = (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i) *
                ((3 : ZMod (3 ^ (k + 1))) ^ B.a i *
                  (((revOf w).2 i).2.2.val : ZMod (3 ^ (k + 1))) +
                (3 : ZMod (3 ^ (k + 1))) ^ k *
                  ((topTrit (k - B.a i)
                    (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i)))).val :
                    ZMod (3 ^ (k + 1)))) := by rw [h3]
          _ = (3 : ZMod (3 ^ (k + 1))) ^ B.a i *
                (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i) *
                (((revOf w).2 i).2.2.val : ZMod (3 ^ (k + 1))) +
              (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i) *
                ((3 : ZMod (3 ^ (k + 1))) ^ k *
                  ((topTrit (k - B.a i)
                    (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i)))).val :
                    ZMod (3 ^ (k + 1)))) := by ring
          _ = (3 : ZMod (3 ^ (k + 1))) ^ B.a i *
                (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (B.a i) *
                (((revOf w).2 i).2.2.val : ZMod (3 ^ (k + 1))) +
              (3 : ZMod (3 ^ (k + 1))) ^ k *
                ((unitOf (revOf w) i *
                  topTrit (k - B.a i)
                    (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i)))).val :
                  ZMod (3 ^ (k + 1))) := by rw [hmul3]
      simp_rw [hterm, Finset.sum_add_distrib]
      have hext_eq :
          ∑ e : B.Ext, (3 : ZMod (3 ^ (k + 1))) ^ e.1.val *
              (twoInvMod (3 ^ (k + 1))) ^ gapPrefix (toWord w) (e.1.val + 1) =
          ∑ e : B.Ext, (3 : ZMod (3 ^ (k + 1))) ^ e.1.val *
              (twoInvMod (3 ^ (k + 1))) ^ prefOf (revOf w) (e.1.val + 1) := by
        apply Finset.sum_congr rfl; intro e _
        rw [hpref_eq w (revOf w) rfl (fun _ => rfl) (e.1.val + 1) (hb_ext e)]
      rw [hext_eq, ← add_assoc]
      congr 1
      have hsum_mod3 : ∀ (f : Fin m → ZMod 3),
          ∑ i : Fin m, (3 : ZMod (3 ^ (k + 1))) ^ k * ((f i).val : ZMod (3 ^ (k + 1))) =
            (3 : ZMod (3 ^ (k + 1))) ^ k * (((∑ i : Fin m, f i).val : ℕ) : ZMod (3 ^ (k + 1))) := by
        intro f
        rw [← Finset.mul_sum]
        have hmod : (∑ i : Fin m, (f i).val) % 3 = (∑ i : Fin m, f i).val := by
          have hcast : ((∑ i : Fin m, (f i).val : ℕ) : ZMod 3) = ∑ i : Fin m, f i := by
            push_cast; simp
          rw [← hcast, ZMod.val_natCast]
        set q := (∑ i : Fin m, (f i).val) / 3
        have hq : ∑ i : Fin m, (f i).val = (∑ i : Fin m, f i).val + 3 * q := by
          have := Nat.div_add_mod (∑ i : Fin m, (f i).val) 3
          omega
        have hnat :
            3 ^ k * (∑ i : Fin m, (f i).val) =
              3 ^ k * (∑ i : Fin m, f i).val + 3 ^ (k + 1) * q := by
          calc 3 ^ k * (∑ i : Fin m, (f i).val)
              = 3 ^ k * ((∑ i : Fin m, f i).val + 3 * q) := by rw [hq]
            _ = 3 ^ k * (∑ i : Fin m, f i).val + (3 ^ k * 3) * q := by ring
            _ = 3 ^ k * (∑ i : Fin m, f i).val + 3 ^ (k + 1) * q := by rw [← pow_succ]
        calc (3 : ZMod (3 ^ (k + 1))) ^ k * ∑ i : Fin m, ((f i).val : ZMod (3 ^ (k + 1)))
            = ((3 ^ k * ∑ i : Fin m, (f i).val : ℕ) : ZMod (3 ^ (k + 1))) := by
              push_cast; rfl
          _ = ((3 ^ k * (∑ i : Fin m, f i).val + 3 ^ (k + 1) * q : ℕ) : ZMod (3 ^ (k + 1))) := by
              rw [hnat]
          _ = ((3 ^ k * (∑ i : Fin m, f i).val : ℕ) : ZMod (3 ^ (k + 1))) := by
              rw [Nat.cast_add, Nat.cast_mul (3 ^ (k + 1)) q, ZMod.natCast_self, zero_mul, add_zero]
          _ = (3 : ZMod (3 ^ (k + 1))) ^ k * (((∑ i : Fin m, f i).val : ℕ) : ZMod (3 ^ (k + 1))) := by
              push_cast; rfl
      exact hsum_mod3 _
    rw [hsplit, topTrit_add_mul_three_pow]
  -- Define conditional unnormalized top-trit measure `ν r : ZMod 3 → ℝ` for each `r : Rev`.
  let ν (r : Rev) (t : ZMod 3) : ℝ :=
    ∑ w ∈ Finset.univ.filter (fun w : Fin n → Fin G =>
        revOf w = r ∧ topTrit k (wordBMod (3 ^ (k + 1)) (toWord w)) = t),
      capWordProb G n w
  -- Step 1: Rewrite `capHist` at `(s, d, fromLowTrit k z₀ t)` as sum of `ν r t` over compatible `r`.
  have hhist_eq : ∀ (s : ℕ) (d : ZMod D) (z₀ : ZMod (3 ^ k)) (t : ZMod 3),
      capHist G n D (k + 1) s d (fromLowTrit k z₀ t) =
        ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r =>
            sumOf r = s ∧ dOf r = d ∧ zLowOf r = z₀), ν r t := by
    intro s d z₀ t
    unfold capHist capHistOn ν
    rw [← Finset.sum_biUnion]
    · congr 1
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
      constructor
      · rintro ⟨hs, hd, hz⟩
        refine ⟨revOf w, ⟨?_, ?_, ?_⟩, rfl, ?_⟩
        · rw [← hsum_rev w, hs]
        · rw [← hd_rev w, hd]
        · rw [← hzlow_rev w, ← zmodThreeProjLe_wordBMod (Nat.le_succ k) (toWord w), hz]
          exact zmodThreeProj_fromLowTrit k z₀ t
        · rw [hz, topTrit_fromLowTrit]
      · rintro ⟨r, ⟨hs, hd, hz₀⟩, hrev, ht⟩
        refine ⟨?_, ?_, ?_⟩
        · rw [hsum_rev w, hrev, hs]
        · rw [hd_rev w, hrev, hd]
        · rw [← fromLowTrit_proj_topTrit k (wordBMod (3 ^ (k + 1)) (toWord w)), ht]
          congr 1
          change zmodThreeProjLe (Nat.le_succ k) (wordBMod (3 ^ (k + 1)) (toWord w)) = z₀
          rw [zmodThreeProjLe_wordBMod, hzlow_rev w, hrev, hz₀]
    · intro r₁ _ r₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro w hw₁ hw₂
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw₁ hw₂
      exact hne (hw₁.1.symm.trans hw₂.1)
  -- Step 2: Bound `tritTV G n D k ≤ ∑ r : Rev, zmodL1 (zmodDev (ν r))`.
  have htv_le_sum : tritTV G n D k ≤ ∑ r : Rev, zmodL1 (zmodDev (ν r)) := by
    rw [tritTV_eq_sum_zmodL1_dev]
    calc ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ k),
          zmodL1 (zmodDev (fun t : ZMod 3 => capHist G n D (k + 1) s d (fromLowTrit k z₀ t)))
        = ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ k),
            zmodL1 (zmodDev (fun t : ZMod 3 =>
              ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r =>
                sumOf r = s ∧ dOf r = d ∧ zLowOf r = z₀), ν r t)) := by
          apply Finset.sum_congr rfl; intro s _
          apply Finset.sum_congr rfl; intro d _
          apply Finset.sum_congr rfl; intro z₀ _
          congr 2; funext t; exact hhist_eq s d z₀ t
      _ ≤ ∑ s ∈ Finset.range (n * G + 1), ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ k),
            ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r =>
              sumOf r = s ∧ dOf r = d ∧ zLowOf r = z₀), zmodL1 (zmodDev (ν r)) := by
          apply Finset.sum_le_sum; intro s _
          apply Finset.sum_le_sum; intro d _
          apply Finset.sum_le_sum; intro z₀ _
          exact zmodL1_dev_sum_le _ (fun r => ν r)
      _ ≤ ∑ r : Rev, zmodL1 (zmodDev (ν r)) := by
          have h1 : ∀ s d,
              ∑ z₀ : ZMod (3 ^ k),
                ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r =>
                  sumOf r = s ∧ dOf r = d ∧ zLowOf r = z₀), zmodL1 (zmodDev (ν r)) =
              ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s ∧ dOf r = d),
                zmodL1 (zmodDev (ν r)) := by
            intro s d
            rw [← Finset.sum_biUnion]
            · congr 1; ext r; simp
            · intro z₁ _ z₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro r hr₁ hr₂
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
              exact hne (hr₁.2.2.symm.trans hr₂.2.2)
          simp_rw [h1]
          have h2 : ∀ s,
              ∑ d : ZMod D,
                ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s ∧ dOf r = d),
                  zmodL1 (zmodDev (ν r)) =
              ∑ r ∈ (Finset.univ : Finset Rev).filter (fun r => sumOf r = s),
                zmodL1 (zmodDev (ν r)) := by
            intro s
            rw [← Finset.sum_biUnion]
            · congr 1; ext r; simp
            · intro d₁ _ d₂ _ hne
              change Disjoint _ _
              rw [Finset.disjoint_left]
              intro r hr₁ hr₂
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
              exact hne (hr₁.2.symm.trans hr₂.2)
          simp_rw [h2]
          rw [← Finset.sum_biUnion]
          · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ => zmodL1_nonneg _)
          · intro s₁ _ s₂ _ hne
            change Disjoint _ _
            rw [Finset.disjoint_left]
            intro r hr₁ hr₂
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr₁ hr₂
            exact hne (hr₁.symm.trans hr₂)
  -- Step 3: Express `ν r` via `pushMeasFin` and bound `zmodL1 (zmodDev (ν r))`.
  have hν_bound : ∀ r : Rev,
      zmodL1 (zmodDev (ν r)) ≤
        extWeight r.1 *
          ∏ i : Fin m,
            zmodL1 (zmodDev (fun t : ZMod 3 =>
              capHist G (B.l i) D (k - B.a i + 1) (r.2 i).1.val (r.2 i).2.1
                (fromLowTrit (k - B.a i) (r.2 i).2.2 t))) := by
    intro r
    let X_blk : (i : Fin m) → fibType i (r.2 i) → ZMod 3 := fun i b =>
      unitOf r i * topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord b.1))
    let w_blk : (i : Fin m) → fibType i (r.2 i) → ℝ := fun i b => capWordProb G (B.l i) b.1
    have hν_eq : ν r = fun t =>
        extWeight r.1 *
          pushMeasFin m (fun i => fibType i (r.2 i)) w_blk X_blk (Equiv.subRight (carryOf r) t) := by
      funext t
      unfold ν pushMeasFin pushMeas
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun w hw => fun i =>
          ⟨(B.wordEquiv w).2 i, by
            have hrev := (Finset.mem_filter.mp hw).2.1
            have hi := congrFun (congrArg Prod.snd hrev) i
            refine ⟨?_, ?_, ?_⟩
            · exact congrArg (fun x => x.1.val) hi
            · exact congrArg (fun x => x.2.1) hi
            · exact congrArg (fun x => x.2.2) hi⟩) ?_ ?_ ?_ ?_
      · intro w hw
        have hw' := (Finset.mem_filter.mp hw).2
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply]
        have htr := htrit_rev w
        rw [hw'.1] at htr
        have hEq : carryOf r + ∑ i : Fin m,
            unitOf r i * topTrit (k - B.a i)
              (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i))) = t :=
          htr.symm.trans hw'.2
        change ∑ i : Fin m,
            unitOf r i * topTrit (k - B.a i)
              (wordBMod (3 ^ (k - B.a i + 1)) (toWord ((B.wordEquiv w).2 i))) = t - carryOf r
        linear_combination hEq
      · intro w₁ hw₁ w₂ hw₂ heq
        have hrev1 := (Finset.mem_filter.mp hw₁).2.1
        have hrev2 := (Finset.mem_filter.mp hw₂).2.1
        apply B.wordEquiv.injective
        apply Prod.ext
        · exact (congrArg Prod.fst hrev1).trans (congrArg Prod.fst hrev2).symm
        · funext i
          exact congrArg Subtype.val (congrFun heq i)
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.subRight_apply] at hb
        let w := B.wordEquiv.symm (r.1, fun i => (b i).1)
        have hweq : B.wordEquiv w = (r.1, fun i => (b i).1) := B.wordEquiv.apply_symm_apply _
        have hrevw : revOf w = r := by
          unfold revOf
          rw [hweq]
          apply Prod.ext
          · rfl
          · funext i
            have hbi := (b i).2
            apply Prod.ext
            · exact Fin.ext hbi.1
            · exact Prod.ext hbi.2.1 hbi.2.2
        refine ⟨w, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hrevw, ?_⟩
          have htr := htrit_rev w
          rw [hrevw] at htr
          have hblk : ∀ i, (B.wordEquiv w).2 i = (b i).1 := fun i =>
            congrFun (congrArg Prod.snd hweq) i
          simp_rw [hblk] at htr
          rw [htr]
          change carryOf r + ∑ i : Fin m, X_blk i (b i) = t
          rw [hb]
          ring
        · funext i
          apply Subtype.ext
          exact congrFun (congrArg Prod.snd hweq) i
      · intro w hw
        have hrev := (Finset.mem_filter.mp hw).2.1
        rw [B.capWordProb_split w]
        congr 1
        · unfold extWeight; rw [congrArg Prod.fst hrev]
    have hext_nn : 0 ≤ extWeight r.1 :=
      Finset.prod_nonneg (fun e _ => capProb_nonneg G (r.1 e))
    rw [hν_eq, zmodL1_dev_smul hext_nn, zmodL1_dev_comp_equiv (Equiv.subRight (carryOf r))]
    apply mul_le_mul_of_nonneg_left _ hext_nn
    calc zmodL1 (zmodDev (pushMeasFin m (fun i => fibType i (r.2 i)) w_blk X_blk))
        ≤ ∏ i : Fin m, zmodL1 (zmodDev (pushMeas (w_blk i) (X_blk i))) :=
          zmodL1_dev_pushMeasFin_le hm _ _ _
      _ = ∏ i : Fin m,
            zmodL1 (zmodDev (fun t : ZMod 3 =>
              capHist G (B.l i) D (k - B.a i + 1) (r.2 i).1.val (r.2 i).2.1
                (fromLowTrit (k - B.a i) (r.2 i).2.2 t))) := by
          apply Finset.prod_congr rfl; intro i _
          have hu : IsUnit (unitOf r i) :=
            (isUnit_twoInvMod (by norm_num : 3 % 2 = 1)).pow _
          obtain ⟨u, hu_eq⟩ := hu
          let eMul : ZMod 3 ≃ ZMod 3 := Units.mulLeft u
          rw [← zmodL1_dev_comp_equiv eMul (pushMeas (w_blk i) (X_blk i))]
          congr 2; funext t
          unfold pushMeas capHist capHistOn w_blk X_blk
          refine Finset.sum_bij (fun b _ => b.1) ?_ ?_ ?_ ?_
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
            refine ⟨b.2.1, b.2.2.1, ?_⟩
            have hmul : (u : ZMod 3) * topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord b.1)) =
                (u : ZMod 3) * t := by simpa [hu_eq, eMul] using hb
            have hteq : topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord b.1)) = t := by
              calc topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord b.1))
                  = u.inv * ((u : ZMod 3) * topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord b.1))) := by
                    rw [← mul_assoc, u.inv_val, one_mul]
                _ = u.inv * ((u : ZMod 3) * t) := by rw [hmul]
                _ = t := by rw [← mul_assoc, u.inv_val, one_mul]
            rw [← fromLowTrit_proj_topTrit (k - B.a i) (wordBMod (3 ^ (k - B.a i + 1)) (toWord b.1)),
              hteq]
            congr 1
            change zmodThreeProjLe (Nat.le_succ (k - B.a i))
              (wordBMod (3 ^ (k - B.a i + 1)) (toWord b.1)) = (r.2 i).2.2
            rw [zmodThreeProjLe_wordBMod, b.2.2.2]
          · intro b₁ _ b₂ _ h; exact Subtype.ext h
          · intro b hb
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
            have hlow : wordBMod (3 ^ (k - B.a i)) (toWord b) = (r.2 i).2.2 := by
              rw [← zmodThreeProjLe_wordBMod (Nat.le_succ (k - B.a i)) (toWord b), hb.2.2]
              exact zmodThreeProj_fromLowTrit _ _ _
            refine ⟨⟨b, hb.1, hb.2.1, hlow⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [hb.2.2, topTrit_fromLowTrit]
            simp [hu_eq, eMul]
          · intro _ _; rfl
  -- Step 4: Sum over `r : Rev` and factor via `Fintype.prod_sum`.
  calc tritTV G n D k
      ≤ ∑ r : Rev, zmodL1 (zmodDev (ν r)) := htv_le_sum
    _ ≤ ∑ r : Rev, extWeight r.1 *
          ∏ i : Fin m,
            zmodL1 (zmodDev (fun t : ZMod 3 =>
              capHist G (B.l i) D (k - B.a i + 1) (r.2 i).1.val (r.2 i).2.1
                (fromLowTrit (k - B.a i) (r.2 i).2.2 t))) :=
        Finset.sum_le_sum (fun r _ => hν_bound r)
    _ = (∑ ext : B.Ext → Fin G, extWeight ext) *
          ∑ trs : (∀ i : Fin m, Triple i),
            ∏ i : Fin m,
              zmodL1 (zmodDev (fun t : ZMod 3 =>
                capHist G (B.l i) D (k - B.a i + 1) (trs i).1.val (trs i).2.1
                  (fromLowTrit (k - B.a i) (trs i).2.2 t))) := by
        rw [Fintype.sum_prod_type]
        simp_rw [← Finset.mul_sum]
        rw [← Finset.sum_mul]
    _ = 1 * ∏ i : Fin m,
          ∑ tr : Triple i,
            zmodL1 (zmodDev (fun t : ZMod 3 =>
              capHist G (B.l i) D (k - B.a i + 1) tr.1.val tr.2.1
                (fromLowTrit (k - B.a i) tr.2.2 t))) := by
        congr 1
        · unfold extWeight
          rw [← Fintype.prod_sum (fun (_ : B.Ext) (x : Fin G) => capProb G x)]
          simp [sum_capProb_eq_one hG]
        · exact (Fintype.prod_sum (fun i (tr : Triple i) =>
            zmodL1 (zmodDev (fun t : ZMod 3 =>
              capHist G (B.l i) D (k - B.a i + 1) tr.1.val tr.2.1
                (fromLowTrit (k - B.a i) tr.2.2 t))))).symm
    _ = ∏ i : Fin m, tritTV G (B.l i) D (k - B.a i) := by
        rw [one_mul]
        apply Finset.prod_congr rfl; intro i _
        rw [tritTV_eq_sum_zmodL1_dev]
        rw [Fintype.sum_prod_type]
        simp_rw [Fintype.sum_prod_type]
        exact Fin.sum_univ_eq_sum_range
          (fun s => ∑ d : ZMod D, ∑ z₀ : ZMod (3 ^ (k - B.a i)),
            zmodL1 (zmodDev (fun t : ZMod 3 =>
              capHist G (B.l i) D (k - B.a i + 1) s d (fromLowTrit (k - B.a i) z₀ t))))
          (B.l i * G + 1)

end CollatzConjecture.AffineCriterion
