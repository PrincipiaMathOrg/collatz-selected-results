import SelectedResults.Proofs.AffineRank.HartCriterion.Base
import SelectedResults.Proofs.AffineRank.HartCriterion.OddGaps

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineCriterionEquidist`
-/

namespace CollatzConjecture.AffineCriterion

open Function Finset Real

private theorem sum_periodic_range {P : ℕ} {h : ℕ → ℝ}
    (hper : ∀ y t, h (y + P * t) = h y) (k : ℕ) :
    ∑ y ∈ Finset.range (k * P), h y = (k : ℝ) * ∑ y ∈ Finset.range P, h y := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Finset.sum_range_add, ih]
    have hshift : ∑ y ∈ Finset.range P, h (k * P + y) = ∑ y ∈ Finset.range P, h y := by
      apply Finset.sum_congr rfl
      intro y _
      rw [Nat.add_comm, Nat.mul_comm, hper]
    rw [hshift]
    push_cast
    ring

private theorem sum_periodic_Icc_le {P Y : ℕ} (hP : 0 < P) {h : ℕ → ℝ}
    (hnn : ∀ y, 0 ≤ h y) (hper : ∀ y t, h (y + P * t) = h y) :
    ∑ y ∈ Finset.Icc 1 Y, h y ≤ (((Y / P + 1 : ℕ) : ℝ)) * ∑ y ∈ Finset.range P, h y := by
  have hsub : Finset.Icc 1 Y ⊆ Finset.range ((Y / P + 1) * P) := by
    intro y hy
    rw [Finset.mem_Icc] at hy
    rw [Finset.mem_range]
    have hlt : Y < (Y / P + 1) * P := by
      have hdiv := Nat.div_add_mod Y P
      have hmod := Nat.mod_lt Y hP
      rw [Nat.add_mul, one_mul, Nat.mul_comm]
      omega
    omega
  calc ∑ y ∈ Finset.Icc 1 Y, h y
      ≤ ∑ y ∈ Finset.range ((Y / P + 1) * P), h y :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun y _ _ => hnn y)
    _ = (((Y / P + 1 : ℕ) : ℝ)) * ∑ y ∈ Finset.range P, h y :=
        sum_periodic_range hper (Y / P + 1)

private theorem wordCompat_unique_in_window {n s a : ℕ} {w : Fin n → ℕ} {y₁ y₂ : ℕ}
    (h1 : wordCompat n s w y₁) (h2 : wordCompat n s w y₂)
    (hy1 : a ≤ y₁ ∧ y₁ < a + 3 ^ n) (hy2 : a ≤ y₂ ∧ y₂ < a + 3 ^ n) :
    y₁ = y₂ := by
  have hcop : Nat.Coprime (3 ^ n) (2 ^ s) :=
    ((by decide : Nat.Coprime 3 2).pow_left n).pow_right s
  have hsame : ∀ u v : ℕ, u ≤ v → v < u + 3 ^ n →
      wordCompat n s w u → wordCompat n s w v → u = v := by
    intro u v huv hlt hu hv
    unfold wordCompat at hu hv
    have hdiff : 3 ^ n ∣ 2 ^ s * (v - u) := by
      rw [Nat.mul_sub_left_distrib]
      exact dvd_sub_of_mod_eq (Nat.mul_le_mul_left _ huv) (hv.trans hu.symm)
    have hdvd := hcop.dvd_of_dvd_mul_left hdiff
    obtain ⟨k, hk⟩ := hdvd
    cases k with
    | zero => omega
    | succ k =>
      have : 3 ^ n ≤ v - u := by rw [hk]; nlinarith
      omega
  rcases le_total y₁ y₂ with hle | hle
  · exact hsame y₁ y₂ hle (by omega) h1 h2
  · exact (hsame y₂ y₁ hle (by omega) h2 h1).symm

private theorem sum_sdiff_bound {α : Type*} [DecidableEq α] (S T : Finset α) (F : α → ℝ)
    (hF : ∀ a, |F a| ≤ 1) :
    |∑ a ∈ S, F a - ∑ a ∈ T, F a| ≤ ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by
  have hdisj1 : Disjoint (S ∩ T) (S \ T) :=
    Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
  have hdisj2 : Disjoint (T ∩ S) (T \ S) :=
    Finset.disjoint_left.mpr (fun a h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2)
  have hU1 : S ∩ T ∪ S \ T = S := by ext a; simp
  have hU2 : T ∩ S ∪ T \ S = T := by ext a; simp
  have hS : ∑ a ∈ S, F a = ∑ a ∈ S ∩ T, F a + ∑ a ∈ S \ T, F a := by
    rw [← Finset.sum_union hdisj1, hU1]
  have hT : ∑ a ∈ T, F a = ∑ a ∈ S ∩ T, F a + ∑ a ∈ T \ S, F a := by
    rw [Finset.inter_comm, ← Finset.sum_union hdisj2, hU2]
  rw [hS, hT, add_sub_add_left_eq_sub]
  calc |∑ a ∈ S \ T, F a - ∑ a ∈ T \ S, F a|
      ≤ |∑ a ∈ S \ T, F a| + |∑ a ∈ T \ S, F a| := abs_sub _ _
    _ ≤ ∑ a ∈ S \ T, |F a| + ∑ a ∈ T \ S, |F a| :=
        add_le_add (Finset.abs_sum_le_sum_abs _ _) (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ ∑ _a ∈ S \ T, (1 : ℝ) + ∑ _a ∈ T \ S, (1 : ℝ) :=
        add_le_add (Finset.sum_le_sum (fun a _ => hF a)) (Finset.sum_le_sum (fun a _ => hF a))
    _ = ((S \ T).card : ℝ) + ((T \ S).card : ℝ) := by simp

private theorem odd_sum_core_bound {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (hf1 : ∀ r, |f r| ≤ 1)
    {X : ℕ} (hX20 : 2 ^ 20 ≤ X) (hXq : q ^ 2 ≤ X) :
    let n := Nat.log 2 X / 20
    |∑ x ∈ (Finset.Icc 1 X).filter (fun x => x % 2 = 1),
        f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| ≤
      (16 / 27 : ℝ) ^ n * ((X : ℝ) + ((2 ^ (4 * n) : ℕ) : ℝ)) +
      ((D₀ : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) +
      4 * ((2 ^ (4 * n) : ℕ) : ℝ) +
      2 * (X : ℝ) * ∑ s ∈ Finset.Icc n (4 * n),
        (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) := by
  intro n
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX20
  have hqpos : 0 < q := NeZero.pos q
  have hterm_le : ∀ (r : ZMod q) (b : Bool), |f r * (if b then (1 : ℝ) else 0)| ≤ 1 := by
    intro r b
    cases b <;> simp [hf1 r]
  have hpow20 : 2 ^ (20 * n) ≤ X := by
    calc 2 ^ (20 * n) ≤ 2 ^ Nat.log 2 X := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ X := Nat.pow_log_le_self 2 hXpos.ne'
  have hq_pow4 : q * 2 ^ (4 * n) ≤ X := by
    have hq5 : q ^ 5 ≤ X ^ 4 := by
      calc q ^ 5 ≤ q ^ 8 := Nat.pow_le_pow_right hqpos (by norm_num)
        _ = (q ^ 2) ^ 4 := by rw [← pow_mul]
        _ ≤ X ^ 4 := Nat.pow_le_pow_left hXq 4
    have h5 : (q * 2 ^ (4 * n)) ^ 5 ≤ X ^ 5 := by
      rw [mul_pow, ← pow_mul, show 4 * n * 5 = 20 * n by omega, pow_succ]
      exact Nat.mul_le_mul hq5 hpow20
    exact (Nat.pow_le_pow_iff_left (by norm_num : 5 ≠ 0)).mp h5
  let OddX := (Finset.Icc 1 X).filter (fun x => x % 2 = 1)
  let GoodX := OddX.filter (fun x => gapSum (oddWord n x) ≤ 4 * n)
  let BadX := OddX.filter (fun x => ¬gapSum (oddWord n x) ≤ 4 * n)
  -- Step A: split off S_n > 4n
  have hsplit : ∑ x ∈ OddX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0) =
      ∑ x ∈ GoodX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0) +
      ∑ x ∈ BadX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0) := by
    exact (Finset.sum_filter_add_sum_filter_not OddX _ _).symm
  have hBad_eq : BadX = (Finset.Icc 1 X).filter (fun x => x % 2 = 1 ∧ 4 * n < gapSum (oddWord n x)) := by
    ext x
    simp [BadX, OddX, not_le, and_assoc]
  have hBad_bound : |∑ x ∈ BadX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| ≤
      (16 / 27 : ℝ) ^ n * ((X : ℝ) + ((2 ^ (4 * n) : ℕ) : ℝ)) := by
    calc |∑ x ∈ BadX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0)|
        ≤ ∑ x ∈ BadX, |f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ BadX, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hterm_le _ _)
      _ = (BadX.card : ℝ) := by simp
      _ ≤ (16 / 27 : ℝ) ^ n * ((X : ℝ) + ((2 ^ (4 * n) : ℕ) : ℝ)) := by
          rw [hBad_eq]; exact card_large_gap_le n X
  -- Step B: replace g x by g (oddStep^[n] x) on GoodX
  have hStepB : |∑ x ∈ GoodX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0) -
      ∑ x ∈ GoodX, f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)| ≤
      ((D₀ : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) := by
    rw [← Finset.sum_sub_distrib]
    let Small := GoodX.filter (fun x => x < 2 ^ (4 * n) * D₀)
    have hzero : ∀ x ∈ GoodX, x ∉ Small →
        f (x : ZMod q) * (if g x then (1 : ℝ) else 0) -
        f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0) = 0 := by
      intro x hx hns
      simp only [Small, Finset.mem_filter, not_and, not_lt] at hns
      have hge : 2 ^ (4 * n) * D₀ ≤ x := hns hx
      have hodd : x % 2 = 1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
      have hle : gapSum (oddWord n x) ≤ 4 * n := (Finset.mem_filter.mp hx).2
      have hge' : 2 ^ gapSum (oddWord n x) * D₀ ≤ x :=
        (Nat.mul_le_mul_right D₀ (Nat.pow_le_pow_right (by norm_num) hle)).trans hge
      have hgeq : g (oddStep^[n] x) = g x := by
        rw [← shortcutStep_iter_gapSum_oddWord hodd n]
        exact hdef.iter_eq hge'
      rw [hgeq, sub_self]
    have hsum_eq : ∑ x ∈ GoodX, (f (x : ZMod q) * (if g x then (1 : ℝ) else 0) -
        f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)) =
        ∑ x ∈ Small, (f (x : ZMod q) * (if g x then (1 : ℝ) else 0) -
        f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)) :=
      (Finset.sum_subset (Finset.filter_subset _ _) hzero).symm
    rw [hsum_eq]
    have hdiff_le : ∀ x : ℕ, |f (x : ZMod q) * (if g x then (1 : ℝ) else 0) -
        f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)| ≤ 1 := by
      intro x
      cases g x <;> cases g (oddStep^[n] x) <;> simp [hf1]
    have hSmall_sub : Small ⊆ Finset.range (2 ^ (4 * n) * D₀) := by
      intro x hx
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hx).2
    have hSmall_card : (Small.card : ℝ) ≤ ((D₀ : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) := by
      have h1 : Small.card ≤ 2 ^ (4 * n) * D₀ := by
        calc Small.card ≤ (Finset.range (2 ^ (4 * n) * D₀)).card := Finset.card_le_card hSmall_sub
          _ = 2 ^ (4 * n) * D₀ := Finset.card_range _
      have h2 : (Small.card : ℝ) ≤ ((2 ^ (4 * n) * D₀ : ℕ) : ℝ) := by exact_mod_cast h1
      push_cast at h2 ⊢
      linarith
    calc |∑ x ∈ Small, (f (x : ZMod q) * (if g x then (1 : ℝ) else 0) -
            f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0))|
        ≤ ∑ x ∈ Small, |f (x : ZMod q) * (if g x then (1 : ℝ) else 0) -
            f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _x ∈ Small, (1 : ℝ) := Finset.sum_le_sum (fun x _ => hdiff_le x)
      _ = (Small.card : ℝ) := by simp
      _ ≤ ((D₀ : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) := hSmall_card
  -- Step C: partition GoodX by s = gapSum (oddWord n x) ∈ [n, 4n]
  have hpart : ∑ x ∈ GoodX, f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0) =
      ∑ s ∈ Finset.Icc n (4 * n),
        ∑ x ∈ OddX.filter (fun x => gapSum (oddWord n x) = s),
          f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun x => gapSum (oddWord n x))
      (t := Finset.Icc n (4 * n))]
    · apply Finset.sum_congr rfl
      intro s hs
      congr 1
      ext x
      simp only [GoodX, Finset.mem_filter, Finset.mem_Icc] at hs ⊢
      constructor
      · rintro ⟨⟨hx, _⟩, rfl⟩; exact ⟨hx, rfl⟩
      · rintro ⟨hx, rfl⟩; exact ⟨⟨hx, hs.2⟩, rfl⟩
    · intro x hx
      simp only [GoodX, OddX, Finset.mem_filter, Finset.mem_Icc] at hx ⊢
      exact ⟨gapSum_oddWord_ge hx.1.2 n, hx.2⟩
  -- For each s ∈ [n, 4n], reindex by (w, y), normalize the y-interval, and bound by transferOp
  have hslice : ∀ s ∈ Finset.Icc n (4 * n),
      |∑ x ∈ OddX.filter (fun x => gapSum (oddWord n x) = s),
          f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)| ≤
      2 * ((wordsOfSum n s).card : ℝ) +
      2 * (X : ℝ) * ((∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) /
        ((3 ^ n * q : ℕ) : ℝ)) := by
    intro s hs
    have hs_le : s ≤ 4 * n := (Finset.mem_Icc.mp hs).2
    let Y := X * 3 ^ n / 2 ^ s
    let Yact := fun w : Fin n → ℕ =>
      (Finset.Icc 1 (Y + 3 ^ n)).filter (fun y =>
        y % 2 = 1 ∧ wordCompat n s w y ∧ wordNum w < 2 ^ s * y ∧
        2 ^ s * y ≤ wordNum w + X * 3 ^ n)
    let Ynorm := fun w : Fin n → ℕ =>
      (Finset.Icc 1 Y).filter (fun y => y % 2 = 1 ∧ wordCompat n s w y)
    -- Reindex x ↔ (w, y)
    have hbij : ∑ x ∈ OddX.filter (fun x => gapSum (oddWord n x) = s),
          f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0) =
        ∑ w ∈ wordsOfSum n s, ∑ y ∈ Yact w,
          f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sigma (f := fun p : (w : Fin n → ℕ) × ℕ =>
        f (invWordMod n s q p.1 p.2) * (if g p.2 then (1 : ℝ) else 0))]
      apply Finset.sum_bij'
        (fun x _ => ⟨oddWord n x, oddStep^[n] x⟩)
        (fun p _ => (2 ^ s * p.2 - wordNum p.1) / 3 ^ n)
      case hi =>
        intro x hx
        simp only [OddX, Finset.mem_filter, Finset.mem_Icc] at hx
        obtain ⟨⟨⟨hx1, hxX⟩, hxodd⟩, hgs⟩ := hx
        rw [Finset.mem_sigma]
        refine ⟨?_, ?_⟩
        · rw [← hgs]; exact oddWord_mem_wordsOfSum hxodd n
        · simp only [Yact, Finset.mem_filter, Finset.mem_Icc]
          have hfwd := forward_word_eq hxodd n
          rw [hgs] at hfwd
          have hyodd := oddStep_iter_odd hxodd n
          have hwn_lt : wordNum (oddWord n x) < 2 ^ s * 3 ^ n := by
            rw [← hgs]; exact wordNum_lt n (oddWord n x)
          have hup : 2 ^ s * oddStep^[n] x ≤ wordNum (oddWord n x) + X * 3 ^ n := by
            have : 3 ^ n * x ≤ X * 3 ^ n := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hxX
            omega
          have hy_le : oddStep^[n] x ≤ Y + 3 ^ n := by
            have h1 : 2 ^ s * oddStep^[n] x ≤ 2 ^ s * 3 ^ n + X * 3 ^ n := by omega
            have h2 : oddStep^[n] x ≤ (2 ^ s * 3 ^ n + X * 3 ^ n) / 2 ^ s :=
              (Nat.le_div_iff_mul_le (by positivity)).mpr (by linarith)
            rw [Nat.mul_add_div (by positivity)] at h2
            omega
          have hcompat : wordCompat n s (oddWord n x) (oddStep^[n] x) := by
            unfold wordCompat
            rw [← hfwd, Nat.add_comm, Nat.add_mul_mod_self_left]
          have hlow : wordNum (oddWord n x) < 2 ^ s * oddStep^[n] x := by
            have : 0 < 3 ^ n * x := Nat.mul_pos (by positivity) (by omega)
            omega
          exact ⟨⟨by omega, hy_le⟩, hyodd, hcompat, hlow, hup⟩
      case hj =>
        intro p hp
        rw [Finset.mem_sigma] at hp
        obtain ⟨hw, hy⟩ := hp
        simp only [Yact, Finset.mem_filter, Finset.mem_Icc] at hy
        obtain ⟨_, hyodd, hcompat, hlow, hup⟩ := hy
        set x := (2 ^ s * p.2 - wordNum p.1) / 3 ^ n
        obtain ⟨heq, hxodd, hword, _⟩ := decode_word n s p.1 hw p.2 hyodd hcompat hlow
        change 3 ^ n * x + wordNum p.1 = 2 ^ s * p.2 at heq
        change x % 2 = 1 at hxodd
        change oddWord n x = p.1 at hword
        simp only [OddX, Finset.mem_filter, Finset.mem_Icc]
        have hx1 : 1 ≤ x := one_le_of_mod_two_eq_one hxodd
        have hxX : x ≤ X := by
          have : 3 ^ n * x ≤ 3 ^ n * X := by
            have : X * 3 ^ n = 3 ^ n * X := Nat.mul_comm _ _
            omega
          exact Nat.le_of_mul_le_mul_left this (by positivity)
        have hgs : gapSum (oddWord n x) = s := by
          rw [hword]
          exact (Finset.mem_filter.mp hw).2
        exact ⟨⟨⟨hx1, hxX⟩, hxodd⟩, hgs⟩
      case left_neg =>
        intro x hx
        simp only [OddX, Finset.mem_filter, Finset.mem_Icc] at hx
        obtain ⟨⟨_, hxodd⟩, hgs⟩ := hx
        have hfwd := forward_word_eq hxodd n
        rw [hgs] at hfwd
        dsimp only
        have hsub : 2 ^ s * oddStep^[n] x - wordNum (oddWord n x) = 3 ^ n * x := by omega
        rw [hsub, Nat.mul_div_right _ (by positivity)]
      case right_neg =>
        intro p hp
        rw [Finset.mem_sigma] at hp
        obtain ⟨hw, hy⟩ := hp
        simp only [Yact, Finset.mem_filter, Finset.mem_Icc] at hy
        obtain ⟨_, hyodd, hcompat, hlow, _⟩ := hy
        obtain ⟨_, _, hword, hstep⟩ := decode_word n s p.1 hw p.2 hyodd hcompat hlow
        cases p with
        | mk w y =>
          dsimp only at hword hstep ⊢
          rw [hword, hstep]
      case h =>
        intro x hx
        simp only [OddX, Finset.mem_filter, Finset.mem_Icc] at hx
        obtain ⟨⟨_, hxodd⟩, hgs⟩ := hx
        have hfwd := forward_word_eq hxodd n
        rw [hgs] at hfwd
        dsimp only
        rw [invWordMod_eq_of_eq hfwd]
    -- Compare Yact w vs Ynorm w for each w ∈ wordsOfSum n s
    have hshift_w : ∀ w ∈ wordsOfSum n s,
        |∑ y ∈ Yact w, f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0) -
         ∑ y ∈ Ynorm w, f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)| ≤ 2 := by
      intro w hw
      have hwn_lt : wordNum w < 2 ^ s * 3 ^ n := by
        have hgs : gapSum w = s := (Finset.mem_filter.mp hw).2
        rw [← hgs]; exact wordNum_lt n w
      have hdiff1 : (Yact w \ Ynorm w).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro y₁ hy₁ y₂ hy₂
        simp only [Yact, Ynorm, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂
        have hy1_le : y₁ ≤ Y + 3 ^ n := hy₁.1.1.2
        have hy2_le : y₂ ≤ Y + 3 ^ n := hy₂.1.1.2
        have hy1_gt : Y + 1 ≤ y₁ := by
          by_contra h
          exact hy₁.2 ⟨⟨hy₁.1.1.1, by omega⟩, hy₁.1.2.1, hy₁.1.2.2.1⟩
        have hy2_gt : Y + 1 ≤ y₂ := by
          by_contra h
          exact hy₂.2 ⟨⟨hy₂.1.1.1, by omega⟩, hy₂.1.2.1, hy₂.1.2.2.1⟩
        exact wordCompat_unique_in_window (a := Y + 1) hy₁.1.2.2.1 hy₂.1.2.2.1
          ⟨hy1_gt, by omega⟩ ⟨hy2_gt, by omega⟩
      have hdiff2 : (Ynorm w \ Yact w).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro y₁ hy₁ y₂ hy₂
        simp only [Yact, Ynorm, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Icc] at hy₁ hy₂
        have hup1 : 2 ^ s * y₁ ≤ wordNum w + X * 3 ^ n := by
          have : 2 ^ s * y₁ ≤ X * 3 ^ n := by
            have := Nat.mul_div_le (X * 3 ^ n) (2 ^ s)
            have := Nat.mul_le_mul_left (2 ^ s) hy₁.1.1.2
            dsimp [Y] at this
            omega
          omega
        have hup2 : 2 ^ s * y₂ ≤ wordNum w + X * 3 ^ n := by
          have : 2 ^ s * y₂ ≤ X * 3 ^ n := by
            have := Nat.mul_div_le (X * 3 ^ n) (2 ^ s)
            have := Nat.mul_le_mul_left (2 ^ s) hy₂.1.1.2
            dsimp [Y] at this
            omega
          omega
        have hlt1 : y₁ < 3 ^ n := by
          have hnot : ¬(wordNum w < 2 ^ s * y₁) := by
            intro hlt
            exact hy₁.2 ⟨⟨hy₁.1.1.1, le_trans hy₁.1.1.2 (Nat.le_add_right _ _)⟩,
              hy₁.1.2.1, hy₁.1.2.2, hlt, hup1⟩
          have : 2 ^ s * y₁ < 2 ^ s * 3 ^ n := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        have hlt2 : y₂ < 3 ^ n := by
          have hnot : ¬(wordNum w < 2 ^ s * y₂) := by
            intro hlt
            exact hy₂.2 ⟨⟨hy₂.1.1.1, le_trans hy₂.1.1.2 (Nat.le_add_right _ _)⟩,
              hy₂.1.2.1, hy₂.1.2.2, hlt, hup2⟩
          have : 2 ^ s * y₂ < 2 ^ s * 3 ^ n := by omega
          exact Nat.lt_of_mul_lt_mul_left this
        exact wordCompat_unique_in_window (a := 0) hy₁.1.2.2 hy₂.1.2.2
          ⟨Nat.zero_le _, by simpa using hlt1⟩ ⟨Nat.zero_le _, by simpa using hlt2⟩
      have hb := sum_sdiff_bound (Yact w) (Ynorm w)
        (fun y => f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)) (fun y => hterm_le _ _)
      have h1R : ((Yact w \ Ynorm w).card : ℝ) ≤ 1 := by exact_mod_cast hdiff1
      have h2R : ((Ynorm w \ Yact w).card : ℝ) ≤ 1 := by exact_mod_cast hdiff2
      linarith
    have hshift_all : |∑ w ∈ wordsOfSum n s, ∑ y ∈ Yact w,
          f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0) -
        ∑ w ∈ wordsOfSum n s, ∑ y ∈ Ynorm w,
          f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)| ≤
        2 * ((wordsOfSum n s).card : ℝ) := by
      rw [← Finset.sum_sub_distrib]
      calc |∑ w ∈ wordsOfSum n s,
              (∑ y ∈ Yact w, f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0) -
               ∑ y ∈ Ynorm w, f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0))|
          ≤ ∑ w ∈ wordsOfSum n s,
              |∑ y ∈ Yact w, f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0) -
               ∑ y ∈ Ynorm w, f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _w ∈ wordsOfSum n s, (2 : ℝ) := Finset.sum_le_sum hshift_w
        _ = 2 * ((wordsOfSum n s).card : ℝ) := by simp [mul_comm]
    -- Swap sums and bound by transferOp
    have hswap : ∑ w ∈ wordsOfSum n s, ∑ y ∈ Ynorm w,
          f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0) =
        ∑ y ∈ Finset.Icc 1 Y, (if y % 2 = 1 ∧ g y = true then (1 : ℝ) else 0) *
          ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
            f (invWordMod n s q w y) := by
      calc ∑ w ∈ wordsOfSum n s, ∑ y ∈ Ynorm w,
              f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)
          = ∑ w ∈ wordsOfSum n s, ∑ y ∈ Finset.Icc 1 Y,
              if y % 2 = 1 ∧ wordCompat n s w y then
                f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)
              else 0 := by
            apply Finset.sum_congr rfl
            intro w _
            exact Finset.sum_filter _ _
        _ = ∑ y ∈ Finset.Icc 1 Y, ∑ w ∈ wordsOfSum n s,
              if y % 2 = 1 ∧ wordCompat n s w y then
                f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)
              else 0 := Finset.sum_comm
        _ = ∑ y ∈ Finset.Icc 1 Y, (if y % 2 = 1 ∧ g y = true then (1 : ℝ) else 0) *
              ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
                f (invWordMod n s q w y) := by
            apply Finset.sum_congr rfl
            intro y _
            rw [Finset.sum_filter, Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro w _
            by_cases ho : y % 2 = 1 <;> by_cases hc : wordCompat n s w y <;> cases g y <;> simp [ho, hc]
    have htr_bound : |∑ w ∈ wordsOfSum n s, ∑ y ∈ Ynorm w,
          f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0)| ≤
        2 * (X : ℝ) * ((∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) /
          ((3 ^ n * q : ℕ) : ℝ)) := by
      rw [hswap]
      have h3pos : (0 : ℝ) < ((3 ^ n : ℕ) : ℝ) := by positivity
      have h2pos : (0 : ℝ) < ((2 ^ s : ℕ) : ℝ) := by positivity
      have hPpos : 0 < 3 ^ n * q := Nat.mul_pos (by positivity) hqpos
      have hPposR : (0 : ℝ) < ((3 ^ n * q : ℕ) : ℝ) := by exact_mod_cast hPpos
      have hP_le_Y : 3 ^ n * q ≤ Y := by
        dsimp [Y]
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        have h2s : 2 ^ s ≤ 2 ^ (4 * n) := Nat.pow_le_pow_right (by norm_num) hs_le
        calc 3 ^ n * q * 2 ^ s = 3 ^ n * (q * 2 ^ s) := by ring
          _ ≤ 3 ^ n * (q * 2 ^ (4 * n)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left q h2s)
          _ ≤ 3 ^ n * X := Nat.mul_le_mul_left _ hq_pow4
          _ = X * 3 ^ n := Nat.mul_comm _ _
      have hY_ratio : (((Y / (3 ^ n * q) + 1 : ℕ) : ℝ)) ≤
          2 * (Y : ℝ) / ((3 ^ n * q : ℕ) : ℝ) := by
        have h1 : ((Y / (3 ^ n * q) : ℕ) : ℝ) ≤ (Y : ℝ) / ((3 ^ n * q : ℕ) : ℝ) :=
          Nat.cast_div_le
        have h2 : (1 : ℝ) ≤ (Y : ℝ) / ((3 ^ n * q : ℕ) : ℝ) := by
          rw [one_le_div hPposR]
          exact_mod_cast hP_le_Y
        rw [mul_div_assoc]
        push_cast at h1 h2 ⊢
        linarith
      have hYR : (Y : ℝ) ≤ (X : ℝ) * ((3 ^ n : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ) := by
        dsimp [Y]
        have h := (Nat.cast_div_le (m := X * 3 ^ n) (n := 2 ^ s) (α := ℝ))
        simpa [Nat.cast_mul] using h
      have hterm_tr : ∀ y,
          |(if y % 2 = 1 ∧ g y = true then (1 : ℝ) else 0) *
            ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
              f (invWordMod n s q w y)| ≤
          ((2 ^ s : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) * |transferOp n s q f y| := by
        intro y
        rw [abs_mul]
        have hcoef : |if y % 2 = 1 ∧ g y = true then (1 : ℝ) else 0| ≤ 1 := by
          split_ifs <;> norm_num
        have htr_eq : |transferOp n s q f y| =
            ((3 ^ n : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ) *
              |∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
                f (invWordMod n s q w y)| := by
          unfold transferOp
          rw [abs_mul, abs_of_pos (div_pos h3pos h2pos)]
        rw [htr_eq]
        have hcancel : ((2 ^ s : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) *
            (((3 ^ n : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ) *
              |∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
                f (invWordMod n s q w y)|) =
            |∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
              f (invWordMod n s q w y)| := by
          field_simp [h3pos.ne', h2pos.ne']
        rw [hcancel]
        exact mul_le_of_le_one_left (abs_nonneg _) hcoef
      have hper_abs : ∀ y t, |transferOp n s q f (y + 3 ^ n * q * t)| = |transferOp n s q f y| := by
        intro y t; rw [transferOp_periodic]
      have hper_sum := sum_periodic_Icc_le (Y := Y) hPpos (fun y => abs_nonneg _) hper_abs
      have hsum_nn : 0 ≤ ∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y| :=
        Finset.sum_nonneg (fun _ _ => abs_nonneg _)
      calc |∑ y ∈ Finset.Icc 1 Y, (if y % 2 = 1 ∧ g y = true then (1 : ℝ) else 0) *
              ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
                f (invWordMod n s q w y)|
          ≤ ∑ y ∈ Finset.Icc 1 Y, |(if y % 2 = 1 ∧ g y = true then (1 : ℝ) else 0) *
              ∑ w ∈ (wordsOfSum n s).filter (fun w => wordCompat n s w y),
                f (invWordMod n s q w y)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ Finset.Icc 1 Y,
              ((2 ^ s : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) * |transferOp n s q f y| :=
            Finset.sum_le_sum (fun y _ => hterm_tr y)
        _ = ((2 ^ s : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) *
              ∑ y ∈ Finset.Icc 1 Y, |transferOp n s q f y| := (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 ^ s : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) *
              ((((Y / (3 ^ n * q) + 1 : ℕ) : ℝ)) *
                ∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) :=
            mul_le_mul_of_nonneg_left hper_sum (by positivity)
        _ ≤ ((2 ^ s : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) *
              ((2 * (Y : ℝ) / ((3 ^ n * q : ℕ) : ℝ)) *
                ∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hY_ratio hsum_nn) (by positivity)
        _ ≤ ((2 ^ s : ℕ) : ℝ) / ((3 ^ n : ℕ) : ℝ) *
              ((2 * ((X : ℝ) * ((3 ^ n : ℕ) : ℝ) / ((2 ^ s : ℕ) : ℝ)) / ((3 ^ n * q : ℕ) : ℝ)) *
                ∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply mul_le_mul_of_nonneg_right _ hsum_nn
            exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hYR (by norm_num)) hPposR.le
        _ = 2 * (X : ℝ) * ((∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) /
              ((3 ^ n * q : ℕ) : ℝ)) := by
            field_simp [h3pos.ne', h2pos.ne', hPposR.ne']
    rw [hbij]
    linarith [abs_sub_abs_le_abs_sub
      (∑ w ∈ wordsOfSum n s, ∑ y ∈ Yact w,
        f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0))
      (∑ w ∈ wordsOfSum n s, ∑ y ∈ Ynorm w,
        f (invWordMod n s q w y) * (if g y then (1 : ℝ) else 0))]
  -- Combine all slices
  have hGood_step : |∑ x ∈ GoodX, f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)| ≤
      4 * ((2 ^ (4 * n) : ℕ) : ℝ) +
      2 * (X : ℝ) * ∑ s ∈ Finset.Icc n (4 * n),
        (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) := by
    rw [hpart]
    have hwords : (∑ s ∈ Finset.Icc n (4 * n), 2 * ((wordsOfSum n s).card : ℝ)) ≤
        4 * ((2 ^ (4 * n) : ℕ) : ℝ) := by
      rw [← Finset.mul_sum]
      have h1 : (∑ s ∈ Finset.Icc n (4 * n), (wordsOfSum n s).card : ℕ) ≤ 2 * 2 ^ (4 * n) :=
        sum_card_wordsOfSum_le n
      have h2 : (∑ s ∈ Finset.Icc n (4 * n), ((wordsOfSum n s).card : ℝ)) ≤
          2 * ((2 ^ (4 * n) : ℕ) : ℝ) := by exact_mod_cast h1
      linarith
    calc |∑ s ∈ Finset.Icc n (4 * n),
            ∑ x ∈ OddX.filter (fun x => gapSum (oddWord n x) = s),
              f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)|
        ≤ ∑ s ∈ Finset.Icc n (4 * n),
            |∑ x ∈ OddX.filter (fun x => gapSum (oddWord n x) = s),
              f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s ∈ Finset.Icc n (4 * n),
            (2 * ((wordsOfSum n s).card : ℝ) +
             2 * (X : ℝ) * ((∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) /
               ((3 ^ n * q : ℕ) : ℝ))) := Finset.sum_le_sum hslice
      _ = (∑ s ∈ Finset.Icc n (4 * n), 2 * ((wordsOfSum n s).card : ℝ)) +
          2 * (X : ℝ) * ∑ s ∈ Finset.Icc n (4 * n),
            (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) /
              ((3 ^ n * q : ℕ) : ℝ) := by
          rw [Finset.sum_add_distrib]
          congr 1
          exact (Finset.mul_sum _ _ _).symm
      _ ≤ 4 * ((2 ^ (4 * n) : ℕ) : ℝ) +
          2 * (X : ℝ) * ∑ s ∈ Finset.Icc n (4 * n),
            (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) /
              ((3 ^ n * q : ℕ) : ℝ) := by linarith
  -- Put Steps A, B, C together
  rw [hsplit]
  have h1 := abs_add_le
    (∑ x ∈ GoodX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0))
    (∑ x ∈ BadX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0))
  have h2 := abs_sub_abs_le_abs_sub
    (∑ x ∈ GoodX, f (x : ZMod q) * (if g x then (1 : ℝ) else 0))
    (∑ x ∈ GoodX, f (x : ZMod q) * (if g (oddStep^[n] x) then (1 : ℝ) else 0))
  linarith

/-- Odd-input equidistribution estimate derived from `TransferDecay`. -/
theorem odd_sum_bound (ht : TransferDecay) {g : ℕ → Bool} {D₀ : ℕ} (hdef : FinDefect g D₀)
    (q : ℕ) [NeZero q] (hq : q % 2 = 1)
    (f : ZMod q → ℝ) (hf0 : ∑ r : ZMod q, f r = 0) (hf1 : ∀ r, |f r| ≤ 1)
    (A : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 2 ≤ X →
      |∑ x ∈ (Finset.Icc 1 X).filter (fun x => x % 2 = 1),
        f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| ≤
      C * (X : ℝ) / (Real.log X) ^ A := by
  obtain ⟨C_tr, hCtr_nn, htr⟩ := ht q hq f hf0 hf1 A
  obtain ⟨C_exp, hCexp_nn, hexp⟩ := exp_tail_mul_pow_le A
  obtain ⟨C_pow, hCpow_nn, hpow⟩ := pow_four_n_mul_log_pow_le A
  let X₀ := max (2 ^ 20) (q ^ 2)
  let C₁ : ℝ := 2 * C_tr * (20 : ℝ) ^ A + (20 : ℝ) ^ A * C_exp + ((D₀ + 5 : ℕ) : ℝ) * C_pow
  let C : ℝ := max C₁ ((Real.log (X₀ : ℝ)) ^ A)
  have hX₀_ge : 2 ≤ X₀ := le_trans (by norm_num : 2 ≤ 2 ^ 20) (le_max_left _ _)
  have hlogX₀_nn : 0 ≤ Real.log (X₀ : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X₀ by omega))
  refine ⟨C, le_trans (by positivity) (le_max_right C₁ _), fun X hX => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hbig : X₀ ≤ X
  · have hX20 : 2 ^ 20 ≤ X := le_trans (le_max_left _ _) hbig
    have hXq : q ^ 2 ≤ X := le_trans (le_max_right _ _) hbig
    let n := Nat.log 2 X / 20
    have hn1 : 1 ≤ n := by
      have : 20 ≤ Nat.log 2 X := Nat.le_log_of_pow_le (by decide) hX20
      omega
    have hcore := odd_sum_core_bound hdef q f hf1 hX20 hXq
    dsimp only at hcore
    have htr_n := htr n hn1
    have hlog_le : Real.log (X : ℝ) ≤ 20 * ((n + 1 : ℕ) : ℝ) := log_le_twenty_mul_n (by omega)
    have hlog_pow_le : (Real.log (X : ℝ)) ^ A ≤ (20 : ℝ) ^ A * ((n + 1 : ℕ) : ℝ) ^ A := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hlogX_pos.le hlog_le A
    have hinv_le : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ A ≤ (20 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos hlogX_pos A)]
      linarith
    have htr_term : 2 * (X : ℝ) *
        ∑ s ∈ Finset.Icc n (4 * n),
          (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
        2 * C_tr * (20 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have h1 : 2 * (X : ℝ) *
          ∑ s ∈ Finset.Icc n (4 * n),
            (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
          2 * (X : ℝ) * (C_tr / ((n + 1 : ℕ) : ℝ) ^ A) :=
        mul_le_mul_of_nonneg_left htr_n (by positivity)
      have h2 : C_tr / ((n + 1 : ℕ) : ℝ) ^ A ≤ C_tr * (20 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A := by
        calc C_tr / ((n + 1 : ℕ) : ℝ) ^ A
            = C_tr * (1 / ((n + 1 : ℕ) : ℝ) ^ A) := by ring
          _ ≤ C_tr * ((20 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) :=
              mul_le_mul_of_nonneg_left hinv_le hCtr_nn
          _ = C_tr * (20 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A := by ring
      calc _ ≤ 2 * (X : ℝ) * (C_tr / ((n + 1 : ℕ) : ℝ) ^ A) := h1
        _ ≤ 2 * (X : ℝ) * (C_tr * (20 : ℝ) ^ A / (Real.log (X : ℝ)) ^ A) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 2 * C_tr * (20 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    have hexp_term : (16 / 27 : ℝ) ^ n * (X : ℝ) ≤
        (20 : ℝ) ^ A * C_exp * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      rw [le_div_iff₀ (pow_pos hlogX_pos A)]
      have h1 : (Real.log (X : ℝ)) ^ A * (16 / 27 : ℝ) ^ n ≤ (20 : ℝ) ^ A * C_exp := by
        calc (Real.log (X : ℝ)) ^ A * (16 / 27 : ℝ) ^ n
            ≤ ((20 : ℝ) ^ A * ((n + 1 : ℕ) : ℝ) ^ A) * (16 / 27 : ℝ) ^ n :=
              mul_le_mul_of_nonneg_right hlog_pow_le (by positivity)
          _ = (20 : ℝ) ^ A * (((n + 1 : ℕ) : ℝ) ^ A * (16 / 27 : ℝ) ^ n) := by ring
          _ ≤ (20 : ℝ) ^ A * C_exp := mul_le_mul_of_nonneg_left (hexp n) (by positivity)
      calc (16 / 27 : ℝ) ^ n * (X : ℝ) * (Real.log (X : ℝ)) ^ A
          = ((Real.log (X : ℝ)) ^ A * (16 / 27 : ℝ) ^ n) * (X : ℝ) := by ring
        _ ≤ ((20 : ℝ) ^ A * C_exp) * (X : ℝ) := mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = (20 : ℝ) ^ A * C_exp * (X : ℝ) := by ring
    have hpow_term : (16 / 27 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ) +
        ((D₀ : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) + 4 * ((2 ^ (4 * n) : ℕ) : ℝ) ≤
        ((D₀ + 5 : ℕ) : ℝ) * C_pow * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have h16 : (16 / 27 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have h1 : (16 / 27 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ) ≤ ((2 ^ (4 * n) : ℕ) : ℝ) :=
        mul_le_of_le_one_left (by positivity) h16
      have h2 : (16 / 27 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ) +
          ((D₀ : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) + 4 * ((2 ^ (4 * n) : ℕ) : ℝ) ≤
          ((D₀ + 5 : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) := by
        push_cast at h1 ⊢; linarith
      rw [le_div_iff₀ (pow_pos hlogX_pos A)]
      calc _ * (Real.log (X : ℝ)) ^ A
          ≤ ((D₀ + 5 : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ A :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((D₀ + 5 : ℕ) : ℝ) * (((2 ^ (4 * n) : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ A) := by ring
        _ ≤ ((D₀ + 5 : ℕ) : ℝ) * (C_pow * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (hpow X (by omega)) (by positivity)
        _ = ((D₀ + 5 : ℕ) : ℝ) * C_pow * (X : ℝ) := by ring
    have hC1_le : C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ _) (by positivity)) (by positivity)
    have hsum_all : (16 / 27 : ℝ) ^ n * ((X : ℝ) + ((2 ^ (4 * n) : ℕ) : ℝ)) +
        ((D₀ : ℕ) : ℝ) * ((2 ^ (4 * n) : ℕ) : ℝ) + 4 * ((2 ^ (4 * n) : ℕ) : ℝ) +
        2 * (X : ℝ) * ∑ s ∈ Finset.Icc n (4 * n),
          (∑ y ∈ Finset.range (3 ^ n * q), |transferOp n s q f y|) / ((3 ^ n * q : ℕ) : ℝ) ≤
        C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hsplit_mul : (16 / 27 : ℝ) ^ n * ((X : ℝ) + ((2 ^ (4 * n) : ℕ) : ℝ)) =
          (16 / 27 : ℝ) ^ n * (X : ℝ) + (16 / 27 : ℝ) ^ n * ((2 ^ (4 * n) : ℕ) : ℝ) := by ring
      rw [hsplit_mul]
      dsimp [C₁]
      have hadd : (2 * C_tr * (20 : ℝ) ^ A + (20 : ℝ) ^ A * C_exp + ((D₀ + 5 : ℕ) : ℝ) * C_pow) *
          (X : ℝ) / (Real.log (X : ℝ)) ^ A =
          2 * C_tr * (20 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
          (20 : ℝ) ^ A * C_exp * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
          ((D₀ + 5 : ℕ) : ℝ) * C_pow * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
      linarith
    exact (hcore.trans hsum_all).trans hC1_le
  · -- Small X: 2 ≤ X < X₀
    have hlt : X ≤ X₀ := by omega
    have htriv : |∑ x ∈ (Finset.Icc 1 X).filter (fun x => x % 2 = 1),
        f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| ≤ (X : ℝ) := by
      calc |∑ x ∈ (Finset.Icc 1 X).filter (fun x => x % 2 = 1),
              f (x : ZMod q) * (if g x then (1 : ℝ) else 0)|
          ≤ ∑ x ∈ (Finset.Icc 1 X).filter (fun x => x % 2 = 1),
              |f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ (Finset.Icc 1 X).filter (fun x => x % 2 = 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => by cases g x <;> simp [hf1])
        _ = (((Finset.Icc 1 X).filter (fun x => x % 2 = 1)).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 X).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = (X : ℝ) := by simp
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (X₀ : ℝ)) ^ A :=
      pow_le_pow_left₀ hlogX_pos.le
        (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast hlt)) A
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    calc _ * (Real.log (X : ℝ)) ^ A
        ≤ (X : ℝ) * (Real.log (X₀ : ℝ)) ^ A :=
          mul_le_mul htriv hlog_le (by positivity) (by positivity)
      _ ≤ (X : ℝ) * C := mul_le_mul_of_nonneg_left (le_max_right C₁ _) (by positivity)
      _ = C * (X : ℝ) := mul_comm _ _

theorem FinDefect.mul_pow_two_eq {g : ℕ → Bool} {D₀ : ℕ} (h : FinDefect g D₀) :
    ∀ (j : ℕ) {z : ℕ}, D₀ ≤ z → g (2 ^ j * z) = g z
  | 0, z, _ => by simp
  | j + 1, z, hz => by
    have hge : D₀ ≤ 2 ^ (j + 1) * z := by
      have h1 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_pow _ _ (by norm_num)
      calc D₀ ≤ z := hz
        _ = 1 * z := (one_mul z).symm
        _ ≤ 2 ^ (j + 1) * z := Nat.mul_le_mul_right z h1
    have hstep : shortcutStep (2 ^ (j + 1) * z) = 2 ^ j * z := by
      rw [pow_succ', mul_assoc, oddGaps_shortcutStep_of_even (by omega),
        Nat.mul_div_right _ (by norm_num)]
    rw [← h _ hge, hstep]
    exact h.mul_pow_two_eq j hz

private theorem isUnit_two_pow_zmod (q : ℕ) (hq : q % 2 = 1) (j : ℕ) :
    IsUnit (((2 ^ j : ℕ) : ZMod q)) := by
  have h2 : IsUnit (2 : ZMod q) := by
    let k : ℕ := (q + 1) / 2
    have hk : 2 * k = q + 1 := by dsimp [k]; omega
    have hmul : (2 : ZMod q) * (k : ZMod q) = 1 := by
      have hcast : ((2 * k : ℕ) : ZMod q) = ((q + 1 : ℕ) : ZMod q) := by rw [hk]
      push_cast at hcast
      simpa using hcast
    exact isUnit_iff_exists_inv.mpr ⟨(k : ZMod q), hmul⟩
  push_cast
  exact h2.pow j

private theorem sum_dilate_eq_zero {q : ℕ} [NeZero q] (f : ZMod q → ℝ)
    (hf0 : ∑ r : ZMod q, f r = 0) {a : ZMod q} (ha : IsUnit a) :
    ∑ z : ZMod q, f (a * z) = 0 := by
  obtain ⟨u, rfl⟩ := ha
  let e : ZMod q ≃ ZMod q :=
    { toFun := fun z => (u : ZMod q) * z
      invFun := fun z => ((u⁻¹ : (ZMod q)ˣ) : ZMod q) * z
      left_inv := fun z => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
      right_inv := fun z => by
        dsimp only
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul] }
  rw [Fintype.sum_equiv e (fun z => f ((u : ZMod q) * z)) f (fun _ => rfl)]
  exact hf0

/-- Part II §2 of Hart's elementary affine criterion: transfer decay `(7)` implies
fixed odd-modulus equidistribution `(2)` for every finitely-defective binary label. -/
theorem oddModEquidist_of_transfer (ht : TransferDecay)
    {g : ℕ → Bool} (hdef : HasFinDefects g) : OddModEquidist g := by
  obtain ⟨D₀, hD₀⟩ := hdef
  intro q _ hq f hf0 hf1 A
  classical
  -- Uniform odd-input bound across all unit dilations `z ↦ f (a * z)` in `ZMod q`
  have hodd_u : ∀ a : ZMod q, IsUnit a →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ M : ℕ, 2 ≤ M →
        |∑ z ∈ (Finset.Icc 1 M).filter (fun z => z % 2 = 1),
          f (a * (z : ZMod q)) * (if g z then (1 : ℝ) else 0)| ≤
        C * (M : ℝ) / (Real.log M) ^ A := by
    intro a ha
    exact odd_sum_bound ht hD₀ q hq (fun z => f (a * z))
      (sum_dilate_eq_zero f hf0 ha) (fun z => hf1 (a * z)) A
  let C_fn : ZMod q → ℝ := fun a =>
    if ha : IsUnit a then Classical.choose (hodd_u a ha) else 0
  have hC_fn_nn : ∀ a : ZMod q, 0 ≤ C_fn a := by
    intro a
    dsimp [C_fn]
    split_ifs with ha
    · exact (Classical.choose_spec (hodd_u a ha)).1
    · exact le_rfl
  let C_odd : ℝ := ∑ a : ZMod q, C_fn a
  have hC_odd_nn : 0 ≤ C_odd := Finset.sum_nonneg (fun a _ => hC_fn_nn a)
  have hC_odd_bound : ∀ (j M : ℕ), 2 ≤ M →
      |∑ z ∈ (Finset.Icc 1 M).filter (fun z => z % 2 = 1),
        f (((2 ^ j * z : ℕ) : ZMod q)) * (if g z then (1 : ℝ) else 0)| ≤
      C_odd * (M : ℝ) / (Real.log M) ^ A := by
    intro j M hM
    have ha := isUnit_two_pow_zmod q hq j
    have hspec := Classical.choose_spec (hodd_u (((2 ^ j : ℕ) : ZMod q)) ha)
    have hle : C_fn (((2 ^ j : ℕ) : ZMod q)) ≤ C_odd :=
      Finset.single_le_sum (fun a _ => hC_fn_nn a) (Finset.mem_univ _)
    have hCeq : C_fn (((2 ^ j : ℕ) : ZMod q)) = Classical.choose (hodd_u _ ha) := dite_eq_left ha
    have hcast : ∀ z : ℕ, (((2 ^ j * z : ℕ) : ZMod q)) = (((2 ^ j : ℕ) : ZMod q)) * (z : ZMod q) := by
      intro z; push_cast; rfl
    simp_rw [hcast]
    have h1 := hspec.2 M hM
    have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
    calc _ ≤ Classical.choose (hodd_u _ ha) * (M : ℝ) / (Real.log M) ^ A := h1
      _ ≤ C_odd * (M : ℝ) / (Real.log M) ^ A := by
          rw [← hCeq]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right hle (by positivity)) (by positivity)
  obtain ⟨C_sq, hCsq_nn, hsq_log⟩ := sqrt_mul_log_pow_le A
  let C₁ : ℝ := 2 * C_odd * (3 : ℝ) ^ A + 3 * ((D₀ + 1 : ℕ) : ℝ) * C_sq
  let C : ℝ := max C₁ ((Real.log (4 : ℝ)) ^ A)
  have hlog4_nn : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  refine ⟨C, le_trans (by positivity) (le_max_right C₁ _), fun X hX => ?_⟩
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  by_cases hX4 : 4 ≤ X
  · -- Dyadic split x = 2^j * z (z odd)
    let L := Nat.log 2 X
    have hdyadic : ∑ x ∈ Finset.Icc 1 X, f (x : ZMod q) * (if g x then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range (L + 1),
          ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sigma (f := fun p : (_ : ℕ) × ℕ =>
        f (((2 ^ p.1 * p.2 : ℕ) : ZMod q)) * (if g (2 ^ p.1 * p.2) then (1 : ℝ) else 0))]
      apply Finset.sum_bij'
        (fun x _ => ⟨AffineForm.twoVal x, x / 2 ^ AffineForm.twoVal x⟩)
        (fun p _ => 2 ^ p.1 * p.2)
      case hi =>
        intro x hx
        have hx' := Finset.mem_Icc.mp hx
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc]
        obtain ⟨hdvd, hodd⟩ := twoVal_spec (by omega : 0 < x)
        have hpow_le : 2 ^ AffineForm.twoVal x ≤ X :=
          (Nat.le_of_dvd (by omega) hdvd).trans hx'.2
        have hleL : AffineForm.twoVal x ≤ L := Nat.le_log_of_pow_le (by decide) hpow_le
        have hz1 : 1 ≤ x / 2 ^ AffineForm.twoVal x := one_le_of_mod_two_eq_one hodd
        exact ⟨Nat.lt_succ_of_le hleL, ⟨hz1, Nat.div_le_div_right hx'.2⟩, hodd⟩
      case hj =>
        intro p hp
        rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp
        rw [Finset.mem_Icc]
        refine ⟨?_, ?_⟩
        · exact Nat.mul_pos (by positivity) (by omega)
        · exact (Nat.mul_le_mul_left (2 ^ p.1) hp.2.1.2).trans (Nat.mul_div_le X (2 ^ p.1))
      case left_neg =>
        intro x hx
        have hxpos : 0 < x := (Finset.mem_Icc.mp hx).1
        exact Nat.mul_div_cancel' (twoVal_spec hxpos).1
      case right_neg =>
        intro p hp
        cases p with
        | mk j z =>
          rw [Finset.mem_sigma, Finset.mem_range, Finset.mem_filter, Finset.mem_Icc] at hp
          dsimp only at hp ⊢
          obtain ⟨hv, hq'⟩ := twoVal_unique (g := j) hp.2.2 rfl
          rw [hv, hq']
      case h =>
        intro x hx
        have hxpos : 0 < x := (Finset.mem_Icc.mp hx).1
        have heq : 2 ^ AffineForm.twoVal x * (x / 2 ^ AffineForm.twoVal x) = x :=
          Nat.mul_div_cancel' (twoVal_spec hxpos).1
        dsimp only
        rw [heq]
    -- Bound each j-slice
    let SmallJ := (Finset.range (L + 1)).filter (fun j => 4 ^ j ≤ X)
    let LargeJ := (Finset.range (L + 1)).filter (fun j => ¬4 ^ j ≤ X)
    have hsplitJ : ∑ j ∈ Finset.range (L + 1),
          ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) =
        ∑ j ∈ SmallJ,
          ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) +
        ∑ j ∈ LargeJ,
          ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) :=
      (Finset.sum_filter_add_sum_filter_not (Finset.range (L + 1)) _ _).symm
    -- Bound small j
    have hsmall_slice : ∀ j ∈ SmallJ,
        |∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
          f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0)| ≤
        ((D₀ : ℕ) : ℝ) + C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A *
          (1 / 2 : ℝ) ^ j := by
      intro j hj
      have h4j : 4 ^ j ≤ X := (Finset.mem_filter.mp hj).2
      let M := X / 2 ^ j
      have h2j_le_M : 2 ^ j ≤ M := by
        dsimp [M]
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        rwa [show 2 ^ j * 2 ^ j = 4 ^ j by rw [← mul_pow]; norm_num]
      have hM2 : 2 ≤ M := by
        by_cases hj0 : j = 0
        · dsimp [M]; rw [hj0, pow_zero, Nat.div_one]; omega
        · have : 2 ≤ 2 ^ j := by
            calc 2 = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
      have hX_le_M3 : X ≤ M ^ 3 := by
        have hlt : X < (M + 1) * 2 ^ j := by
          dsimp [M]
          have := Nat.div_add_mod X (2 ^ j)
          have := Nat.mod_lt X (by positivity : 0 < 2 ^ j)
          rw [Nat.add_mul, one_mul, Nat.mul_comm]
          omega
        have h1 : (M + 1) * 2 ^ j ≤ (M + 1) * M := Nat.mul_le_mul_left _ h2j_le_M
        have h2 : (M + 1) * M ≤ M ^ 3 := by
          have : M + 1 ≤ M * M := by nlinarith
          calc (M + 1) * M ≤ (M * M) * M := Nat.mul_le_mul_right M this
            _ = M ^ 3 := by ring
        omega
      have hlogM_pos : 0 < Real.log (M : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < M by omega))
      have hlog_cmp : Real.log (X : ℝ) ≤ 3 * Real.log (M : ℝ) := by
        have h1 := Real.log_le_log (by exact_mod_cast (show 0 < X by omega))
          (by exact_mod_cast hX_le_M3 : (X : ℝ) ≤ ((M ^ 3 : ℕ) : ℝ))
        rw [Nat.cast_pow, Real.log_pow] at h1
        simpa using h1
      have hpow_cmp : (Real.log (X : ℝ)) ^ A ≤ (3 : ℝ) ^ A * (Real.log (M : ℝ)) ^ A := by
        rw [← mul_pow]
        exact pow_le_pow_left₀ hlogX_pos.le hlog_cmp A
      -- Replace g (2^j * z) by g z with cost ≤ D₀
      let Oz := (Finset.Icc 1 M).filter (fun z => z % 2 = 1)
      have hdef_cost : |∑ z ∈ Oz,
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) -
          ∑ z ∈ Oz,
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g z then (1 : ℝ) else 0)| ≤ ((D₀ : ℕ) : ℝ) := by
        rw [← Finset.sum_sub_distrib]
        let DefZ := Oz.filter (fun z => z < D₀)
        have hzero : ∀ z ∈ Oz, z ∉ DefZ →
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) -
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g z then (1 : ℝ) else 0) = 0 := by
          intro z hz hnd
          simp only [DefZ, Finset.mem_filter, not_and, not_lt] at hnd
          rw [hD₀.mul_pow_two_eq j (hnd hz), sub_self]
        rw [(Finset.sum_subset (Finset.filter_subset _ _) hzero).symm]
        have hsub : DefZ ⊆ Finset.range D₀ := fun z hz =>
          Finset.mem_range.mpr (Finset.mem_filter.mp hz).2
        calc |∑ z ∈ DefZ, (f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) -
                f (((2 ^ j * z : ℕ) : ZMod q)) * (if g z then (1 : ℝ) else 0))|
            ≤ ∑ z ∈ DefZ, |f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0) -
                f (((2 ^ j * z : ℕ) : ZMod q)) * (if g z then (1 : ℝ) else 0)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _z ∈ DefZ, (1 : ℝ) := Finset.sum_le_sum (fun z _ => by
              cases g (2 ^ j * z) <;> cases g z <;> simp [hf1])
          _ = (DefZ.card : ℝ) := by simp
          _ ≤ ((Finset.range D₀).card : ℝ) := by exact_mod_cast Finset.card_le_card hsub
          _ = ((D₀ : ℕ) : ℝ) := by simp
      have hmain : |∑ z ∈ Oz, f (((2 ^ j * z : ℕ) : ZMod q)) * (if g z then (1 : ℝ) else 0)| ≤
          C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A * (1 / 2 : ℝ) ^ j := by
        have h1 := hC_odd_bound j M hM2
        have hMR : (M : ℝ) ≤ (X : ℝ) * (1 / 2 : ℝ) ^ j := by
          have h := (Nat.cast_div_le (m := X) (n := 2 ^ j) (α := ℝ))
          dsimp [M]
          rw [Nat.cast_pow, Nat.cast_ofNat] at h
          calc ((X / 2 ^ j : ℕ) : ℝ) ≤ (X : ℝ) / (2 : ℝ) ^ j := h
            _ = (X : ℝ) * (1 / 2 : ℝ) ^ j := by rw [one_div, inv_pow, div_eq_mul_inv]
        have hdiv : C_odd * (M : ℝ) / (Real.log (M : ℝ)) ^ A ≤
            C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A * (1 / 2 : ℝ) ^ j := by
          rw [div_le_iff₀ (pow_pos hlogM_pos A)]
          have h2 : C_odd * (M : ℝ) * (Real.log (X : ℝ)) ^ A ≤
              C_odd * ((X : ℝ) * (1 / 2 : ℝ) ^ j) * ((3 : ℝ) ^ A * (Real.log (M : ℝ)) ^ A) :=
            mul_le_mul (mul_le_mul_of_nonneg_left hMR hC_odd_nn) hpow_cmp (by positivity) (by positivity)
          have h3 : C_odd * (M : ℝ) ≤
              (C_odd * (3 : ℝ) ^ A * (X : ℝ) * (1 / 2 : ℝ) ^ j * (Real.log (M : ℝ)) ^ A) /
              (Real.log (X : ℝ)) ^ A :=
            (le_div_iff₀ (pow_pos hlogX_pos A)).mpr (by linarith)
          calc C_odd * (M : ℝ)
              ≤ (C_odd * (3 : ℝ) ^ A * (X : ℝ) * (1 / 2 : ℝ) ^ j * (Real.log (M : ℝ)) ^ A) /
                (Real.log (X : ℝ)) ^ A := h3
            _ = C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A * (1 / 2 : ℝ) ^ j *
                (Real.log (M : ℝ)) ^ A := by ring
        exact h1.trans hdiv
      have htri := abs_sub_abs_le_abs_sub
        (∑ z ∈ Oz, f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0))
        (∑ z ∈ Oz, f (((2 ^ j * z : ℕ) : ZMod q)) * (if g z then (1 : ℝ) else 0))
      linarith
    -- Bound large j
    have hlarge_slice : ∀ j ∈ LargeJ,
        |∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
          f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0)| ≤
        ((Nat.sqrt X : ℕ) : ℝ) := by
      intro j hj
      have h4j : X < 4 ^ j := Nat.lt_of_not_ge (Finset.mem_filter.mp hj).2
      have hle_sqrt : X / 2 ^ j ≤ Nat.sqrt X := by
        rw [Nat.le_sqrt]
        have h1 : (X / 2 ^ j) * (X / 2 ^ j) * 4 ^ j ≤ X * X := by
          have h2 : (X / 2 ^ j) * 2 ^ j ≤ X := Nat.div_mul_le_self X (2 ^ j)
          calc (X / 2 ^ j) * (X / 2 ^ j) * 4 ^ j
              = ((X / 2 ^ j) * 2 ^ j) * ((X / 2 ^ j) * 2 ^ j) := by
                rw [show (4 : ℕ) ^ j = 2 ^ j * 2 ^ j by rw [← mul_pow]; norm_num]; ring
            _ ≤ X * X := Nat.mul_le_mul h2 h2
        have h2 : (X / 2 ^ j) * (X / 2 ^ j) * 4 ^ j < X * 4 ^ j := by
          calc (X / 2 ^ j) * (X / 2 ^ j) * 4 ^ j ≤ X * X := h1
            _ < X * 4 ^ j := Nat.mul_lt_mul_of_pos_left h4j (by omega)
        exact (Nat.lt_of_mul_lt_mul_right h2).le
      calc |∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
              f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0)|
          ≤ ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
              |f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1), (1 : ℝ) :=
            Finset.sum_le_sum (fun z _ => by cases g (2 ^ j * z) <;> simp [hf1])
        _ = (((Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1)).card : ℝ) := by simp
        _ ≤ ((Finset.Icc 1 (X / 2 ^ j)).card : ℝ) := by exact_mod_cast Finset.card_filter_le _ _
        _ = ((X / 2 ^ j : ℕ) : ℝ) := by simp
        _ ≤ ((Nat.sqrt X : ℕ) : ℝ) := by exact_mod_cast hle_sqrt
    -- Sum small and large j
    have hSmall_sum : |∑ j ∈ SmallJ,
          ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0)| ≤
        ((L + 1 : ℕ) : ℝ) * ((D₀ : ℕ) : ℝ) +
        2 * C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have hgeom : ∑ j ∈ SmallJ, (1 / 2 : ℝ) ^ j ≤ 2 := by
        calc ∑ j ∈ SmallJ, (1 / 2 : ℝ) ^ j
            ≤ ∑ j ∈ Finset.range (L + 1), (1 / 2 : ℝ) ^ j :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                (fun _ _ _ => by positivity)
          _ ≤ 2 := geom_half_sum_le (L + 1)
      have hcardS : (SmallJ.card : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
        have : SmallJ.card ≤ (Finset.range (L + 1)).card := Finset.card_filter_le _ _
        rw [Finset.card_range] at this
        exact_mod_cast this
      calc _ ≤ ∑ j ∈ SmallJ,
              (((D₀ : ℕ) : ℝ) + C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A *
                (1 / 2 : ℝ) ^ j) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hsmall_slice)
        _ = (SmallJ.card : ℝ) * ((D₀ : ℕ) : ℝ) +
            C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A *
              ∑ j ∈ SmallJ, (1 / 2 : ℝ) ^ j := by
            rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]
        _ ≤ ((L + 1 : ℕ) : ℝ) * ((D₀ : ℕ) : ℝ) +
            C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A * 2 :=
            add_le_add (mul_le_mul_of_nonneg_right hcardS (by positivity))
              (mul_le_mul_of_nonneg_left hgeom (by positivity))
        _ = ((L + 1 : ℕ) : ℝ) * ((D₀ : ℕ) : ℝ) +
            2 * C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by ring
    have hLarge_sum : |∑ j ∈ LargeJ,
          ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
            f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0)| ≤
        ((L + 1 : ℕ) : ℝ) * ((Nat.sqrt X : ℕ) : ℝ) := by
      have hcardL : (LargeJ.card : ℝ) ≤ ((L + 1 : ℕ) : ℝ) := by
        have : LargeJ.card ≤ (Finset.range (L + 1)).card := Finset.card_filter_le _ _
        rw [Finset.card_range] at this
        exact_mod_cast this
      calc _ ≤ ∑ _j ∈ LargeJ, ((Nat.sqrt X : ℕ) : ℝ) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hlarge_slice)
        _ = (LargeJ.card : ℝ) * ((Nat.sqrt X : ℕ) : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ((L + 1 : ℕ) : ℝ) * ((Nat.sqrt X : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hcardL (by positivity)
    -- Bound ((L + 1) * (D₀ + √X)) using Real.log X
    have hL_le : ((L + 1 : ℕ) : ℝ) ≤ 3 * Real.log (X : ℝ) := by
      have hpow : ((2 ^ L : ℕ) : ℝ) ≤ (X : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : X ≠ 0)
      have h1 := Real.log_le_log (by positivity) hpow
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
      have hL2 : (L : ℝ) ≤ 2 * Real.log (X : ℝ) := by
        have := mul_le_mul_of_nonneg_left half_le_log_two (Nat.cast_nonneg L)
        linarith
      have h1log : (1 : ℝ) ≤ Real.log (X : ℝ) := by
        have h4 : Real.log (4 : ℝ) ≤ Real.log (X : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hX4)
        have h4eq : Real.log (4 : ℝ) = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
          norm_num
        linarith [half_le_log_two]
      push_cast
      linarith
    have hsqrt_ge1 : (1 : ℝ) ≤ ((Nat.sqrt X : ℕ) : ℝ) := by
      have : 1 ≤ Nat.sqrt X := by rw [Nat.le_sqrt]; omega
      exact_mod_cast this
    have herr_bound : ((L + 1 : ℕ) : ℝ) * ((D₀ : ℕ) : ℝ) +
        ((L + 1 : ℕ) : ℝ) * ((Nat.sqrt X : ℕ) : ℝ) ≤
        3 * ((D₀ + 1 : ℕ) : ℝ) * C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      have h1 : ((D₀ : ℕ) : ℝ) + ((Nat.sqrt X : ℕ) : ℝ) ≤
          ((D₀ + 1 : ℕ) : ℝ) * ((Nat.sqrt X : ℕ) : ℝ) := by
        push_cast
        nlinarith [Nat.cast_nonneg (α := ℝ) D₀]
      rw [le_div_iff₀ (pow_pos hlogX_pos A)]
      calc (((L + 1 : ℕ) : ℝ) * ((D₀ : ℕ) : ℝ) + ((L + 1 : ℕ) : ℝ) * ((Nat.sqrt X : ℕ) : ℝ)) *
            (Real.log (X : ℝ)) ^ A
          = ((L + 1 : ℕ) : ℝ) * (((D₀ : ℕ) : ℝ) + ((Nat.sqrt X : ℕ) : ℝ)) *
            (Real.log (X : ℝ)) ^ A := by ring
        _ ≤ (3 * Real.log (X : ℝ)) * (((D₀ + 1 : ℕ) : ℝ) * ((Nat.sqrt X : ℕ) : ℝ)) *
            (Real.log (X : ℝ)) ^ A :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hL_le h1 (by positivity) (by positivity)) (by positivity)
        _ = 3 * ((D₀ + 1 : ℕ) : ℝ) *
            (((Nat.sqrt X : ℕ) : ℝ) * (Real.log (X : ℝ)) ^ (A + 1)) := by
            rw [pow_succ]; ring
        _ ≤ 3 * ((D₀ + 1 : ℕ) : ℝ) * (C_sq * (X : ℝ)) :=
            mul_le_mul_of_nonneg_left (hsq_log X (by omega)) (by positivity)
        _ = 3 * ((D₀ + 1 : ℕ) : ℝ) * C_sq * (X : ℝ) := by ring
    rw [hdyadic, hsplitJ]
    have htri := abs_add_le
      (∑ j ∈ SmallJ, ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
        f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0))
      (∑ j ∈ LargeJ, ∑ z ∈ (Finset.Icc 1 (X / 2 ^ j)).filter (fun z => z % 2 = 1),
        f (((2 ^ j * z : ℕ) : ZMod q)) * (if g (2 ^ j * z) then (1 : ℝ) else 0))
    have hC1_eq : 2 * C_odd * (3 : ℝ) ^ A * (X : ℝ) / (Real.log (X : ℝ)) ^ A +
        3 * ((D₀ + 1 : ℕ) : ℝ) * C_sq * (X : ℝ) / (Real.log (X : ℝ)) ^ A =
        C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A := by
      dsimp [C₁]; ring
    have hC_le : C₁ * (X : ℝ) / (Real.log (X : ℝ)) ^ A ≤ C * (X : ℝ) / (Real.log (X : ℝ)) ^ A :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_left C₁ _) (by positivity)) (by positivity)
    linarith
  · -- Small X: 2 ≤ X < 4
    have htriv : |∑ x ∈ Finset.Icc 1 X, f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| ≤ (X : ℝ) := by
      calc |∑ x ∈ Finset.Icc 1 X, f (x : ZMod q) * (if g x then (1 : ℝ) else 0)|
          ≤ ∑ x ∈ Finset.Icc 1 X, |f (x : ZMod q) * (if g x then (1 : ℝ) else 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _x ∈ Finset.Icc 1 X, (1 : ℝ) :=
            Finset.sum_le_sum (fun x _ => by cases g x <;> simp [hf1])
        _ = (X : ℝ) := by simp
    have hlog_le : (Real.log (X : ℝ)) ^ A ≤ (Real.log (4 : ℝ)) ^ A :=
      pow_le_pow_left₀ hlogX_pos.le
        (Real.log_le_log (by exact_mod_cast (show 0 < X by omega)) (by exact_mod_cast (show X ≤ 4 by omega))) A
    rw [le_div_iff₀ (pow_pos hlogX_pos A)]
    calc _ * (Real.log (X : ℝ)) ^ A
        ≤ (X : ℝ) * (Real.log (4 : ℝ)) ^ A :=
          mul_le_mul htriv hlog_le (by positivity) (by positivity)
      _ ≤ (X : ℝ) * C := mul_le_mul_of_nonneg_left (le_max_right C₁ _) (by positivity)
      _ = C * (X : ℝ) := mul_comm _ _

end CollatzConjecture.AffineCriterion
