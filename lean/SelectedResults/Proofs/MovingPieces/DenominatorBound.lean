import Mathlib

/-! The valley estimate of project note n-7b302ef125, for Jack Richardson's question
in note n-ce024be548. `L` is log₂ 3. A block `(k,l)` is `k` ones followed by `l` zeros. -/

noncomputable section
namespace CollatzConjecture.ValleyOptimization

def L : ℝ := Real.logb 2 3

theorem L_bounds : 19 / 12 < L ∧ L < 8 / 5 := by
  have h := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
  have a := Real.log_lt_log (by positivity : (0 : ℝ) < 2 ^ 19)
    (show (2 : ℝ) ^ 19 < 3 ^ 12 by norm_num)
  have b := Real.log_lt_log (by positivity : (0 : ℝ) < 3 ^ 5)
    (show (3 : ℝ) ^ 5 < 2 ^ 8 by norm_num)
  rw [Real.log_pow, Real.log_pow] at a b
  norm_num at a b
  unfold L Real.logb
  constructor
  · apply (lt_div_iff₀ h).mpr
    linarith
  · apply (div_lt_iff₀ h).mpr
    linarith

theorem L_gt : 1 < L := by linarith [L_bounds.1]
theorem L_pos : 0 < L := by linarith [L_gt]

/-- The sum of the first n powers, starting at exponent zero. -/
def A : ℕ → ℝ
  | 0 => 0
  | n+1 => L * A n + 1

@[simp] theorem A_zero : A 0 = 0 := rfl
theorem A_succ (n : ℕ) : A (n+1) = L * A n + 1 := rfl
@[simp] theorem A_one : A 1 = 1 := by rw [A_succ, A_zero]; ring

theorem A_nonneg (n : ℕ) : 0 ≤ A n := by
  induction n with
  | zero => simp
  | succ n ih => rw [A_succ]; exact add_nonneg (mul_nonneg L_pos.le ih) zero_le_one

theorem A_le (n : ℕ) : 1 ≤ A (n+1) := by
  rw [A_succ]; linarith [mul_nonneg L_pos.le (A_nonneg n)]

theorem A_formula (n : ℕ) : (L - 1) * A n = L ^ n - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [A_succ, pow_succ]
    linear_combination L * ih

theorem A_diff (n : ℕ) : A (n+1) = A n + L ^ n := by
  rw [A_succ]; linarith [A_formula n]

theorem step_growth (n : ℕ) (hn : 3 ≤ n) : L+1 ≤ L^n := by
  have hL : (3:ℝ)/2 ≤ L := by linarith [L_bounds.1]
  calc
    L+1 ≤ (3/2 : ℝ)^3 := by linarith [L_bounds.2]
    _ ≤ L^3 := pow_le_pow_left₀ (by norm_num) hL _
    _ ≤ L^n := pow_le_pow_right₀ L_gt.le hn

/-- This coefficient is the reciprocal of the optimal saving exponent. -/
def C (n : ℕ) := max (A (n+1)) ((n:ℝ) * (L+1))

theorem C_pos (n : ℕ) : 0 < C n :=
  lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (A_le n)) (le_max_left _ _)

theorem chain_coeff (j t : ℕ) :
    L * (A (j+1) + t) + ((t : ℝ)+1) ≤ C (j+1+t) := by
  by_cases hj : j = 0
  · subst j
    apply le_trans _ (le_max_right _ _)
    push_cast; rw [A_one]; exact le_of_eq (by ring)
  · apply le_trans _ (le_max_left _ _)
    induction t with
    | zero => simp only [Nat.cast_zero, add_zero, zero_add, A_succ (j+1)]; exact le_rfl
    | succ t ih =>
      rw [← Nat.add_assoc (j+1) t 1, A_diff (j+1+t+1)]
      push_cast
      linarith [step_growth (j+1+t+1) (by omega)]

abbrev Run := ℝ × ℝ
abbrev Runs := List Run

def ones : Runs → ℝ
  | [] => 0
  | p :: w => p.1 + ones w

def span : Runs → ℝ
  | [] => 0
  | p :: w => p.1 + p.2 + span w

def drift (w : Runs) := L * ones w - span w
def g (p : Run) := (L-1) * p.1 - p.2
def step (s : ℝ) (p : Run) := max 0 (s + g p)
def rise (s : ℝ) : Runs → ℝ
  | [] => s
  | p :: w => rise (step s p) w

theorem drift_cons (p : Run) (w : Runs) :
    drift (p :: w) = g p + drift w := by
  simp only [drift, g, ones, span]; ring

theorem ones_append (u v : Runs) : ones (u++v) = ones u + ones v := by
  induction u with
  | nil => simp [ones]
  | cons p u ih => simp [ones, ih, add_assoc]

theorem span_append (u v : Runs) : span (u++v) = span u + span v := by
  induction u with
  | nil => simp [span]
  | cons p u ih => simp [span, ih, add_assoc]

theorem rise_append (s : ℝ) (u v : Runs) :
    rise s (u++v) = rise (rise s u) v := by
  induction u generalizing s with
  | nil => rfl
  | cons p u ih => simp [rise, ih]

theorem rise_nonneg {s : ℝ} (hs : 0 ≤ s) (w : Runs) : 0 ≤ rise s w := by
  induction w generalizing s with
  | nil => exact hs
  | cons p w ih => exact ih (le_max_left _ _)

/-- The height after a full pass is the largest suffix sum, including the
empty suffix and possibly the incoming height plus the total drift. -/
theorem rise_pass (w : Runs) {s : ℝ} (hs : 0 ≤ s) :
    rise s w = max (s + drift w) (rise 0 w) := by
  induction w generalizing s with
  | nil => simp [rise, drift, ones, span, hs]
  | cons p w ih =>
    simp only [rise, drift_cons]
    rw [ih (show 0 ≤ step s p from le_max_left _ _),
      ih (show 0 ≤ step 0 p from le_max_left _ _)]
    unfold step
    simp only [zero_add]
    simp only [max_def]
    split_ifs <;> linarith

theorem closed_rise {w : Runs} (hd : drift w < 0) :
    rise (rise 0 w) w = rise 0 w := by
  rw [rise_pass _ (rise_nonneg le_rfl _), max_eq_right (by linarith)]

theorem omit_first (p : Run) (w : Runs) (hd : drift (p::w) < 0) :
    rise 0 (p::w) = rise 0 w := by
  change rise (step 0 p) w = rise 0 w
  rw [rise_pass _ (show 0 ≤ step 0 p from le_max_left _ _)]
  rw [drift_cons] at hd
  have hh := rise_nonneg (s:=0) le_rfl w
  have h0 : drift w ≤ rise 0 w := by
    have h := rise_pass w (show (0:ℝ) ≤ 0 from le_rfl)
    simp only [zero_add] at h
    exact (le_max_left _ _).trans_eq h.symm
  have he : step 0 p + drift w ≤ rise 0 w := by
    unfold step; rw [zero_add]
    rcases le_total 0 (g p) with h|h
    · rw [max_eq_right h]; linarith
    · rw [max_eq_left h]; linarith
  rw [max_eq_right he]

theorem rotate_rise (p : Run) (w : Runs) (hd : drift (p::w) < 0) :
    rise 0 (w ++ [p]) = step (rise 0 (p::w)) p := by
  rw [rise_append, omit_first p w hd]; rfl

/-- Both per-valley savings are bounded by M.
The second inequality controls the amount discarded at the reset. -/
def Fits (M s : ℝ) : Runs → Prop
  | [] => True
  | p :: w => p.1 ≤ s + M ∧ -(s + g p) ≤ M ∧ Fits M (step s p) w

theorem fits_append (M s : ℝ) (u v : Runs) :
    Fits M s (u++v) ↔ Fits M s u ∧ Fits M (rise s u) v := by
  induction u generalizing s with
  | nil => simp [Fits, rise]
  | cons p u ih => simp [Fits, rise, ih, and_assoc]

theorem reset_exists (s : ℝ) (w : Runs) (hd : s + drift w < rise s w) :
    ∃ u v : Runs, w = u ++ v ∧ rise s u = 0 := by
  induction w generalizing s with
  | nil => simp [drift, ones, span, rise] at hd
  | cons p w ih =>
    rw [rise, drift_cons] at hd
    by_cases h : s + g p ≤ 0
    · exact ⟨[p],w,rfl, max_eq_left h⟩
    · rw [show step s p = s + g p by exact max_eq_right (le_of_not_ge h)] at hd
      obtain ⟨u,v,rfl,h0⟩ := ih (s+g p) (by linarith)
      exact ⟨p::u,v,rfl,by rw [rise, show step s p = s + g p by
        exact max_eq_right (le_of_not_ge h)]; exact h0⟩

/-- A chain decomposition with t extra cuts. This strengthened induction
keeps the arbitrary incoming height. A reset starts another chain, and
a non-reset inserts a step at the head of the longest possible chain. -/
theorem cut_bound (w : Runs) {s M b : ℝ} (hs : 0 ≤ s)
    (_hb : 0 ≤ b) (_hm : b ≤ M) (hl : ∀ p ∈ w, (L-1)*b ≤ p.2)
    (hw : w ≠ []) (he : rise s w = 0) (hf : Fits M s w) :
    ∃ j t : ℕ, w.length = j+1+t ∧
      ones w ≤ (A (j+1)+t)*(M-b) + w.length*b + A (j+1)*s ∧
      -drift w ≤ ((t:ℝ)+1)*M + s := by
  induction w generalizing s with
  | nil => contradiction
  | cons p w ih =>
    rw [Fits] at hf
    obtain ⟨h1,h2,hf⟩ := hf
    rw [rise] at he
    by_cases hw' : w = []
    · subst w
      refine ⟨0,0,rfl,?_,?_⟩
      · simp only [ones, List.length_cons, List.length_nil]; push_cast; rw [A_one]; linarith
      · rw [drift_cons, show drift [] = 0 by simp [drift, ones, span]]
        push_cast; linarith
    obtain ⟨j,t,hj,hk,hd⟩ := ih (s:=step s p) (le_max_left _ _)
      (fun a ha => hl a (List.mem_cons_of_mem _ ha)) hw' he hf
    by_cases hr : s + g p ≤ 0
    · rw [show step s p = 0 from max_eq_left hr] at hk hd
      refine ⟨j,t+1,by rw [List.length_cons]; omega,?_,?_⟩
      · rw [ones,List.length_cons]; push_cast
        nlinarith only [hk,h1,mul_le_mul_of_nonneg_right (A_le j) hs]
      · rw [drift_cons]; push_cast; linarith
    · have hr' : step s p = s + g p := max_eq_right (le_of_not_ge hr)
      rw [hr'] at hk hd
      refine ⟨j+1,t,by rw [List.length_cons]; omega,?_,?_⟩
      · have hg : s + g p ≤ L*s + (L-1)*(M-b) := by
          unfold g
          nlinarith only [hl p (by simp),mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr L_gt.le)]
        rw [ones,List.length_cons,A_succ (j+1)]; push_cast
        nlinarith only [h1,hk,mul_le_mul_of_nonneg_left hg (A_nonneg (j+1))]
      · rw [drift_cons]; linarith

theorem cyclic_cut_bound (w : Runs) {M b : ℝ} (hb : 0 ≤ b) (hm : b ≤ M)
    (hl : ∀ p ∈ w, (L-1)*b ≤ p.2) (hd : drift w < 0) (hf : Fits M (rise 0 w) w) :
    ∃ j t : ℕ, w.length = j+1+t ∧
      ones w ≤ (A (j+1)+t)*(M-b) + w.length*b ∧
      -drift w ≤ ((t:ℝ)+1)*M := by
  obtain ⟨u,v,rfl,hr⟩ := reset_exists (rise 0 w) w
    (by rw [closed_rise hd]; linarith)
  have he := closed_rise hd
  rw [rise_append (rise 0 (u++v)), hr] at he
  rw [fits_append,hr] at hf
  have h' : ∀ p ∈ v ++ u, (L-1)*b ≤ p.2 := by
    intro p hp
    exact hl p (by simpa [or_comm] using hp)
  have hw : v ++ u ≠ [] := by
    intro hh
    obtain ⟨rfl,rfl⟩ := List.append_eq_nil_iff.mp hh
    simp [drift,ones,span] at hd
  have hv : rise 0 (v++u) = 0 := by rw [rise_append,he,hr]
  have hf' : Fits M 0 (v++u) := by rw [fits_append,he]; exact ⟨hf.2,hf.1⟩
  obtain ⟨j,t,hj,hk,hs⟩ := cut_bound (v++u) le_rfl hb hm h' hw hv hf'
  have hl' : (v++u).length = (u++v).length := by simp [Nat.add_comm]
  rw [hl'] at hj hk
  rw [ones_append,add_comm (ones v),← ones_append,mul_zero,add_zero] at hk
  rw [add_zero,drift,ones_append,span_append,add_comm (ones v),add_comm (span v),
    ← ones_append,← span_append] at hs
  exact ⟨j,t,hj,hk,hs⟩

/-- Jack's exponent for any cyclic walk, with any number of valleys.
Zero-length descents are allowed in the homogeneous relaxation. -/
theorem score_bound {w : Runs} {M : ℝ} (hm : 0 ≤ M) (hl : ∀ p ∈ w, 0 ≤ p.2)
    (hd : drift w < 0) (hf : Fits M (rise 0 w) w) :
    span w ≤ C w.length * M := by
  obtain ⟨j,t,hj,hk,hs⟩ := cyclic_cut_bound w le_rfl hm
    (by simpa using hl) hd hf
  simp only [sub_zero, mul_zero, add_zero] at hk
  unfold drift at hs
  rw [hj]
  linarith only [hs,mul_le_mul_of_nonneg_left hk L_pos.le,
    mul_le_mul_of_nonneg_right (chain_coeff j t) hm]

/-- One saturated chain. The incoming height s is consumed by the final
run, which ends with a drop of d. Taking b = 0 gives the homogeneous case.
For b = 1/(L-1) the internal zero runs have length exactly one. -/
def chain (M b d : ℝ) : ℕ → ℝ → Runs
  | 0, s => [(s+M, (L-1)*(s+M)+s+d)]
  | n+1, s => (s+M,(L-1)*b) :: chain M b d n (L*s + (L-1)*(M-b))

theorem copies_spec (n : ℕ) {M k z : ℝ} (hk : k ≤ M) (hd : (L-1)*k ≤ z)
    (hd' : z-(L-1)*k ≤ M) :
    let w := List.replicate n (k,z)
    ones w = n*k ∧ span w = n*(k+z) ∧ rise 0 w = 0 ∧ Fits M 0 w := by
  have h : step 0 (k,z) = 0 := by unfold step; rw [max_eq_left]; simp [g,hd]
  induction n with
  | zero => simp [ones,span,rise,Fits]
  | succ n ih =>
    obtain ⟨ho,hs,hr,hf⟩ := ih
    simp only [List.replicate_succ,ones,span,rise,Fits,h,ho,hs,zero_add]
    refine ⟨by push_cast; ring, by push_cast; ring, hr,hk,?_,hf⟩
    simp only [g]; linarith

theorem fits_mono {M M' s : ℝ} {w : Runs} (h : M ≤ M') (hf : Fits M s w) :
    Fits M' s w := by
  induction w generalizing s with
  | nil => trivial
  | cons p w ih =>
    rw [Fits] at hf ⊢
    exact ⟨hf.1.trans (by linarith),hf.2.1.trans h,ih hf.2.2⟩

abbrev Block := ℕ × ℕ
abbrev Word := List Block
def realBlock (p : Block) : Run := (p.1,p.2)
def runs (w : Word) : Runs := w.map realBlock
def K : Word → ℕ
  | [] => 0
  | p :: w => p.1 + K w
def S : Word → ℕ
  | [] => 0
  | p :: w => p.1 + p.2 + S w

/-- The affine map of w is x ↦ (3^K x + P)/2^S. A run of k ones
sends x+1 to (3/2)^k times itself. The l zeros divide the result by 2^l. -/
def P : Word → ℕ
  | [] => 0
  | p :: w => 3^(K w)*(3^p.1-2^p.1) + 2^(p.1+p.2)*P w

def D (w : Word) := 2^(S w) - 3^(K w)
def G (w : Word) := Nat.gcd (D w) (P w)
def Valid (w : Word) := ∀ p ∈ w, 1 ≤ p.1 ∧ 1 ≤ p.2
def Contracts (w : Word) := 3^(K w) < (2:ℕ)^(S w)

@[simp] theorem runs_length (w : Word) : (runs w).length = w.length := by simp [runs]
@[simp] theorem runs_append (u v : Word) : runs (u++v) = runs u ++ runs v := by simp [runs]
@[simp] theorem runs_cons (p : Block) (w : Word) : runs (p::w) = realBlock p :: runs w := rfl

@[simp] theorem runs_K (w : Word) : ones (runs w) = K w := by
  induction w with
  | nil => simp [runs,K,ones]
  | cons p w ih => simp [K,ones,ih,realBlock]

@[simp] theorem runs_S (w : Word) : span (runs w) = S w := by
  induction w with
  | nil => simp [runs,S,span]
  | cons p w ih => simp [S,span,ih,realBlock]

theorem K_append (u v : Word) : K (u++v) = K u + K v := by
  induction u with
  | nil => simp [K]
  | cons p w ih => simp [K,ih,Nat.add_assoc]

theorem S_append (u v : Word) : S (u++v) = S u + S v := by
  induction u with
  | nil => simp [S]
  | cons p w ih => simp [S,ih,Nat.add_assoc]

theorem P_append (u v : Word) : P (u++v) = 3^(K v)*P u + 2^(S u)*P v := by
  induction u with
  | nil => simp [S,P]
  | cons p w ih =>
    simp only [List.cons_append,P,K_append,ih,S,pow_add]; ring

theorem rotate_S (u v : Word) : S (u++v) = S (v++u) := by
  rw [S_append,S_append,Nat.add_comm]

theorem rotate_K (u v : Word) : K (u++v) = K (v++u) := by
  rw [K_append,K_append,Nat.add_comm]

theorem rotate_D (u v : Word) : D (u++v) = D (v++u) := by
  rw [D,rotate_K,rotate_S]; rfl

theorem Valid.rotate {u v : Word} (h : Valid (u++v)) : Valid (v++u) := by
  exact fun p hp => h p (by simpa [or_comm] using hp)

theorem Contracts.rotate {u v : Word} (h : Contracts (u++v)) : Contracts (v++u) := by
  rw [Contracts,rotate_K,rotate_S] at h
  exact h

theorem Contracts.balance {w : Word} (h : Contracts w) :
    3^(K w) + D w = 2^(S w) := Nat.add_sub_of_le h.le

theorem Contracts.pos {w : Word} (h : Contracts w) : 0 < D w := Nat.sub_pos_of_lt h

theorem Contracts.length_pos {w : Word} (h : Contracts w) : 0 < w.length := by
  cases w with
  | nil => simp [Contracts,K,S] at h
  | cons => simp

theorem Contracts.S_pos {w : Word} (h : Contracts w) : 0 < S w := by
  by_contra! a
  rw [Contracts, Nat.eq_zero_of_le_zero a, pow_zero] at h
  have b : 0 < (3:ℕ) ^ K w := by positivity
  omega

theorem Contracts.neg {w : Word} (h : Contracts w) : drift (runs w) < 0 := by
  have a : (3:ℝ)^K w < 2^S w := by exact_mod_cast (show (3:ℕ)^K w < 2^S w from h)
  have b := Real.log_lt_log (by positivity) a
  rw [Real.log_pow,Real.log_pow] at b
  rw [drift,runs_K,runs_S,L,Real.logb,sub_neg,div_mul_eq_mul_div]
  apply (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr
  linarith

theorem Contracts.coprime {w : Word} (h : Contracts w) : (D w).Coprime 2 := by
  have h₂ : 2 ∣ (2:ℕ)^(S w) := dvd_pow_self 2 (Nat.ne_of_gt h.S_pos)
  have a := h.balance
  rw [← a] at h₂
  rw [Nat.coprime_two_right]
  have h₃ : ¬ 2 ∣ (3:ℕ)^(K w) :=
    fun e => (by decide : ¬ 2 ∣ (3:ℕ)) (Nat.prime_two.dvd_of_dvd_pow e)
  have hn : ¬ 2 ∣ D w := fun e => h₃ ((Nat.dvd_add_left e).mp h₂)
  rw [Nat.odd_iff]
  omega

theorem G_pos {w : Word} (h : Contracts w) : 0 < G w :=
  Nat.gcd_pos_of_pos_left _ h.pos

theorem gcd_dvd_rotation {u v : Word} (h : Contracts (u++v)) : G (u++v) ∣ P (v++u) := by
  have hd : G (u++v) ∣ D (u++v) := Nat.gcd_dvd_left _ _
  have hp : G (u++v) ∣ P (u++v) := Nat.gcd_dvd_right _ _
  have e : 2^(S u)*P (v++u) = 3^(K u)*P (u++v) + D (u++v)*P u := by
    have a := h.balance
    rw [K_append,S_append,pow_add,pow_add] at a
    rw [P_append,P_append]
    calc
      _ = 3^(K u)*2^(S u)*P v + (2^(S u)*2^(S v))*P u := by ring
      _ = _ := by rw [← a]; ring
  apply ((Nat.Coprime.of_dvd_left hd h.coprime).pow_right (S u)).dvd_of_dvd_mul_left
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right hp _) (dvd_mul_of_dvd_left hd _)

theorem G_rotation {u v : Word} (h : Contracts (u++v)) : G (u++v) = G (v++u) := by
  apply Nat.dvd_antisymm
  · exact Nat.dvd_gcd (by rw [← rotate_D]; exact Nat.gcd_dvd_left _ _) (gcd_dvd_rotation h)
  · exact Nat.dvd_gcd (by rw [rotate_D]; exact Nat.gcd_dvd_left _ _) (gcd_dvd_rotation h.rotate)

theorem two_dvd_shift {p : Block} {w : Word} (h : Contracts (p::w)) :
    2^p.1 ∣ P (p::w) + D (p::w) := by
  have a := h.balance
  rw [K,S,pow_add,pow_add] at a
  have b := Nat.sub_add_cancel (show (2:ℕ)^p.1 ≤ 3^p.1 from Nat.pow_le_pow_left (by decide) _)
  have e : P (p::w) + D (p::w) + 2^p.1 * 3^K w =
      2^(p.1+p.2)*(2^S w + P w) := by
    rw [P]
    calc
      _ = (3^p.1-2^p.1+2^p.1)*3^K w + D (p::w) + 2^(p.1+p.2)*P w := by ring
      _ = _ := by rw [b,a]; ring
  apply (Nat.dvd_add_left (dvd_mul_right (2^p.1) (3^K w))).mp
  rw [e,pow_add,mul_assoc]
  exact dvd_mul_right _ _

theorem gcd_dvd_shift {p : Block} {w : Word} (h : Contracts (p::w)) :
    G (p::w)*2^p.1 ∣ P (p::w) + D (p::w) := by
  have hd : G (p::w) ∣ D (p::w) := Nat.gcd_dvd_left _ _
  exact ((Nat.Coprime.of_dvd_left hd h.coprime).pow_right p.1).mul_dvd_of_dvd_of_dvd
    (dvd_add (Nat.gcd_dvd_right _ _) hd) (two_dvd_shift h)

def H (w : Word) := rise 0 (runs w)
def T (w : Word) : ℝ := (2:ℝ)^((S w:ℝ)+H w)
def U (w : Word) (p : Block) : ℝ := (3:ℝ)^p.1 * T w
def N (w : Word) : ℝ := (P w:ℝ) + 2^(S w) - 3^(K w)

theorem T_base (w : Word) : (2:ℝ)^(S w) ≤ T w := by
  rw [T,← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (le_add_of_nonneg_right
    (rise_nonneg le_rfl _))

theorem T_pos (w : Word) : 0 < T w := lt_of_lt_of_le (by positivity) (T_base w)

theorem U_exp (w : Word) (p : Block) :
    U w p = (2:ℝ)^((S (w++[p]):ℝ)+(H w+g (realBlock p))) := by
  have a : (3:ℝ)^p.1 = (2:ℝ)^((p.1:ℝ)*L) := by
    rw [mul_comm (p.1:ℝ),Real.rpow_mul_natCast (by norm_num),L,Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  rw [U,a,T,← Real.rpow_add (by norm_num)]
  congr 1
  simp only [S_append,S,g,realBlock]
  push_cast
  ring

theorem T_snoc (w : Word) (p : Block) :
    T (w++[p]) = max ((2:ℝ)^(S (w++[p]))) (U w p) := by
  rw [U_exp,T,← Real.rpow_natCast]
  have hh : H (w++[p]) = max 0 (H w+g (realBlock p)) := by
    rw [H,runs_append,rise_append]; rfl
  rw [hh]
  rcases le_total 0 (H w+g (realBlock p)) with h|h
  · rw [max_eq_right h]
    exact (max_eq_right (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (le_add_of_nonneg_right h))).symm
  · rw [max_eq_left h,add_zero]
    exact (max_eq_left (Real.rpow_le_rpow_of_exponent_le (by norm_num)
      (add_le_of_nonpos_right h))).symm

theorem P_snoc (w : Word) (p : Block) :
    (P (w++[p]):ℝ) = (3:ℝ)^p.1 * P w + 2^(S w)*(3^p.1-2^p.1) := by
  simp only [P_append,K,P,Nat.add_zero,pow_zero,one_mul,mul_zero]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub (Nat.pow_le_pow_left
    (by decide : (2:ℕ) ≤ 3) _)]
  push_cast; rfl

theorem N_snoc (w : Word) (p : Block) :
    N (w++[p]) = (3:ℝ)^p.1*N w + (2^(S (w++[p])) - 2^(S w)*2^p.1) := by
  rw [N,P_snoc,N,K_append]
  simp only [K,Nat.add_zero,pow_add]
  ring

theorem N_eq {w : Word} (h : Contracts w) : N w = (P w:ℝ) + D w := by
  rw [D,N,Nat.cast_sub h.le]
  push_cast; ring

theorem shifted_bounds (w : Word) (p : Block) (hl : 1 ≤ p.2) :
    2 * ((2:ℝ)^(S w)*2^p.1) ≤ 2^S (w++[p]) := by
  have a : (2:ℝ) ≤ 2^p.2 := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hl)
  simp only [S_append,S,Nat.add_zero,pow_add]
  convert mul_le_mul_of_nonneg_right a (show (0:ℝ) ≤ 2^S w*2^p.1 by positivity) using 1
  ring

theorem odd_bounds (p : Block) (hk : 1 ≤ p.1) :
    (3:ℝ)^p.1 ≤ 3*(3^p.1-2^p.1) := by
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le hk
  rw [hi,pow_add,pow_add,pow_one,pow_one]
  linarith [pow_le_pow_left₀ (by norm_num) (by norm_num : (2:ℝ) ≤ 3) i]

/-- A simultaneous induction. The one extra term 3^K in the bound on T
accounts for the incoming height at the very start of an open walk. -/
theorem translation_bounds {w : Word} (hv : Valid w) :
    (P w:ℝ) ≤ w.length*T w ∧ N w ≤ w.length*T w ∧
    T w ≤ (2:ℝ)^S w + 3*P w ∧ T w ≤ max ((3:ℝ)^K w) (2*N w) ∧ 0 ≤ N w := by
  induction w using List.reverseRecOn with
  | nil => norm_num [P,S,K,N,T,H,runs,rise]
  | append_singleton w p ih =>
    obtain ⟨hk,hl⟩ := hv p (by simp)
    obtain ⟨hp,hn,ha,hb,hc⟩ := ih (fun x hx => hv x (by simp [hx]))
    have hu : U w p ≤ T (w++[p]) := by rw [T_snoc]; exact le_max_right _ _
    have ht := T_base (w++[p])
    have hu' := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) w.length)
    have h2 := shifted_bounds w p hl
    have h3 := mul_le_mul_of_nonneg_left (odd_bounds p hk)
      (show (0:ℝ) ≤ 2^S w by positivity)
    have h4 := mul_le_mul_of_nonneg_left (T_base w) (show (0:ℝ) ≤ 3^p.1 by positivity)
    have h5 := mul_nonneg (show (0:ℝ) ≤ 3^p.1 by positivity) hc
    have h6 : (0:ℝ) ≤ 2^S w*2^p.1 := by positivity
    have h7 : (0:ℝ) ≤ 2^S (w++[p]) := by positivity
    simp only [List.length_append,List.length_singleton,Nat.cast_add,Nat.cast_one,N_snoc,P_snoc]
    unfold U at hu hu'
    refine ⟨?_,?_,?_,?_,?_⟩
    · linarith only [mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 3^p.1 by positivity),
        hu',hu,h4,h6]
    · linarith only [mul_le_mul_of_nonneg_left hn (show (0:ℝ) ≤ 3^p.1 by positivity),
        hu',ht,h6]
    · rw [T_snoc,U]
      apply max_le
      · have : (0:ℝ) ≤ (P (w++[p]):ℝ) := by positivity
        rw [P_snoc] at this
        linarith
      · linarith only [h3,h7,mul_le_mul_of_nonneg_left ha
          (show (0:ℝ) ≤ 3^p.1 by positivity)]
    · rw [T_snoc,U]
      apply max_le
      · apply le_trans _ (le_max_right _ _)
        linarith only [h2,h5]
      · rcases le_max_iff.mp hb with h|h
        · apply le_trans _ (le_max_left _ _)
          simp only [K_append,K,Nat.add_zero,pow_add]
          rw [mul_comm (3^K w)]
          exact mul_le_mul_of_nonneg_left h (by positivity)
        · apply le_trans _ (le_max_right _ _)
          linarith only [h2,h6,mul_le_mul_of_nonneg_left h
            (show (0:ℝ) ≤ 3^p.1 by positivity)]
    · linarith only [h2,h5,h6]

theorem P_sharp {w : Word} {p : Block} (hv : Valid (p::w)) :
    U w p ≤ 3*(P (w++[p]):ℝ) ∧
    (P (w++[p]):ℝ) ≤ ((w.length:ℝ)+1)*U w p := by
  obtain ⟨hp,_,ha,_⟩ := translation_bounds (w:=w) (fun q h => hv q (by simp [h]))
  have hk := (hv p (by simp)).1
  have h3 := mul_le_mul_of_nonneg_left (odd_bounds p hk)
    (show (0:ℝ) ≤ 2^S w by positivity)
  have h4 := mul_le_mul_of_nonneg_left (T_base w) (show (0:ℝ) ≤ 3^p.1 by positivity)
  have h6 : (0:ℝ) ≤ 2^S w*2^p.1 := by positivity
  rw [U,P_snoc]
  constructor
  · linarith only [h3,mul_le_mul_of_nonneg_left ha (show (0:ℝ) ≤ 3^p.1 by positivity)]
  · linarith only [h4,h6,mul_le_mul_of_nonneg_left hp (show (0:ℝ) ≤ 3^p.1 by positivity)]

theorem N_sharp {w : Word} (hv : Valid w) (hc : Contracts w) :
    T w ≤ 2*N w ∧ N w ≤ w.length*T w := by
  obtain ⟨_,hn,_,ht,_⟩ := translation_bounds hv
  have h : (3:ℝ)^K w < 2^S w := by exact_mod_cast (show (3:ℕ)^K w < 2^S w from hc)
  exact ⟨(le_max_iff.mp ht).resolve_left (not_le_of_gt (h.trans_le (T_base w))), hn⟩

/-- To test a common lower bound on the residues, inspect Y before each
block and P *after* it. Thus every P and Y is tested, also across the cut. -/
def Below (w : Word) (x : ℝ) : Prop :=
  ∀ (u : Word) (p : Block) (t : Word), w = u ++ p::t →
    x ≤ (P (t++u++[p]):ℝ) ∧ x*2^p.1 ≤ N (p::(t++u))

/-- The minimum of the 2μ residues, expressed by its universal property. -/
def V (w : Word) := sSup {x : ℝ | Below w x}

theorem G_below {w : Word} (hv : Valid w) (hc : Contracts w) :
    Below w (G w) := by
  rintro u p t rfl
  have h1 : Contracts (p::(t++u)) := hc.rotate
  have h3 : Valid (p::(t++u)) := hv.rotate
  have hp : 0 < P (t++u++[p]) := by
    have h := (P_sharp h3).1
    have hU : 0 < U (t++u) p := mul_pos (by positivity) (T_pos _)
    have hp' : (0:ℝ) < P (t++u++[p]) := by linarith
    exact_mod_cast hp'
  have hg : G (u++p::t) = G (p::(t++u)) := G_rotation hc
  rw [hg,N_eq h1]
  constructor
  · have h : G (p::(t++u)) ∣ P (t++u++[p]) :=
      gcd_dvd_rotation (u:=[p]) (v:=t++u) h1
    exact_mod_cast Nat.le_of_dvd hp h
  · have h := Nat.le_of_dvd (show 0 < P (p::(t++u)) + D (p::(t++u)) by
      have := h1.pos; omega) (gcd_dvd_shift h1)
    exact_mod_cast h

theorem Below.le_V {w : Word} {x : ℝ} (h : Below w x) (hc : Contracts w) : x ≤ V w := by
  apply le_csSup (s:={v | Below w v}) _ h
  cases w with
  | nil => have := hc.length_pos; simp at this
  | cons p t =>
    refine ⟨(P (t++[]++[p]):ℝ),?_⟩
    intro y hy
    exact (hy [] p t rfl).1

theorem G_le_V {w : Word} (hv : Valid w) (hc : Contracts w) : (G w:ℝ) ≤ V w :=
  (G_below hv hc).le_V hc

theorem V_pos {w : Word} (hv : Valid w) (hc : Contracts w) : 0 < V w :=
  lt_of_lt_of_le (by exact_mod_cast G_pos hc) (G_le_V hv hc)

theorem V_below {w : Word} (hv : Valid w) (hc : Contracts w) : Below w (V w) := by
  have he : {x | Below w x}.Nonempty := ⟨_,G_below hv hc⟩
  intro u p t hw
  constructor
  · exact csSup_le he fun _ h => (h u p t hw).1
  · have h2 : (0:ℝ) < 2^p.1 := by positivity
    apply (le_div_iff₀ h2).mp
    exact csSup_le he fun _ h => (le_div_iff₀ h2).mpr (h u p t hw).2

theorem H_omit {p : Block} {w : Word} (h : Contracts (p::w)) :
    H (p::w) = H w := omit_first (realBlock p) (runs w) h.neg

theorem H_rotate {p : Block} {w : Word} (h : Contracts (p::w)) :
    H (w++[p]) = step (H (p::w)) (realBlock p) := by
  rw [H,runs_append]
  exact rotate_rise (realBlock p) (runs w) h.neg

/-- Check the two inequalities of Fits at all cuts. -/
theorem fits_iff {M : ℝ} {w : Word} (hc : Contracts w) :
    Fits M (H w) (runs w) ↔
    ∀ (u : Word) (p : Block) (t : Word), w = u ++ p::t →
      let s := H (p::(t++u))
      (p.1:ℝ) ≤ s+M ∧ -(s+g (realBlock p)) ≤ M := by
  have he : ∀ (u t : Word), w = u ++ t → rise (H w) (runs u) = H (t++u) := by
    intro u t hw
    induction u using List.reverseRecOn generalizing t with
    | nil => subst w; simp [runs,rise]
    | append_singleton u p ih =>
      have hw' : w = u++p::t := by simpa using hw
      have h : Contracts (p::(t++u)) := (show Contracts (u++p::t) from hw' ▸ hc).rotate
      rw [runs_append,rise_append,ih (p::t) hw', ← List.append_assoc t u [p],H_rotate h]
      rfl
  constructor
  · intro hf u p t hw
    have a : Fits M (H w) (runs u ++ runs (p::t)) := by
      rw [← runs_append,← hw]; exact hf
    have b := (fits_append _ _ _ _).mp a
    rw [he u _ hw,runs_cons,Fits] at b
    exact ⟨b.2.1,b.2.2.1⟩
  · intro hall
    have aux : ∀ (t u : Word), w = u ++ t → Fits M (rise (H w) (runs u)) (runs t) := by
      intro t
      induction t with
      | nil => intro u _; trivial
      | cons p t ih =>
        intro u hw
        have h := hall u p t hw
        have ih' := ih (u++[p]) (by simpa using hw)
        rw [runs_append,rise_append,runs_cons,rise,he u _ hw] at ih'
        rw [he u _ hw,runs_cons,Fits]
        exact ⟨h.1,h.2,ih'⟩
    exact aux w [] rfl

theorem log_aux {x n a : ℝ} (hx : 0 < x) (hn : 0 < n)
    (ha : x ≤ n*2^a) : Real.logb 2 x ≤ Real.logb 2 n + a := by
  have h := Real.logb_le_logb_of_le (by norm_num : (1:ℝ)<2) hx ha
  rwa [Real.logb_mul hn.ne' (by positivity),Real.logb_rpow (by norm_num) (by norm_num)] at h

/-- The residue upper estimates imply that the observed V furnishes a
feasible budget. Thus the path inequality gives a bound on the actual V. -/
theorem fits_of_V {w : Word} (hv : Valid w) (hc : Contracts w) :
    Fits (S w + Real.logb 2 w.length - Real.logb 2 (V w)) (H w) (runs w) := by
  apply (fits_iff hc).mpr
  intro u p t hw
  have hl : (0:ℝ) < w.length := by exact_mod_cast hc.length_pos
  have hx := V_pos hv hc
  have hb := V_below hv hc u p t hw
  have h' : Valid (p::(t++u)) := (show Valid (u++p::t) from hw ▸ hv).rotate
  have h : Contracts (p::(t++u)) := (show Contracts (u++p::t) from hw ▸ hc).rotate
  have hs : S (p::(t++u)) = S w := by rw [hw,rotate_S u]; rfl
  have hs' : S (t++u++[p]) = S w := by rw [rotate_S _ [p]]; exact hs
  have hn : (p::(t++u)).length = w.length := by simp [hw]; omega
  have hn' : ((t++u).length:ℝ)+1 = w.length := by exact_mod_cast hn
  have hp := hb.1.trans (P_sharp h').2
  have hy := hb.2.trans (N_sharp h' h).2
  rw [hn',U_exp,hs',← H_omit h] at hp
  rw [hn,T,hs] at hy
  have hp' := log_aux hx hl hp
  have hy' := log_aux (mul_pos hx (by positivity)) hl hy
  rw [Real.logb_mul hx.ne' (by positivity),← Real.rpow_natCast,
    Real.logb_rpow (by norm_num) (by norm_num)] at hy'
  dsimp only
  constructor <;> linarith

def budget (w : Word) : ℝ := S w + Real.logb 2 w.length - Real.logb 2 (V w)

def b : ℝ := 1/(L-1)

theorem b_eq : (L-1)*b = 1 := by
  have h := sub_pos.mpr L_gt
  unfold b; field_simp

theorem b_ge : 1 ≤ b := by
  rw [b,le_div_iff₀ (sub_pos.mpr L_gt)]
  linarith [L_bounds.2]

def Cost (n : ℕ) (k e : ℝ) (j t : ℕ) :=
  max ((k + b*(A (j+1)+t-n))/(A (j+1)+t)) (e/((t:ℝ)+1))

def Need (n : ℕ) (k e M : ℝ) :=
  ∃ j t : ℕ, n = j+1+t ∧ Cost n k e j t ≤ M

def Proper (w : Runs) := ∀ p ∈ w, 1 ≤ p.1 ∧ 1 ≤ p.2

def Realizes (n : ℕ) (k e M : ℝ) :=
  ∃ w : Runs, w.length = n ∧ Proper w ∧ ones w = k ∧ drift w = -e ∧
    Fits M (rise 0 w) w

theorem A_ge (n : ℕ) : (n:ℝ) ≤ A n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [A_diff,Nat.cast_add,Nat.cast_one]
    exact add_le_add ih (one_le_pow₀ L_gt.le)

theorem capacity (j t : ℕ) : 0 < A (j+1) + (t:ℝ) := by
  linarith [A_le j,Nat.cast_nonneg (α:=ℝ) t]

theorem cost_iff {n j t : ℕ} {k e M : ℝ} :
    Cost n k e j t ≤ M ↔
      k ≤ (A (j+1)+t)*(M-b) + n*b ∧ e ≤ ((t:ℝ)+1)*M := by
  rw [Cost,max_le_iff,div_le_iff₀ (capacity j t),div_le_iff₀ (by positivity)]
  constructor <;> rintro ⟨h,h'⟩ <;> constructor <;> linarith

theorem min_cost (n : ℕ) (hn : 0 < n) (k e : ℝ) :
    ∃ E : ℝ, IsLeast {x : ℝ | ∃ j t : ℕ, n = j+1+t ∧ x = Cost n k e j t} E ∧
      ∀ M, Need n k e M ↔ E ≤ M := by
  let f (t : ℕ) := Cost n k e (n-1-t) t
  obtain ⟨t,ht,ha⟩ := Finset.exists_min_image (Finset.range n) f
    ⟨0,Finset.mem_range.mpr hn⟩
  rw [Finset.mem_range] at ht
  have h : ∀ j r : ℕ, n = j+1+r → f t ≤ Cost n k e j r := by
    intro j r hr
    have a := ha r (Finset.mem_range.mpr (by omega))
    unfold f at *
    rwa [show n-1-r = j by omega] at a
  refine ⟨f t,⟨⟨n-1-t,t,by omega,rfl⟩,?_⟩,?_⟩
  · rintro _ ⟨j,r,hr,rfl⟩
    exact h j r hr
  · intro M
    constructor
    · rintro ⟨j,r,hr,hM⟩
      exact (h j r hr).trans hM
    · exact fun hM => ⟨n-1-t,t,by omega,hM⟩

theorem real_lower {n : ℕ} {k e M : ℝ} (hn : 0 < n) (hk : (n:ℝ) ≤ k)
    (he : 0 < e) (h : Realizes n k e M) : Need n k e M := by
  obtain ⟨w,hw,hp,ho,hd,hf⟩ := h
  have hd' : drift w < 0 := by linarith
  have hm : 0 ≤ M := by
    by_contra! a
    have hs := score_bound le_rfl (w:=w) (fun p h => zero_le_one.trans (hp p h).2)
      hd' (fits_mono a.le hf)
    have hk' : 0 < k := lt_of_lt_of_le (by exact_mod_cast hn) hk
    unfold drift at hd
    rw [ho] at hd
    linarith [mul_pos L_pos hk']
  rcases le_total b M with h|h
  · obtain ⟨j,t,hn',hk',he'⟩ := cyclic_cut_bound w (zero_le_one.trans b_ge) h
      (fun p hp' => by rw [b_eq]; exact (hp p hp').2) hd' hf
    rw [ho,hw] at hk'
    rw [hd,neg_neg] at he'
    exact ⟨j,t,hw.symm.trans hn',cost_iff.mpr ⟨hk',he'⟩⟩
  · have hl : (L-1)*M ≤ 1 := (mul_le_mul_of_nonneg_left h
      (sub_nonneg.mpr L_gt.le)).trans_eq b_eq
    obtain ⟨j,t,hn',hk',he'⟩ := cyclic_cut_bound w hm le_rfl
      (fun p hp' => hl.trans (hp p hp').2) hd' hf
    rw [ho,hw,sub_self,mul_zero,zero_add] at hk'
    rw [hd,neg_neg] at he'
    have ht : (t:ℝ)+1 ≤ n := by exact_mod_cast (show t+1 ≤ n by omega)
    refine ⟨0,n-1,by omega,cost_iff.mpr ?_⟩
    have hn' : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1=n by omega)
    rw [show 0+1 = (1:ℕ) by rfl,A_one,add_comm (1:ℝ),hn']
    exact ⟨by linarith,he'.trans (mul_le_mul_of_nonneg_right ht hm)⟩

/-- A long chain with unit internal zero runs. We retain its structure for
the later simultaneous rounding of the one-counts and terminal drops. -/
def Tight (s k d : ℝ) : Runs → Prop
  | [] => False
  | [p] => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.1 ≤ s+k ∧ s+g p = -d
  | p::q::w => 1 ≤ p.1 ∧ p.2 = 1 ∧ p.1 ≤ s+k ∧
      0 ≤ s+g p ∧ Tight (s+g p) k d (q::w)

theorem tight_chain (j : ℕ) {v d s : ℝ} (hs : 0 ≤ s) (hv : b ≤ v) (hd : 0 ≤ d) :
    Tight s v d (chain v b d j s) := by
  have h1 : 1 ≤ s+v := by linarith [b_ge]
  induction j generalizing s with
  | zero =>
    rw [chain,Tight]
    have a := mul_le_mul_of_nonneg_left (show b ≤ s+v by linarith) (sub_nonneg.mpr L_gt.le)
    simp only [g]; exact ⟨h1,by linarith [b_eq],le_rfl,by ring⟩
  | succ j ih =>
    let r := L*s + (L-1)*(v-b)
    have hr : 0 ≤ r := add_nonneg (mul_nonneg L_pos.le hs)
      (mul_nonneg (sub_nonneg.mpr L_gt.le) (sub_nonneg.mpr hv))
    have h : s + g (s+v,(L-1)*b) = r := by simp [r,g]; ring
    have h' := ih hr (by linarith [b_ge] : 1 ≤ r+v)
    change Tight s v d ((s+v,(L-1)*b) :: chain v b d j r)
    generalize chain v b d j r = u at h' ⊢
    cases u with
    | nil => contradiction
    | cons q w =>
      rw [Tight,h]
      exact ⟨h1,b_eq,le_rfl,hr,h'⟩

theorem tight_spec {s v d M : ℝ} {w : Runs} (h : Tight s v d w)
    (hv : v ≤ M) (hd : 0 ≤ d) (hd' : d ≤ M) :
    Proper w ∧ drift w = -s-d ∧ rise s w = 0 ∧ Fits M s w := by
  induction w generalizing s with
  | nil => contradiction
  | cons p w ih =>
    cases w with
    | nil =>
      rw [Tight] at h
      have hr : step s p = 0 := by rw [step,max_eq_left (by linarith)]
      refine ⟨by simpa [Proper] using And.intro h.1 h.2.1,?_,hr,?_⟩
      · rw [drift_cons,show drift [] = 0 by simp [drift,ones,span]]; linarith
      · rw [Fits]; exact ⟨by linarith,by linarith,trivial⟩
    | cons q w =>
      rw [Tight] at h
      obtain ⟨ha,hb,hc,he,h⟩ := h
      obtain ⟨hp,hg,hr,hf⟩ := ih h
      rw [drift_cons,rise,Fits,show step s p = s + g p from max_eq_right he]
      refine ⟨?_,by linarith,hr,by linarith,by linarith,hf⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|hx
      · exact ⟨ha,hb.ge⟩
      · exact hp x hx

/-- A design is one tight chain followed by t identical singleton chains. -/
structure Design (n : ℕ) (k e M : ℝ) where
  w : Runs
  t : ℕ
  v : ℝ
  d : ℝ
  tight : Tight 0 v d w
  count : n = w.length+t
  mass : k = ones w + t*v
  deficit : e = ((t:ℝ)+1)*d
  vmin : 1 ≤ v
  vmax : v ≤ M
  dpos : 0 < d
  dmax : d ≤ M
  zmin : 1 ≤ (L-1)*v+d

theorem chain_mass (j : ℕ) (v d a : ℝ) :
    (chain v b d j a).length = j+1 ∧
    ones (chain v b d j a) = A (j+1)*(v-b+a) + ((j:ℝ)+1)*b := by
  induction j generalizing a with
  | zero => simp [chain,ones]; ring
  | succ j ih =>
    rw [chain, List.length_cons, ones, (ih _).1, (ih _).2, A_succ (j+1)]
    push_cast
    exact ⟨rfl, by ring⟩

theorem design_exists {n : ℕ} {k e M : ℝ} (hn : 0 < n) (hk : (n:ℝ) ≤ k)
    (hz : (n:ℝ) ≤ (L-1)*k+e) (he : 0 < e) (h : Need n k e M) :
    Nonempty (Design n k e M) := by
  obtain ⟨j,t,hjt,hcost⟩ := h
  obtain ⟨hK,hE⟩ := cost_iff.mp hcost
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have ha : (n:ℝ) ≤ A (j+1)+t := by
    rw [hjt,Nat.cast_add]
    exact add_le_add_left (A_ge (j+1)) _
  have ht : (t:ℝ)+1 ≤ n := by exact_mod_cast (show t+1 ≤ n by omega)
  have hM : 0 < M := pos_of_mul_pos_right (he.trans_le hE) (by positivity)
  rcases le_total k ((n:ℝ)*b) with h|h
  · let v := k/n
    let d := e/n
    have hv : v*(n:ℝ) = k := div_mul_cancel₀ _ hn'.ne'
    have hd : d*(n:ℝ) = e := div_mul_cancel₀ _ hn'.ne'
    have hn1 : ((n-1:ℕ):ℝ)+1 = n := by exact_mod_cast (show n-1+1=n by omega)
    have h1 : 1 ≤ v := (le_div_iff₀ hn').mpr (by linarith)
    have h2 : 1 ≤ (L-1)*v+d := by
      apply le_of_mul_le_mul_right _ hn'
      linarith only [hz,hd,congrArg (fun x => (L-1)*x) hv]
    have h3 : v ≤ M := by
      apply (div_le_iff₀ hn').mpr
      rcases le_total M b with a|a
      · linarith only [hK,mul_le_mul_of_nonpos_right ha (sub_nonpos.mpr a)]
      · linarith only [h,mul_le_mul_of_nonneg_left a hn'.le]
    have h4 : d ≤ M := (div_le_iff₀ hn').mpr (by
      linarith only [hE,mul_le_mul_of_nonneg_right ht hM.le])
    refine ⟨⟨[(v,(L-1)*v+d)],n-1,v,d,?_,?_,?_,?_,h1,h3,div_pos he hn',h4,h2⟩⟩
    · rw [Tight]
      exact ⟨h1,h2,by simp,by simp [g]⟩
    · simp; omega
    · simp only [ones]
      linarith only [hv,congrArg (fun x => x*v) hn1]
    · rw [hn1,mul_comm,hd]
  · let v := (k+b*(A (j+1)+t-n))/(A (j+1)+t)
    let d := e/((t:ℝ)+1)
    have hv : v*(A (j+1)+t) = k+b*(A (j+1)+t-n) := div_mul_cancel₀ _ (capacity j t).ne'
    have hd : d*((t:ℝ)+1) = e := div_mul_cancel₀ _ (by positivity)
    have h1 : b ≤ v := (le_div_iff₀ (capacity j t)).mpr (by linarith)
    have h2 : 1 ≤ (L-1)*v+d := by
      have hd' : 0 < d := div_pos he (by positivity)
      linarith [b_eq,mul_le_mul_of_nonneg_left h1 (sub_nonneg.mpr L_gt.le)]
    have h3 : v ≤ M := (le_trans (le_max_left _ _) hcost)
    have h4 : d ≤ M := (le_trans (le_max_right _ _) hcost)
    have hd' : 0 < d := div_pos he (by positivity)
    obtain ⟨hl,ho⟩ := chain_mass j v d 0
    refine ⟨⟨chain v b d j 0,t,v,d,tight_chain j le_rfl h1 hd'.le,?_,?_,
      by rw [mul_comm,hd],b_ge.trans h1,h3,hd',h4,h2⟩⟩
    · rw [hl,hjt]
    · have hjt' : (n:ℝ) = (j:ℝ)+1+t := by exact_mod_cast hjt
      linarith only [hv,ho,congrArg (fun x => x*b) hjt']

theorem Design.realizes {n : ℕ} {k e M : ℝ} (D : Design n k e M) : Realizes n k e M := by
  obtain ⟨w,t,v,d,h,hn,hk,he,h1,h2,h3,h4,h5⟩ := D
  obtain ⟨hp,hg,hr,hf⟩ := tight_spec h h2 h3.le h4
  let z := (L-1)*v+d
  obtain ⟨ho,hs,hr',hf'⟩ := copies_spec t h2 (z:=z) (by unfold z; linarith)
    (by unfold z; linarith)
  refine ⟨w++List.replicate t (v,z),?_,?_,?_,?_,?_⟩
  · rw [List.length_append,List.length_replicate,hn]
  · intro p hmem
    rcases List.mem_append.mp hmem with hmem|hmem
    · exact hp p hmem
    · rw [(List.mem_replicate.mp hmem).2]; exact ⟨h1,h5⟩
  · rw [ones_append,ho,hk]
  · rw [drift,ones_append,span_append,ho,hs,he]
    unfold drift at hg
    unfold z; linarith
  · rw [rise_append,hr,hr',fits_append,hr]
    exact ⟨hf,hf'⟩

theorem exact_fixed_counts {n : ℕ} {k e : ℝ} (hn : 0 < n) (hk : (n:ℝ) ≤ k)
    (hz : (n:ℝ) ≤ (L-1)*k+e) (he : 0 < e) :
    ∃ E : ℝ, IsLeast {x : ℝ | ∃ j t : ℕ, n = j+1+t ∧ x = Cost n k e j t} E ∧
      IsLeast {M : ℝ | Realizes n k e M} E := by
  obtain ⟨E,hE,hm⟩ := min_cost n hn k e
  obtain ⟨D⟩ := design_exists hn hk hz he ((hm E).mpr le_rfl)
  exact ⟨E,hE,D.realizes,fun M h => (hm M).mp (real_lower hn hk he h)⟩

theorem proper_totals {w : Runs} (h : Proper w) :
    (w.length:ℝ) ≤ ones w ∧ (w.length:ℝ) ≤ span w - ones w := by
  induction w with
  | nil => simp [ones,span]
  | cons p w ih =>
    have hp := h p (by simp)
    specialize ih (fun q hq => h q (by simp [hq]))
    rw [ones,span,List.length_cons,Nat.cast_add,Nat.cast_one]
    constructor <;> linarith

theorem Valid.K_min {w : Word} (hv : Valid w) : w.length ≤ K w := by
  induction w with
  | nil => simp
  | cons p w ih =>
    have h := (hv p (by simp)).1
    specialize ih (fun q hq => hv q (by simp [hq]))
    rw [K,List.length_cons]; omega

theorem fixed_log_upper {w : Word} (hv : Valid w) (hc : Contracts w) :
    let k : ℝ := K w
    let e := (S w:ℝ)-L*k
    ∃ E : ℝ, IsLeast {x : ℝ | ∃ j t : ℕ, w.length = j+1+t ∧
      x = Cost w.length k e j t} E ∧
      Real.logb 2 (G w) ≤ Real.logb 2 (V w) ∧
      Real.logb 2 (V w) ≤ S w - E + Real.logb 2 w.length := by
  have hd : drift (runs w) = -((S w:ℝ)-L*K w) := by
    rw [drift,runs_K,runs_S]; ring
  have hr : Realizes w.length (K w) ((S w:ℝ)-L*K w) (budget w) := by
    refine ⟨runs w,runs_length _,?_,runs_K w,hd,fits_of_V hv hc⟩
    intro p hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨h1,h2⟩ := hv q hq
    exact ⟨by change (1:ℝ) ≤ (q.1:ℝ); exact_mod_cast h1,
      by change (1:ℝ) ≤ (q.2:ℝ); exact_mod_cast h2⟩
  have hs := real_lower hc.length_pos (by exact_mod_cast hv.K_min)
    (by linarith [hc.neg]) hr
  obtain ⟨E,hE,hm⟩ := min_cost _ hc.length_pos (K w) ((S w:ℝ)-L*K w)
  have h := (hm _).mp hs
  unfold budget at h
  exact ⟨E,hE,Real.logb_le_logb_of_le (by norm_num) (by exact_mod_cast G_pos hc)
    (G_le_V hv hc),by linarith⟩

namespace Manuscript

def bits : Word → List Bool
  | [] => []
  | p::w => List.replicate p.1 true ++ (List.replicate p.2 false ++ bits w)

def act : List Bool → ℚ → ℚ
  | [], x => x
  | b::l, x => act l (if b then (3*x+1)/2 else x/2)

theorem act_append (l r : List Bool) (x : ℚ) : act (l++r) x = act r (act l x) := by
  induction l generalizing x with
  | nil => rfl
  | cons b l ih => rw [List.cons_append,act,ih,act]

private theorem act_ones (n : ℕ) (x : ℚ) :
    act (List.replicate n true) x = (3^n*x+(3^n-2^n))/2^n := by
  induction n generalizing x with
  | zero => simp [act]
  | succ n ih =>
    rw [List.replicate_succ,act,ih]
    simp only [ite_true,pow_succ]
    field_simp
    ring

private theorem act_zeros (n : ℕ) (x : ℚ) :
    act (List.replicate n false) x = x/2^n := by
  induction n generalizing x with
  | zero => simp [act]
  | succ n ih =>
    rw [List.replicate_succ,act,ih]
    simp [pow_succ]
    field_simp

theorem affine_formula (w : Word) (x : ℚ) :
    act (bits w) x = (3^K w*x+P w)/2^S w := by
  induction w generalizing x with
  | nil => simp [act,bits,P,K,S]
  | cons p w ih =>
    rw [bits,act_append,act_append,act_ones,act_zeros,ih,K,P,S]
    have h : (2:ℕ)^p.1 ≤ 3^p.1 := Nat.pow_le_pow_left (by norm_num) _
    rw [Nat.cast_add,Nat.cast_mul,Nat.cast_sub h,Nat.cast_mul]
    push_cast
    simp only [pow_add]
    field_simp
    ring

def root (w : Word) : ℚ := (P w:ℚ)/D w

theorem fixed_iff {w : Word} (hc : Contracts w) (x : ℚ) :
    act (bits w) x = x ↔ x = root w := by
  have hD : (0:ℚ) < D w := by exact_mod_cast hc.pos
  have he : (3:ℚ)^K w + D w = 2^S w := by exact_mod_cast hc.balance
  rw [affine_formula,root,div_eq_iff (by positivity),eq_div_iff hD.ne',← he]
  constructor <;> intro h <;> linarith

theorem root_den {w : Word} (hc : Contracts w) :
    (root w).den = D w / G w := by
  have h := hc.pos.ne'
  have hp : (P w:ℚ) = ((P w:ℤ):ℚ) := by simp
  have hd : (D w:ℚ) = ((D w:ℤ):ℚ) := by simp
  rw [root,hp,hd,Rat.intCast_div_eq_divInt,Rat.den_divInt]
  simp [G,h,Int.gcd]

/-- The whole chain of inequalities printed in the manuscript. Here j+1 is
the longest chain length and t+1 the number of cuts in the extremizing design. -/
theorem estimate {w : Word} (hv : Valid w) (hc : Contracts w) :
    let e := (S w:ℝ)-L*K w
    ∃ E, IsLeast {x : ℝ | ∃ j t : ℕ, w.length = j+1+t ∧
        x = Cost w.length (K w) e j t} E ∧
      IsLeast {M : ℝ | Realizes w.length (K w) e M} E ∧
      (S w:ℝ)/C w.length ≤ E ∧
      (G w:ℝ) ≤ V w ∧
      V w ≤ (w.length:ℝ)*2^((S w:ℝ)-E) ∧
      (w.length:ℝ)*2^((S w:ℝ)-E) ≤
        (w.length:ℝ)*2^((S w:ℝ)-(S w:ℝ)/C w.length) := by
  let e := (S w:ℝ)-L*K w
  have hp : Proper (runs w) := by
    intro p hm
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hm
    obtain ⟨ha,hb⟩ := hv q hq
    exact ⟨by change (1:ℝ) ≤ (q.1:ℝ); exact_mod_cast ha,
      by change (1:ℝ) ≤ (q.2:ℝ); exact_mod_cast hb⟩
  have he : 0 < e := by
    have h := hc.neg
    rw [drift,runs_S,runs_K] at h
    unfold e; linarith
  obtain ⟨hk,hz⟩ := proper_totals hp
  rw [runs_length,runs_K] at hk
  rw [runs_length,runs_K,runs_S] at hz
  obtain ⟨E,hE,hm⟩ := exact_fixed_counts hc.length_pos hk (by unfold e; linarith) he
  obtain ⟨F,hF,_,hU⟩ := fixed_log_upper hv hc
  have hEF : E = F := le_antisymm (hE.2 hF.1) (hF.2 hE.1)
  rw [← hEF] at hU
  have hpos : 0 < E := by
    obtain ⟨j,t,_,h⟩ := hE.1
    rw [h,Cost]
    exact lt_of_lt_of_le (div_pos he (by positivity)) (le_max_right _ _)
  obtain ⟨v,hn,hpr,ho,hd,hf⟩ := hm.1
  have hs : drift v < 0 := by linarith
  have hS : span v = S w := by rw [drift,ho] at hd; unfold e at hd; linarith
  have hu := score_bound hpos.le (fun p h => zero_le_one.trans (hpr p h).2) hs hf
  rw [hS,hn,mul_comm] at hu
  have hle := (div_le_iff₀ (C_pos w.length)).mpr hu
  refine ⟨E,hE,hm,hle,G_le_V hv hc,?_,?_⟩
  · have a := (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (V_pos hv hc)).mp hU
    rwa [Real.rpow_add (by norm_num),Real.rpow_logb (by norm_num) (by norm_num)
      (by exact_mod_cast hc.length_pos),mul_comm] at a
  · exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)) (by positivity)

/-- Direct formulation for the reduced denominator of any rational
number fixed by the composition of the prescribed binary branches. -/
theorem denominator_bound {w : Word} (hv : Valid w) (hc : Contracts w)
    (x : ℚ) (hx : act (bits w) x = x) :
    let e := (S w:ℝ)-L*K w
    ∃ E, IsLeast {z : ℝ | ∃ j t : ℕ, w.length = j+1+t ∧
        z = Cost w.length (K w) e j t} E ∧
      (D w:ℝ) / ((w.length:ℝ) * 2^((S w:ℝ)-E)) ≤ x.den := by
  obtain ⟨E,hE,_,_,hG,hV,_⟩ := estimate hv hc
  refine ⟨E,hE,?_⟩
  have hden : x.den * G w = D w := by
    rw [(fixed_iff hc x).mp hx,root_den hc]
    exact Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hr : (0:ℝ) < w.length := by exact_mod_cast hc.length_pos
  apply (div_le_iff₀ (by positivity)).mpr
  calc
    (D w:ℝ) = (x.den:ℝ)*G w := by exact_mod_cast hden.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (hG.trans hV) (by positivity)

/-- With three valleys, the run-count term alone suffices. -/
theorem three_cut {j t : ℕ} {k e : ℝ} (hn : 3 = j+1+t) (hk : 6 ≤ k) :
    (10*k+35)/51 ≤ Cost 3 k e j t := by
  have hl : L < 65/41 := by
    have logs (p q : ℕ) (h : (3:ℕ)^p < 2^q) :
        (p:ℝ)*Real.log 3 < (q:ℝ)*Real.log 2 := by
      have hr : (3:ℝ)^p < 2^q := by exact_mod_cast h
      have he := Real.log_lt_log (by positivity) hr
      rwa [Real.log_pow, Real.log_pow] at he
    have hh := logs 41 65 (by decide)
    push_cast at hh
    rw [L,Real.logb]
    apply (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr
    linarith
  have hb : (5:ℝ)/3 ≤ b := by
    rw [b,le_div_iff₀ (by linarith [L_gt] : 0 < L-1)]
    linarith
  have lo : 3 ≤ A (j+1)+(t:ℝ) := by
    have h := A_ge (j+1)
    have he : (3:ℝ) = (j:ℝ)+1+t := by exact_mod_cast hn
    push_cast at h
    linarith
  have hi : A (j+1)+t ≤ (51:ℝ)/10 := by
    have h2 := pow_le_pow_left₀ L_pos.le hl.le 2
    rcases (show j = 0 ∧ t = 2 ∨ j = 1 ∧ t = 1 ∨ j = 2 ∧ t = 0 by omega) with
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> norm_num [A_succ] <;> linarith
  unfold Cost
  apply le_trans _ (le_max_left _ _)
  apply (le_div_iff₀ (capacity j t)).mpr
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hb (sub_nonneg.mpr lo),
    mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ k-5)]

/-- A test at any bit threshold. Compare exponents symbolically. -/
theorem three_bits {w : Word} (hv : Valid w) (hn : w.length = 3)
    (hk : 6 ≤ K w) (hg : 4*3^K w ≤ (2:ℕ)^S w) (x : ℚ) (hx : act (bits w) x = x)
    (n : ℕ) (ht : (n:ℝ) < (10*(K w:ℝ)-67)/51) : (2:ℕ)^n < x.den := by
  have hc : Contracts w := by
    have h : 0 < (3:ℕ)^K w := by positivity
    unfold Contracts
    omega
  obtain ⟨E,hE,hx'⟩ := denominator_bound hv hc x hx
  obtain ⟨j,t,hj,hcost⟩ := hE.1
  rw [hn] at hj hx'
  have he : (n:ℝ)+2 < E := by
    rw [hcost,hn]
    have hk' : (6:ℝ) ≤ K w := by exact_mod_cast hk
    refine lt_of_lt_of_le ?_ (three_cut hj hk')
    linarith only [ht]
  have hD : 3*(2:ℝ)^S w ≤ 4*D w := by
    have h : 4*(3:ℝ)^K w ≤ 2^S w := by exact_mod_cast hg
    have h' : (3:ℝ)^K w + D w = 2^S w := by exact_mod_cast hc.balance
    linarith only [h,h']
  have hp : (4:ℝ)*2^n*2^((S w:ℝ)-E) < 2^S w := by
    have hf : (4:ℝ) = 2^(2:ℝ) := by norm_num
    rw [hf,← Real.rpow_natCast,← Real.rpow_natCast,
      ← Real.rpow_add (by norm_num),← Real.rpow_add (by norm_num)]
    apply Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2)
    linarith only [he]
  push_cast at hx'
  rw [div_le_iff₀ (by positivity)] at hx'
  by_contra! hu
  have hx'' : (x.den:ℝ) ≤ 2^n := by exact_mod_cast hu
  have hu' := mul_le_mul_of_nonneg_right hx''
    (show (0:ℝ) ≤ 3 * (2:ℝ)^((S w:ℝ)-E) by positivity)
  linarith only [hx',hu',hD,hp]

/-- At these counts the reduced denominator of the rational fixed
point exceeds 2^116. No enumeration of words enters the proof. -/
theorem fixed_point_117 {w : Word} (hv : Valid w)
    (hn : w.length = 3) (hk : K w = 600) (hs : S w = 1000)
    (x : ℚ) (hx : act (bits w) x = x) : (2:ℕ)^116 < x.den := by
  have gap (t : ℕ) (ht : 2+8*t ≤ S w) (he : K w = 5*t) :
      4*3^K w ≤ (2:ℕ)^S w := by
    rw [he,pow_mul]
    calc
      _ ≤ 2^2 * ((2:ℕ)^8)^t :=
        Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (by norm_num) t)
      _ ≤ _ := by
        rw [← pow_mul,← pow_add]
        exact Nat.pow_le_pow_right (by decide) ht
  apply three_bits hv hn (by omega) (gap 120 (by omega) (by omega)) x hx
  rw [hk]
  norm_num

end Manuscript

end CollatzConjecture.ValleyOptimization
end
