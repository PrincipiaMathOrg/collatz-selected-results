import Mathlib.Data.Nat.Log
import SelectedResults.Proofs.AffineRank.FixedColumns
import SelectedResults.Proofs.AffineRank.PairedItinerary

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Community.Ledger.AffineRankAdaptive`
-/

namespace CollatzConjecture.AR

/-- A fixed block that at least doubles a ratio eventually exceeds any natural target. -/
private theorem grow {u v k : ℕ} (hv : 0 < v) (block : 2*v^k ≤ u^k)
    (c : ℕ) : ∃ t : ℕ, c*v^t < u^t := by
  refine ⟨k*c, ?_⟩
  have p := Nat.pow_le_pow_left block c
  rw [mul_pow] at p
  rw [pow_mul, pow_mul]
  exact (Nat.mul_lt_mul_of_pos_right (show c < 2^c from Nat.lt_two_pow_self) (by positivity)).trans_le p

/-- Bring a positive ratio into the interval (3/4,1) by crossing the top endpoint
for the first time. A single shrinking step costs strictly less than a factor of 4/3. -/
private theorem below (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    ∃ m n : ℕ,
      let M := a*(2^2)^m*(2^22)^n
      let N := b*3^m*(3^14)^n
      3*N < 4*M ∧ M < N := by
  obtain ⟨m, hm⟩ := grow (u := 2^2) (v := 3) (k := 3) (by decide) (by decide) b
  let A := a*(2^2)^m
  let C := b*3^m
  have init : C ≤ A := hm.le.trans (Nat.le_mul_of_pos_left _ ha)
  have cp : 0 < C := by dsimp [C]; positivity
  obtain ⟨n, hn⟩ := grow (u := 3^14) (v := 2^22) (k := 6) (by decide) (by decide) A
  have hit : ∃ n : ℕ, A*(2^22)^n < C*(3^14)^n :=
    ⟨n,hn.trans_le (Nat.le_mul_of_pos_left _ cp)⟩
  have first := Nat.find_spec hit
  have earlier := @Nat.find_min _ _ hit
  generalize eq : Nat.find hit = t at first earlier
  cases t with
  | zero => simp at first; omega
  | succ t =>
    have prev : C*(3^14)^t ≤ A*(2^22)^t := Nat.le_of_not_gt (earlier (Nat.lt_succ_self t))
    refine ⟨m,t+1,?_,first⟩
    change 3*(C*(3^14)^(t+1)) < 4*(A*(2^22)^(t+1))
    rw [pow_succ,pow_succ]
    have pos : 0 < C*(3^14)^t := by positivity
    calc
      3*(C*((3^14)^t*3^14)) = (C*(3^14)^t)*(3*3^14) := by ring
      _ < (C*(3^14)^t)*(4*2^22) := Nat.mul_lt_mul_of_pos_left (by decide) pos
      _ ≤ (A*(2^22)^t)*(4*2^22) := Nat.mul_le_mul_right _ prev
      _ = 4*(A*((2^22)^t*2^22)) := by ring

theorem tune (a b : ℕ) (ha : 0 < a) (hb : 0 < b) (side : Bool) :
    ∃ m n : ℕ,
      let M := a*(2^2)^m*(2^22)^n
      let N := b*3^m*(3^14)^n
      if side then N < M ∧ 3*M < 4*N else 2*N < 3*M ∧ M < N := by
  cases side with
  | false =>
    obtain ⟨m,n,lo,hi⟩ := below a b ha hb
    refine ⟨m,n,?_,hi⟩
    dsimp at lo ⊢
    omega
  | true =>
    obtain ⟨m,n,lo,hi⟩ := below (3*a) (4*b) (by positivity) (by positivity)
    refine ⟨m,n,?_,?_⟩ <;> dsimp at lo hi ⊢ <;>
      simp only [Nat.mul_assoc] at lo hi ⊢ <;> omega
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open PairWindow
def SChart (f g F G : ℕ → ℕ) (L e : ℕ) : Prop :=
  ∃ a b : ℕ, ∀ n : ℕ,
    shortcutStep^[L] (f (a+2^L*n)) = F (b+3^e*n) ∧
    shortcutStep^[L] (g (a+2^L*n)) = G (b+3^e*n)
def Band (side : Bool) (M N : ℕ) : Prop :=
  if side then N < M ∧ 3*M < 4*N else 2*N < 3*M ∧ M < N
def Send (p q : F) (a : ℕ) (side : Bool) (y e : ℕ) : Prop :=
  ∃ u v L : ℕ, 0 < v ∧ Band side (a*v) (3^e) ∧ ∀ t : ℕ,
    shortcutStep^[L] (argument p (u+v*t)) = y+3^e*t ∧
    shortcutStep^[L] (argument q (u+v*t)) = upper (y+3^e*t)
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open PairWindow
local notation "T" => shortcutStep

variable {f g h j u v : ℕ → ℕ} {L K e i : ℕ}

theorem SChart.trans (s : SChart f g h j L e) (t : SChart h j u v K i) :
    SChart f g u v (L+K) (e+i) := by
  obtain ⟨a,b,r⟩ := s
  obtain ⟨c,d,w⟩ := t
  obtain ⟨p,q,_,z⟩ := PairWindow.cross b c e K 0
  refine ⟨a+2^L*p,d+3^i*q,fun n => ?_⟩
  have eq : b+3^e*(p+2^K*n) = c+2^K*(q+3^e*n) := by
    rw [mul_add,←add_assoc,z];ring
  rw [show a+2^L*p+2^(L+K)*n = a+2^L*(p+2^K*n) by rw [pow_add];ring,
      show d+3^i*q+3^(e+i)*n = d+3^i*(q+3^e*n) by rw [pow_add];ring,
      Nat.add_comm L K, Function.iterate_add_apply, Function.iterate_add_apply,
      (r _).1, (r _).2, eq]
  exact w _

theorem SChart.refl (f g : ℕ → ℕ) : SChart f g f g 0 0 :=
  ⟨0,0,fun n => by simp⟩

theorem SChart.repeat (s : SChart f g f g L e) (m : ℕ) :
    SChart f g f g (L*m) (e*m) := by
  induction m with
  | zero => exact SChart.refl _ _
  | succ m ih =>
    rw [Nat.mul_succ,Nat.mul_succ]
    exact ih.trans s

private theorem upper_shift {a : ℕ} (p : 0 < a) (d n : ℕ) :
    upper (a+d*n) = upper a + d*(3*n) := by
  unfold upper
  rw [Nat.mul_add,Nat.mul_left_comm d]
  omega

theorem return_chart {a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (x : T^[L] a=b) (y : T^[L] (upper a)=upper b)
    (p : shortcutSlope L a=3^e) (q : shortcutSlope L (upper a)=3^e) :
    SChart id upper id upper L e := by
  refine ⟨a,b,fun n => ?_⟩
  simp only [id_eq]
  rw [upper_shift ha,upper_shift hb,shortcutIterate_add_pow,shortcutIterate_add_pow,x,y,p,q]
  exact ⟨rfl,rfl⟩

theorem loop_short : SChart id upper id upper 2 1 := by
  apply return_chart (a:=1) (b:=1) <;> decide +kernel

theorem loop_long : SChart id upper id upper 22 14 := by
  apply return_chart (a:=34815) (b:=39703) <;> decide +kernel

theorem loops (m n : ℕ) : SChart id upper id upper (2*m+22*n) (m+14*n) := by
  simpa only [one_mul] using (loop_short.repeat m).trans (loop_long.repeat n)

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter Function

variable {K : Type*} [Field K] {v : F → ℕ → K}

def Detect (v : F → ℕ → K) (P : ℕ → Prop) : Prop :=
  ∃ (p q : F) (a b : ℕ), p ≠ q ∧ 0 < a ∧
    ∀ᶠ t in atTop, v p t = 1 → v q t = 0 → P (a*t+b)

theorem Detect.lift {P Q : ℕ → Prop} (h : Detect v P)
    {m : ℕ} (hm : 0 < m) (r : ℕ)
    (imp : ∀ᶠ n in atTop, P n → Q (m*n+r)) : Detect v Q := by
  obtain ⟨p,q,a,b,ne,ha,ev⟩ := h
  obtain ⟨N,hN⟩ := eventually_atTop.mp imp
  refine ⟨p,q,m*a,m*b+r,ne,Nat.mul_pos hm ha,?_⟩
  filter_upwards [ev,eventually_ge_atTop N] with t e ht one zero
  rw [show m*a*t+(m*b+r) = m*(a*t+b)+r by ring]
  have lo := Nat.le_mul_of_pos_left t ha
  exact hN _ (by omega) (e one zero)

theorem Detect.mono {P Q : ℕ → Prop} (h : Detect v P)
    (imp : ∀ n, P n → Q n) : Detect v Q :=
  h.lift (m:=1) (by decide) 0 (Eventually.of_forall (by simpa using imp))

theorem Detect.pair (v : F → ℕ → K) {p q : F} (ne : p ≠ q) :
    Detect v (fun n => v p n = 1 ∧ v q n = 0) := by
  exact ⟨p,q,1,0,ne,by decide,Eventually.of_forall fun t x y => by simp [x,y]⟩

private theorem different_next (p : F) : p ≠ p.next := by
  intro h
  have e := congrArg F.a h
  simp [F.next] at e

theorem Detect.zeros
    (step : ∀ p d, ∀ᶠ n in atTop, v (F.step p d) n = v p (2*n+(if d then 1 else 0)))
    (p q : F) : Detect v (fun n => v p n = 0 ∧ v q n = 0) := by
  let Bad := fun s : Bool → F =>
    ¬ Detect v (fun n => v (s true) n = 0 ∧ v (s false) n = 0)
  have inject {s : Bool → F} (b : Bad s) : Injective s := by
    have diff : s true ≠ s false := by
      intro e
      apply b
      apply (Detect.pair v (different_next (s true)).symm).mono
      intro n h
      exact ⟨h.2,e ▸ h.2⟩
    intro i j h
    cases i <;> cases j <;> first | rfl | exact (diff h).elim | exact (diff h.symm).elim
  have descend {s : Bool → F} (b : Bad s) (d : Bool) : Bad (child s d) := by
    intro hit
    apply b
    apply hit.lift (m:=2) (by decide) (if d then 1 else 0)
    filter_upwards [step (s true) d,step (s false) d] with n ht hf
    simp only [child,ht,hf,imp_self]
  have cl : Closed Bad := ⟨inject,fun b d => .inl (descend b d)⟩
  by_contra no
  have beginBad : Bad (fun d => if d then p else q) := by simpa [Bad] using no
  obtain ⟨s,d,b,both⟩ := someFull (s:=fun d : Bool => if d then p else q) cl beginBad true false (by decide)
  obtain ⟨j,ne,h⟩ := both true
  exact ne (inject (descend b d) h)

private theorem detect_small
    (step : ∀ p d, ∀ᶠ n in atTop, v (F.step p d) n = v p (2*n+(if d then 1 else 0)))
    {ι : Type} [Fintype ι] [Nonempty ι] {s : ι → F} {a : ι → K} (c : K)
    (size : Fintype.card ι ≤ 2) (inj : Injective s) (nz : ∀ i, a i ≠ 0) :
    Detect v (fun n => c + ∑ i, a i * v (s i) n ≠ 0) := by
  classical
  have low := Fintype.card_pos (α:=ι)
  rcases (show (Finset.univ : Finset ι).card = 1 ∨
      (Finset.univ : Finset ι).card = 2 by rw [Finset.card_univ];omega) with one|two
  · obtain ⟨i,e⟩ := Finset.card_eq_one.mp one
    by_cases z : c=0
    · apply (Detect.pair v (different_next (s i))).mono
      intro n h
      rw [z,zero_add,e,Finset.sum_singleton,h.1,mul_one]
      exact nz i
    apply (Detect.zeros step (s i) (s i)).mono
    intro n h
    rwa [e,Finset.sum_singleton,h.1,mul_zero,add_zero]
  obtain ⟨i,j,ne,e⟩ := Finset.card_eq_two.mp two
  by_cases z : c=0
  · apply (Detect.pair v (inj.ne ne)).mono
    intro n h
    rw [z,zero_add,e,Finset.sum_pair ne,h.1,h.2,mul_one,mul_zero,add_zero]
    exact nz i
  apply (Detect.zeros step (s i) (s j)).mono
  intro n h
  rwa [e,Finset.sum_pair ne,h.1,h.2,mul_zero,mul_zero,add_zero,add_zero]

private def noWitness (v : F → ℕ → K) (c : K) (m : ℕ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : Nonempty ι) (s : ι → F) (a : ι → K),
    Fintype.card ι = m ∧ Injective s ∧ (∀ i, a i ≠ 0) ∧
      ¬ Detect v (fun n => c + ∑ i, a i * v (s i) n ≠ 0)

/-- Combine the coefficients on each fibre, removing the zero totals.
A singleton fibre with nonzero coefficient guarantees nonempty support. -/
private theorem shrinkTest {ι : Type} [Fintype ι] {s : ι → F} {a : ι → K}
    {c : K} {i : ι} (nz : a i ≠ 0) (single : ∀ j, s i = s j → i = j)
    (rel : ¬ Detect v (fun n => c + ∑ j, a j * v (s j) n ≠ 0)) :
    ∃ m ≤ (Finset.univ.image s).card, noWitness v c m := by
  classical
  let tot := fun p : F => ∑ j with s j = p, a j
  let S := Finset.univ.image s
  let A := S.filter fun p => tot p ≠ 0
  have one : tot (s i) = a i := by
    have h : (Finset.univ.filter fun j => s j = s i) = {i} := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_singleton]
      exact ⟨fun e => (single j e.symm).symm, fun e => congrArg s e⟩
    simp [tot,h]
  have member : s i ∈ A := Finset.mem_filter.mpr
    ⟨Finset.mem_image_of_mem s (Finset.mem_univ i), one ▸ nz⟩
  refine ⟨A.card,Finset.card_le_card (Finset.filter_subset _ _),
    ↥A,inferInstance,⟨⟨_,member⟩⟩,Subtype.val,fun p => tot p.val,
    Fintype.card_coe A,Subtype.val_injective,fun p => (Finset.mem_filter.mp p.property).2,?_⟩
  intro hit
  apply rel
  apply hit.mono
  intro n hn
  have agg : (∑ p ∈ S, tot p * v p n) = ∑ j, a j * v (s j) n := by
    have h : ∀ j ∈ (Finset.univ : Finset ι), s j ∈ S :=
      fun j hj => Finset.mem_image_of_mem _ hj
    rw [← Finset.sum_fiberwise_of_maps_to h (fun j => a j * v (s j) n)]
    apply Finset.sum_congr rfl
    intro p _
    unfold tot
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    rw [(Finset.mem_filter.mp hj).2]
  have keep : (∑ p ∈ A, tot p * v p n) = ∑ p ∈ S, tot p * v p n := by
    apply Finset.sum_filter_of_ne
    intro p _ h e
    exact h (by rw [e,zero_mul])
  rw [Finset.sum_coe_sort A (fun p => tot p * v p n),keep,agg] at hn
  exact hn

private theorem threeDistinct {ι : Type} [Fintype ι] (h : ¬ Fintype.card ι ≤ 2) (i j : ι) :
    ∃ k, k ≠ i ∧ k ≠ j := by
  classical
  by_contra! no
  have sub : Finset.univ ⊆ ({i,j} : Finset ι) := by
    intro k _
    by_cases e : k = i
    · simp [e]
    · simp [no k e]
  apply h
  rw [← Finset.card_univ]
  exact (Finset.card_le_card sub).trans
    ((Finset.card_insert_le i {j}).trans (by simp))

/-- A single ordered pair forces the nonzero set of a given affine test
after a fixed restriction, using only the eventual branch identities. -/
theorem force
    (step : ∀ p d, ∀ᶠ n in atTop, v (F.step p d) n = v p (2*n+(if d then 1 else 0)))
    {ι : Type} [Fintype ι] {s : ι → F} {a : ι → K}
    (inj : Injective s) (nz : ∃ i, a i ≠ 0) (c : K) :
    Detect v (fun n => c + ∑ i, a i * v (s i) n ≠ 0) := by
  classical
  by_contra rel
  obtain ⟨i,hi⟩ := nz
  obtain ⟨m,_,hm⟩ := shrinkTest hi (fun _ e => inj e) rel
  have ex : ∃ n, noWitness v c n := ⟨m,hm⟩
  obtain ⟨J,inst,ne,r,b,card,ir,nb,dep⟩ := Nat.find_spec ex
  let Bad := fun q : J → F => ¬ Detect v (fun n => c + ∑ j, b j * v (q j) n ≠ 0)
  have size : ¬ Fintype.card J ≤ 2 := fun h => dep (detect_small step c h ir nb)
  have descend {q : J → F} (hq : Bad q) (d : Bool) : Bad (child q d) := by
    intro found
    apply hq
    apply found.lift (m:=2) (by decide) (if d then 1 else 0)
    have moves : ∀ᶠ n in atTop, ∀ j, v (child q d j) n = v (q j) (2*n+(if d then 1 else 0)) :=
      eventually_all.mpr (fun j => step (q j) d)
    filter_upwards [moves] with n e
    simp only [e,imp_self]
  obtain ⟨q,d,path,coll,k,only⟩ := singleton (threeDistinct size) ir
  have hq : Bad q := by
    clear coll only
    induction path with
    | start _ => exact dep
    | more _ e _ ih => exact descend ih e
  have single : ∀ j, child q d k = child q d j → k = j :=
    fun j e => by_contra (fun n => only j n e)
  obtain ⟨z,hz,rz⟩ := shrinkTest (nb k) single (descend hq d)
  have bound := Nat.find_min' ex rz
  have le : (Finset.univ.image (child q d)).card ≤ (Finset.univ : Finset J).card :=
    Finset.card_image_le
  have eq : (Finset.univ.image (child q d)).card = (Finset.univ : Finset J).card := by
    rw [Finset.card_univ,card] at le ⊢
    omega
  have image_inj := Finset.card_image_iff.mp eq
  exact coll (fun _ _ e => image_inj (Finset.mem_univ _) (Finset.mem_univ _) e)

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter PairWindow

theorem Band.mul {s : Bool} {M N : ℕ}
    (h : Band s M N) {r : ℕ} (hr : 0 < r) : Band s (M*r) (N*r) := by
  cases s <;> simp only [Band, Bool.false_eq_true,ite_false,ite_true] at *
  · rw [←mul_assoc,←mul_assoc 3]
    exact ⟨Nat.mul_lt_mul_of_pos_right h.1 hr, Nat.mul_lt_mul_of_pos_right h.2 hr⟩
  · rw [←mul_assoc 3,←mul_assoc 4]
    exact ⟨Nat.mul_lt_mul_of_pos_right h.1 hr, Nat.mul_lt_mul_of_pos_right h.2 hr⟩

theorem Send.refine {p q : F} {a y e : ℕ} {side : Bool} (h : Send p q a side y e)
    (b r : ℕ) : Send p q a side (y+3^e*b) (e+r) := by
  obtain ⟨u,v,L,o,g,t⟩ := h
  refine ⟨u+v*b,v*3^r,L,by positivity,?_,fun n => ?_⟩
  · rw [←mul_assoc,pow_add]
    exact g.mul (by positivity)
  · rw [show u+v*b+v*3^r*n=u+v*(b+3^r*n) by ring,
        show y+3^e*b+3^(e+r)*n=y+3^e*(b+3^r*n) by rw [pow_add]; ring]
    exact t _

def CanSend : Prop :=
  ∀ {p q : F}, p ≠ q → ∀ {a : ℕ}, 0 < a → ∀ (side : Bool) {z k : ℕ}, z%3 ≠ 0 → 0 < k →
    ∃ b h : ℕ, Send p q a side (z+3^k*b) (k+h)

theorem batch {J : Type} (go : CanSend) (p q : J → F) (a : J → ℕ)
    (ne : ∀ j, p j ≠ q j) (ha : ∀ j, 0 < a j) (l : Finset (J × Bool)) :
    ∃ y e : ℕ, y%3≠0 ∧ 0 < e ∧ ∀ j ∈ l, Send (p j.1) (q j.1) (a j.1) j.2 y e := by
  classical
  induction l using Finset.induction_on with
  | empty => exact ⟨1,1,by decide,by decide,by simp⟩
  | @insert j l _ ih =>
    obtain ⟨z,k,o,h,t⟩ := ih
    obtain ⟨b,r,m⟩ := go (ne j.1) (ha j.1) j.2 o h
    refine ⟨z+3^k*b,k+r,?_,by omega,?_⟩
    · have d : 3 ∣ 3^k*b := dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
      omega
    · intro i u
      rcases Finset.mem_insert.mp u with rfl|w
      · exact m
      · exact (t i w).refine b r

theorem iterate_label {f : ℕ → Bool} (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (L : ℕ) (n : ℕ) (hn : 0 < n) : f n = f (shortcutStep^[L] n) := by
  induction L generalizing n with
  | zero => rfl
  | succ l ih => rw [Function.iterate_succ_apply,←ih _ (shortcutStep_pos hn),←inv _ hn]

theorem Send.deliver {p q : F} {a y e : ℕ} {side : Bool} (h : Send p q a side y e)
    {f : ℕ → Bool} (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (ha : 0 < a) (b : ℕ) {P : ℕ → Prop}
    (ev : ∀ᶠ t : ℕ in atTop,
      f (argument p t) = true → f (argument q t) = false → P (a*t+b)) :
    ∃ u v : ℕ, 0 < v ∧ Band side v (3^e) ∧ ∀ᶠ t in atTop,
      f (y+3^e*t) = true → f (upper (y+3^e*t)) = false → P (u+v*t) := by
  obtain ⟨u,v,L,o,g,t⟩ := h
  refine ⟨a*u+b,a*v,by positivity,g,?_⟩
  have up : Tendsto (fun n : ℕ => u+v*n) atTop atTop := by
    apply tendsto_atTop_mono (f:=id) _ tendsto_id
    intro n
    have := Nat.le_mul_of_pos_left n o
    change n ≤ u+v*n
    omega
  filter_upwards [up.eventually ev,up.eventually (argument_eventually_pos p),
    up.eventually (argument_eventually_pos q)] with n imp pos qpos one zero
  rw [show a*u+b+a*v*n=a*(u+v*n)+b by ring]
  apply imp
  · rw [iterate_label inv L _ pos,(t n).1,one]
  · rw [iterate_label inv L _ qpos,(t n).2,zero]

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open PairWindow
local notation "T" => shortcutStep
set_option maxHeartbeats 600000

private theorem send_shift {p : F} {s : ℕ} (hs : p.b.natAbs ≤ s) :
    (3:ℤ)^p.a * s + p.b = (argument p s : ℤ) := by
  have h : (s:ℤ) ≤ 3^p.a*s := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right
      (one_le_pow₀ (n:=p.a) (by decide : (1:ℤ) ≤ 3)) (Int.natCast_nonneg s)
  unfold argument
  omega

private theorem send_add {p : F} {s : ℕ} (hs : p.b.natAbs ≤ s) (n : ℕ) :
    argument p (s+n) = argument p s + 3^p.a*n := by
  have h : (3:ℤ)^p.a * (s+n : ℕ) + p.b = ((argument p s + 3^p.a*n : ℕ) : ℤ) := by
    push_cast
    rw [← send_shift hs]
    ring
  unfold argument at *
  rw [h,Int.toNat_natCast]

private theorem send_back {p q : F} (ne : p ≠ q) :
    Chart (argument p) (argument q) id upper := by
  let s := p.b.natAbs + q.b.natAbs
  have hp : p.b.natAbs ≤ s := by unfold s; omega
  have hq : q.b.natAbs ≤ s := by unfold s; omega
  let j : Job := ((argument p s,p.a),(argument q s,q.a))
  have hj : j.1 ≠ j.2 := by
    intro h
    have he : argument p s = argument q s := congrArg Prod.fst h
    have ha : p.a = q.a := congrArg Prod.snd h
    have hb : p.b = q.b := by
      have hl := send_shift hp
      rw [ha,he,←send_shift hq] at hl
      omega
    exact ne (by cases p; cases q; simp_all)
  obtain ⟨L,a,b,e,pos,hit⟩ := chart_back (d:=j) hj
  refine ⟨L,s+a,b,e,pos,fun n => ?_⟩
  rw [add_assoc,send_add hp,send_add hq]
  exact hit n

private theorem send_target {z : ℕ} (k : ℕ) (hz : z%3 ≠ 0) :
    Chart id upper (fun n => z + 3^k*n) (fun n => upper (z + 3^k*n)) := by
  have eq : (fun n => upper (z + 3^k*n)) = (fun n => (3*z-1)+3^(k+1)*n) := by
    funext n
    rw [upper, pow_succ',mul_assoc,mul_add]
    omega
  rw [eq]
  exact target _ _ _ _ hz (by omega)

/-- Two fixed return loops put the prescribed chart in either ratio band. -/
theorem send {p q : F} (ne : p ≠ q) {a : ℕ} (ha : 0 < a) (side : Bool)
    {z k : ℕ} (unit : z%3 ≠ 0) :
    ∃ b h : ℕ, Send p q a side (z+3^k*b) (k+h) := by
  obtain ⟨L,u,v,e,_,hu⟩ := send_back ne
  obtain ⟨K,r,t,i,_,hr⟩ := send_target k unit
  have left : SChart (argument p) (argument q) id upper L e := ⟨u,v,hu⟩
  have right : SChart id upper (fun n => z + 3^k*n)
      (fun n => upper (z + 3^k*n)) K i := ⟨r,t,hr⟩
  obtain ⟨m,n,tuned⟩ := tune (a*2^(L+K)) (3^(k+e+i)) (by positivity) (by positivity) side
  obtain ⟨x,b,hit⟩ := (left.trans (loops m n)).trans right
  let length := L + (2*m + 22*n) + K
  let h := e + (m + 14*n) + i
  refine ⟨b,h,x,2^length,length,by positivity,?_,fun w => ?_⟩
  · have hM : a * 2^length = (a*2^(L+K))*(2^2)^m*(2^22)^n := by
      unfold length
      simp only [pow_add,pow_mul]
      ring
    have hN : 3^(k+h) = 3^(k+e+i)*3^m*(3^14)^n := by
      unfold h
      simp only [pow_add,pow_mul]
      ring
    rw [hM,hN]
    exact tuned
  rw [show z+3^k*b+3^(k+h)*w = z+3^k*(b+3^h*w) by rw [pow_add]; ring]
  exact hit w
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter

def octaveSide (w : ℕ) : Bool := decide (2*w < 3*2^(Nat.log 2 w))

theorem Band.octave {v w : ℕ} (h : Band (octaveSide w) v w) :
    Nat.log 2 v = Nat.log 2 w := by
  have hw : w ≠ 0 := by
    unfold Band at h
    split at h <;> omega
  have lo := Nat.pow_log_le_self 2 hw
  have hi := Nat.lt_pow_succ_log_self (by decide : 1 < 2) w
  rw [pow_succ] at hi
  simp only [Band, octaveSide, decide_eq_true_eq] at h
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · split at h <;> omega
  · rw [pow_succ]
    split at h <;> omega

private theorem mul_margin {a b : ℕ} (h : a < b) (n : ℕ) :
    a*n+n ≤ b*n := by
  simpa only [Nat.succ_mul] using Nat.mul_le_mul_right n (Nat.succ_le_of_lt h)

theorem Band.eventually {d : Bool} {M N : ℕ} (h : Band d M N) (b y : ℕ) :
    ∀ᶠ n : ℕ in atTop, Band d (b+M*n) (y+N*n) := by
  filter_upwards [eventually_ge_atTop (3*b + 2*y + 1)] with n hn
  unfold Band at h ⊢
  split at h <;> rename_i hd
  · rw [ite_eq_left hd]
    have h₁ := mul_margin h.1 n
    have h₂ := mul_margin h.2 n
    simp only [mul_assoc] at h₂
    omega
  · rw [ite_eq_right hd]
    have h₁ := mul_margin h.1 n
    have h₂ := mul_margin h.2 n
    simp only [mul_assoc] at h₁
    omega

theorem same_octave_side (y e : ℕ) (b M : Bool → ℕ)
    (band : ∀ side, Band side (M side) (3^e)) :
    ∀ᶠ n : ℕ in atTop, let side := octaveSide (y+3^e*n);
                        Nat.log 2 (b side + M side*n) = Nat.log 2 (y+3^e*n) := by
  filter_upwards [(band true).eventually (b true) y,
    (band false).eventually (b false) y] with n ht hf
  dsimp only
  apply Band.octave
  cases octaveSide (y+3^e*n)
  · exact hf
  · exact ht

theorem same_octave (y e : ℕ) (b M : Bool → ℕ)
    (band : ∀ side, Band side (M side) (3^e)) :
    ∀ᶠ n : ℕ in atTop, ∃ side : Bool,
      Nat.log 2 (b side+M side*n) = Nat.log 2 (y+3^e*n) := by
  filter_upwards [same_octave_side y e b M band] with n hn
  exact ⟨octaveSide (y+3^e*n),hn⟩

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter
open scoped Classical

private noncomputable def blockGaps (S : Set ℕ) (k j : ℕ) : Finset ℕ :=
  (Finset.Ico (2^k) (2^(k+j))).filter fun n => n ∉ S

private theorem add_octave (S : Set ℕ) (k j : ℕ) :
    (blockGaps S k (j+1)).card ≤ (blockGaps S k j).card + (gaps S (k+j)).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro n hn
  simp only [blockGaps,Finset.mem_filter,Finset.mem_Ico,←Nat.add_assoc,pow_succ'] at hn
  rw [Finset.mem_union,mem_gaps]
  by_cases h : n < 2^(k+j)
  · exact .inl (Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨hn.1.1,h⟩,hn.2⟩)
  exact .inr ⟨⟨le_of_not_gt h,hn.1.2⟩,hn.2⟩

private theorem block_bound {S : Set ℕ} (h : S ∈ sparse) (j b c : ℕ) :
    ∀ᶠ k : ℕ in atTop, c*k^b*(blockGaps S k j).card ≤ 2^k := by
  induction j generalizing c with
  | zero => exact Eventually.of_forall (fun k => by simp [blockGaps])
  | succ j ih =>
    obtain ⟨N,hN⟩ := eventually_atTop.mp (mem_sparse.mp h b (2^j*(2*c)))
    filter_upwards [ih (2*c), eventually_ge_atTop N] with k prev low
    have next : 2*c*k^b*(gaps S (k+j)).card ≤ 2^k := by
      apply Nat.le_of_mul_le_mul_left (c:=2^j) _ (Nat.two_pow_pos j)
      have hi := hN (k+j) (by omega)
      rw [pow_add,mul_comm (2^k)] at hi
      simp only [mul_assoc] at hi ⊢
      apply le_trans _ hi
      iterate 3 apply Nat.mul_le_mul_left
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_add_right k j) b)
    apply le_trans (Nat.mul_le_mul_left _ (add_octave S k j))
    rw [Nat.mul_add]
    simp only [mul_assoc] at prev next ⊢
    omega

theorem sparse_affine (a : ℕ) (ha : 0 < a) (b : ℕ) :
    Tendsto (fun n : ℕ => b+a*n) sparse sparse := by
  apply tendsto_def.mpr
  intro S h
  apply mem_sparse.mpr
  intro d c
  let j := b+2*a
  filter_upwards [block_bound h j d c] with k bound
  apply le_trans _ bound
  apply Nat.mul_le_mul_left
  apply Finset.card_le_card_of_injOn (fun n => b+a*n)
  · intro n hn
    obtain ⟨⟨lo,hi⟩,out⟩ := mem_gaps.mp hn
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Ico.mpr ⟨?_,?_⟩,out⟩
    · exact lo.trans ((Nat.le_mul_of_pos_left n ha).trans (Nat.le_add_left _ _))
    · calc
        b+a*n ≤ b*2^k+a*(2*2^k) := Nat.add_le_add
          (Nat.le_mul_of_pos_right b (Nat.two_pow_pos k)) (Nat.mul_le_mul_left _ hi.le)
        _ = 2^k*j := by unfold j; ring
        _ < 2^(k+j) := by
          rw [pow_add]
          exact Nat.mul_lt_mul_of_pos_left Nat.lt_two_pow_self (Nat.two_pow_pos k)
  · intro n _ m _ e
    exact Nat.eq_of_mul_eq_mul_left ha (Nat.add_left_cancel e)
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter PairWindow

def Separates (f : ℕ → Bool) : Prop :=
  ∀ p q : F, p ≠ q → ∃ᶠ n in sparse,
    f (argument p n) = true ∧ f (argument q n) = false

theorem Separates.door {f : ℕ → Bool} (sep : Separates f) (y e : ℕ) (o : y%3 ≠ 0) :
    ∃ᶠ n in sparse, f (y+3^e*n) = true ∧ f (upper (y+3^e*n)) = false := by
  have pos : 0 < y := by omega
  let p : F := ⟨e,(y:ℤ)⟩
  let q : F := ⟨e+1,(3*y-1:ℕ)⟩
  have ne : p ≠ q := by
    intro eq
    have := congrArg F.a eq
    simp [p,q] at this
  apply (sep p q ne).mono
  intro n h
  have eval (a b : ℕ) : argument ⟨a,b⟩ n = b+3^a*n := by
    unfold argument
    have hnat : (3:ℤ)^a*(n:ℤ)+b=((b+3^a*n:ℕ):ℤ) := by push_cast; ring
    simp only [hnat,Int.toNat_natCast]
  have hi : upper (y+3^e*n) = 3*y-1 + 3^(e+1)*n := by
    rw [upper,pow_succ',mul_assoc,mul_add];omega
  rw [hi,←eval,←eval]
  exact h

def Hit (f : ℕ → Bool) (P : ℕ → Prop) : Prop :=
  ∃ (p q : F) (a b : ℕ), p ≠ q ∧ 0 < a ∧
    ∀ᶠ t : ℕ in atTop, f (argument p t)=true → f (argument q t)=false → P (a*t+b)

theorem Detect.hit {K : Type*} [Field K] {f : ℕ → Bool} {P : ℕ → Prop}
    (h : Detect (binary (K:=K) f) P) : Hit f P := by
  obtain ⟨p,q,a,b,ne,pos,g⟩ := h
  refine ⟨p,q,a,b,ne,pos,?_⟩
  filter_upwards [g] with n w one zero
  exact w (by simp [binary,one]) (by simp [binary,zero])

theorem adaptive {J : Type} [Finite J] {f : ℕ → Bool}
    (inv : ∀ n, 0 < n → f n = f (shortcutStep n))
    (sep : Separates f)
    (P : J → ℕ → Prop) (hit : ∀ j, Hit f (P j)) (choice : ℕ → J) :
    ∃ᶠ n in sparse, P (choice (Nat.log 2 n)) n := by
  classical
  let _ := Fintype.ofFinite J
  choose p q a b ne ha ev using hit
  have go : CanSend := by intro p q ne a ha side z k unit _;exact send ne ha side unit
  obtain ⟨y,e,o,_,charts⟩ := batch go p q a ne ha Finset.univ
  have deliver (j : J) (side : Bool) :
      ∃ u v : ℕ, 0 < v ∧ Band side v (3^e) ∧ ∀ᶠ t in atTop,
        f (y+3^e*t) = true → f (upper (y+3^e*t)) = false → P j (u+v*t) :=
      (charts (j,side) (Finset.mem_univ _)).deliver inv (ha j) (b j) (ev j)
  choose u v hv band pass using deliver
  intro miss
  have all (j : J) (side : Bool) :
      ∀ᶠ t in sparse, f (y+3^e*t) = true → f (upper (y+3^e*t)) = false →
      j ≠ choice (Nat.log 2 (u j side + v j side*t)) := by
    have h := (sparse_affine (v j side) (hv j side) (u j side)).eventually miss
    filter_upwards [h,(pass j side).filter_mono sparse_top] with n w use one zero eq
    exact w (eq ▸ use one zero)
  have together : ∀ᶠ t in sparse, ∀ j, f (y+3^e*t) = true →
      f (upper (y+3^e*t)) = false → j ≠ choice (Nat.log 2 (y+3^e*t)) := by
    apply eventually_all.mpr
    intro j
    filter_upwards [eventually_all.mpr (all j),
      (same_octave y e (u j) (v j) (band j)).filter_mono sparse_top] with t ok ht one zero
    obtain ⟨side,eq⟩ := ht
    rw [←eq]
    exact ok side one zero
  obtain ⟨n,⟨one,zero⟩,out⟩ := ((sep.door y e o).and_eventually together).exists
  exact out _ one zero rfl
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter
open scoped Classical

theorem worst {J : Type} [Fintype J] [Nonempty J] (P : J → ℕ → Prop)
    (det : ∀ r : ℕ → J, ∃ᶠ n in sparse, P (r (Nat.log 2 n)) n) :
    ∃ B : ℕ, ∃ᶠ k : ℕ in atTop, ∀ j : J, 2^k < k^B *
      ((Finset.Ico (2^k) (2*2^k)).filter (P j)).card := by
  let S := fun (k : ℕ) (j : J) => (Finset.Ico (2^k) (2*2^k)).filter (P j)
  have each (k : ℕ) : ∃ i, ∀ j, (S k i).card ≤ (S k j).card := by
    obtain ⟨i,_,h⟩ := Finset.univ.exists_min_image (fun j => (S k j).card)
      Finset.univ_nonempty
    exact ⟨i,fun j => h j (Finset.mem_univ j)⟩
  choose r hr using each
  by_contra! no
  apply det r
  change {n | ¬P (r (Nat.log 2 n)) n} ∈ sparse
  apply sparse_of_bound
  intro b
  refine ⟨1,?_⟩
  filter_upwards [no b] with k hk
  obtain ⟨j,hj⟩ := hk
  have eq : gaps {n | ¬P (r (Nat.log 2 n)) n} k = S k (r k) := by
    ext n
    simp only [mem_gaps,Set.mem_ofPred_eq,not_not,S,Finset.mem_filter,Finset.mem_Ico]
    by_cases h : 2^k ≤ n ∧ n < 2*2^k
    · have e : Nat.log 2 n = k := Nat.log_eq_of_pow_le_of_lt_pow h.1
        (by rw [pow_succ'];exact h.2)
      rw [e]
    simp [h]
  rw [eq,one_mul]
  exact (Nat.mul_le_mul_left _ (hr k j)).trans hj
end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter
open scoped Classical
variable {ι : Type} [Fintype ι] {f : ℕ → Bool}

theorem mask_counts {β : Type} [Finite β] (row pred : ℕ → β)
    (agree : pred =ᶠ[sparse] row)
    (inv : ∀ n, 0 < n → f n = f (shortcutStep n)) (sep : Separates f) :
    ∃ B : ℕ, ∃ᶠ k : ℕ in atTop, ∀ R : β → Prop, Hit f (fun n => R (row n)) →
      2^k < k^B * ((Finset.Ico (2^k) (2*2^k)).filter fun n => R (pred n)).card := by
  let J := {R : β → Prop // Hit f (fun n => R (row n))}
  let _ : Fintype J := Fintype.ofFinite J
  have yes : Hit f (fun _ => True) :=
    ⟨⟨0,0⟩,⟨1,0⟩,1,0,by decide,by decide,Eventually.of_forall (fun _ _ _ => trivial)⟩
  have _ : Nonempty J := ⟨⟨fun _ => True,yes⟩⟩
  have test (r : ℕ → J) : ∃ᶠ n in sparse, (r (Nat.log 2 n)).val (pred n) := by
    have h := adaptive inv sep (fun (j : J) n => j.val (row n)) (fun j => j.property) r
    exact (h.and_eventually agree).mono (fun n hn => (hn.2.symm ▸ hn.1))
  obtain ⟨B,h⟩ := worst (fun (j : J) n => j.val (pred n)) test
  exact ⟨B,h.mono (fun k low R hr => low ⟨R,hr⟩)⟩

/-- Before choosing a field, coefficients, or a constant, we can
choose one exponent and an unbounded set of common dyadic octaves. -/
theorem simultaneous (s : ι → F) (pred : ℕ → ι → Bool)
    (agree : pred =ᶠ[sparse] (fun n i => f (argument (s i) n)))
    (inv : ∀ n, 0 < n → f n = f (shortcutStep n)) (sep : Separates f)
    (inj : Function.Injective s) :
    ∃ B : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ (K : Type*) [Field K] (a : ι → K) (c : K), (∃ i, a i ≠ 0) →
        2^k < k^B * ((Finset.Ico (2^k) (2*2^k)).filter fun n =>
          c + ∑ i, a i * (if pred n i then 1 else 0) ≠ 0).card := by
  obtain ⟨B,h⟩ := mask_counts _ _ agree inv sep
  refine ⟨B,h.mono ?_⟩
  intro k hk K _ a c ne
  have hit := (force (binary_step f inv) inj ne c).hit
  convert hk (fun r => c + ∑ i, a i * (if r i then 1 else 0) ≠ 0) hit using 1
  congr 3

end CollatzConjecture.AR

namespace CollatzConjecture.AR
open Filter AffineCriterion
open scoped Classical

theorem separates_of_failure (hpred : PositiveUnitPredecessorMass)
    (fail : ¬(NoNontrivialCycle ∧ NoDivergentOrbit)) :
    Separates reachesOneBool := by
  intro p q ne miss
  obtain ⟨b,h,_⟩ := collatz_of_affine_rare_orientation hpred (hartForm p) (hartForm q)
    (hart_distinct ne)
  exact fail (h (missing_rare miss b))

variable {ι : Type} [Fintype ι]

theorem predict_rows (k : ℕ) (r : ι → ℕ) (g : ℕ → Bool)
    (good : g =ᶠ[sparse] reachesOneBool) :
    (fun n i => g (2^k*n+r i)) =ᶠ[sparse]
      (fun n i => reachesOneBool (argument (col k (r i)) n)) := by
  have h (i : ι) : ∀ᶠ n in sparse, g (2^k*n+r i) =
      reachesOneBool (argument (col k (r i)) n) := by
    have shifted := (sparse_affine (2^k) (Nat.two_pow_pos k) (r i)).eventually
      (p:=fun m => g m = reachesOneBool m) good
    filter_upwards [shifted,(col_eval reachesOneBool inv k (r i)).filter_mono sparse_top]
      with n hs hn
    rw [←hn,add_comm]
    exact hs
  exact (eventually_all.mpr h).mono (fun _ u => funext u)

/-- Full affine rank on common octaves before choosing a field,
coefficients, or constant. The exceptional rows may be adversarial. -/
theorem robust_columns (hpred : PositiveUnitPredecessorMass)
    (fail : ¬(NoNontrivialCycle ∧ NoDivergentOrbit))
    (d : ℕ) (r : ι → ℕ) (g : ℕ → Bool)
    (inj : Function.Injective (fun i => col d (r i))) (good : g =ᶠ[sparse] reachesOneBool) :
    ∃ B : ℕ, ∃ᶠ k : ℕ in atTop,
      ∀ (K : Type*) [Field K] (a : ι → K) (c : K), (∃ i, a i ≠ 0) →
        2^k < k^B * ((Finset.Ico (2^k) (2*2^k)).filter fun n =>
          c + ∑ i, a i * (if g (2^d*n+r i) then 1 else 0) ≠ 0).card :=
  simultaneous _ _ (predict_rows d r g good) inv (separates_of_failure hpred fail) inj

end CollatzConjecture.AR
