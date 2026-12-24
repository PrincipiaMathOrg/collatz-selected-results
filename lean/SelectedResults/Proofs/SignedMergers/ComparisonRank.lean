import Mathlib
import SelectedResults.Proofs.Shared.Collatz
import SelectedResults.Proofs.Shared.Shortcut

/-! Declarations kept from the Principia Collatz ledger:
`Collatz.Ledger.TriplingRevisedRank`
`Collatz.Community.Ledger.TriplingChargedClassRank`
`Collatz.Community.Ledger.TriplingClockTwoNine`
`Collatz.Community.Ledger.TriplingNineStackedThree`
`Collatz.Community.Ledger.TriplingNineStackedThreeRankChange`
`Collatz.Community.Ledger.ThreeOriginalPrices`
`Collatz.Community.Ledger.ThreeExtendedSkipRank`
`Collatz.Community.Ledger.ThreeLow224RankWindow`
`Collatz.Community.Ledger.EvenCoverActualParent`
-/

section
namespace CollatzConjecture

open Function

abbrev TriplingAgreementBelowWith (W : ℕ → ℕ) (P : ℕ → Prop) (b : ℕ) : Prop :=
  ∀ c : ℕ, 0 < c → c % 9 = 1 → W c < W b → (P c ↔ P (9 * c - 1))

end CollatzConjecture
end

section
namespace CollatzConjecture.TriplingChargedClassRank

/-- A number in none of the classes of `bl`. -/
def Free (bl : List (ℕ × ℕ)) (n : ℕ) : Prop := ∀ c ∈ bl, n % c.1 ≠ c.2

instance (bl : List (ℕ × ℕ)) (n : ℕ) : Decidable (Free bl n) := by unfold Free; infer_instance

end CollatzConjecture.TriplingChargedClassRank
end

section
namespace CollatzConjecture.TriplingClockTwoNine
set_option maxRecDepth 10000
set_option maxHeartbeats 0
set_option synthInstance.maxHeartbeats 0

def marks : List (ℕ × ℕ) :=
  [(36,1),(72,55),(144,19),(144,64),(288,100),(288,226),(288,262),(288,136),(576,172),(576,280)]

end CollatzConjecture.TriplingClockTwoNine
end

section
namespace CollatzConjecture.TriplingNineStackedThree
set_option maxHeartbeats 8000000
set_option maxRecDepth 30000

abbrev Free9 := TriplingChargedClassRank.Free TriplingClockTwoNine.marks
/-- Free for the modified rank: Nine-free and not in row 225 (28 mod 288). -/
abbrev Free (n : ℕ) : Prop := Free9 n ∧ n % 288 ≠ 28
def tier (n : ℕ) : ℕ :=
  if n%144=10 then 5 else if n%144=46 then 4 else if n%288=118 then 3 else if n%576=568 then 2 else if n%576=460 then 1 else 0
def weight : ℕ → ℕ
  | 5 => 24583*2308*3073*3641^2
  | 4 => 2308*3073*3641^2
  | 3 => 3073*3641^2
  | 2 => 3641^2
  | 1 => 3641
  | _ => 1

def rank (n : ℕ) : ℕ := if Free n then weight (tier n)*n else weight 5*(152*n)
abbrev Bottom (n : ℕ) := n%288=244 ∨ n%144=91 ∨ n%288=82
private theorem free9_mod (n : ℕ) : Free9 (n%576) ↔ Free9 n := by
  have divs : TriplingClockTwoNine.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide
  constructor
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
private theorem free_mod (n : ℕ) : Free (n%576) ↔ Free n := by
  simp only [Free, free9_mod, Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576)]
private theorem tier_mod (n : ℕ) : tier (n%576)=tier n := by
  simp only [tier,Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576),
    Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576),Nat.mod_mod]

theorem bottom_data (n : ℕ) : Bottom n → Free n ∧ n%9=1 ∧ tier n=0 := by
  have finite : ∀ i : Fin 576, Bottom i.val → Free i.val ∧ i.val%9=1 ∧ tier i.val=0 := by decide +kernel
  simpa only [Bottom, free_mod, tier_mod, Nat.mod_mod_of_dvd n (by decide : 9 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod] using finite ⟨n%576,Nat.mod_lt _ (by decide)⟩

end CollatzConjecture.TriplingNineStackedThree
end

section
namespace CollatzConjecture.TriplingNineStackedThree

open CollatzConjecture.TriplingNineStackedThree (bottom_data)

def weight224 (k : ℕ) : ℕ := if k % 12 = 9 then 128 else 81

/-- At a 314 parent (82+288h), its aligned 224 parent has index (3h). -/
def residueMultiplier (b : ℕ) : ℕ :=
  if b % 288 = 244 then weight224 (b / 288)
  else if b % 144 = 91 then (if (b / 144) % 8 = 5 then 122 else 81)
  else if b % 288 = 82 then 3 * weight224 (3 * (b / 288))
  else 384

def residueRank (b : ℕ) : ℕ := residueMultiplier b * rank b

theorem residueRank_at_bottom {b : ℕ} (hb : Bottom b) :
    residueRank b = residueMultiplier b * b := by
  obtain ⟨fb, _, tb⟩ := bottom_data b hb
  simp [residueRank, rank, fb, tb, weight]

theorem residueRank_314 (h : ℕ) :
    residueRank (82 + 288 * h) = (if h % 4 = 3 then 384 else 243) * (82 + 288 * h) := by
  let b := 82 + 288 * h
  have h224 : b % 288 ≠ 244 := by dsimp [b]; omega
  have h303 : b % 144 ≠ 91 := by dsimp [b]; omega
  have h314 : b % 288 = 82 := by dsimp [b]; omega
  have quotient : b / 288 = h := by dsimp [b]; omega
  change residueRank b = (if h % 4 = 3 then 384 else 243) * b
  rw [residueRank_at_bottom (b := b) (Or.inr (Or.inr h314)), residueMultiplier,
    ite_eq_right h224, ite_eq_right h303, ite_eq_left h314, quotient]
  by_cases phase : h % 4 = 3
  · have marked : 3 * h % 12 = 9 := by omega
    simp [weight224, phase, marked]
  · have unmarked : 3 * h % 12 ≠ 9 := by omega
    simp [weight224, phase, unmarked]

end CollatzConjecture.TriplingNineStackedThree
end

section
namespace CollatzConjecture.ThreeOriginalPrices
open CollatzConjecture.TriplingNineStackedThree

theorem free9_mod576 (n : ℕ) : Free9 (n%576) ↔ Free9 n := by
  have divs : TriplingClockTwoNine.marks.all (fun c => decide (c.1 ∣ 576)) = true := by decide
  constructor
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc
  · intro h c hc
    simpa only [Nat.mod_mod_of_dvd n (of_decide_eq_true (List.all_eq_true.mp divs c hc))] using h c hc

theorem free_mod576 (n : ℕ) : Free (n%576) ↔ Free n := by
  simp only [Free, free9_mod576, Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576)]

theorem free_bottom (n : ℕ) (h : Bottom n) : Free n := by
  have finite : ∀ i : Fin 576, Bottom i.val → Free i.val := by decide +kernel
  rw [← free_mod576]
  apply finite ⟨n % 576, Nat.mod_lt _ (by decide)⟩
  show Bottom (n % 576)
  unfold Bottom at h ⊢
  simp only [Nat.mod_mod_of_dvd n (by decide : 288 ∣ 576), Nat.mod_mod_of_dvd n (by decide : 144 ∣ 576)]
  exact h

theorem tier_bottom (n : ℕ) (h : Bottom n) : tier n = 0 := by
  unfold Bottom at h
  simp only [tier]
  split_ifs <;> omega

theorem rank_bottom (n : ℕ) (h : Bottom n) : rank n = n := by
  simp only [rank, ite_eq_left (free_bottom n h), tier_bottom n h]
  rw [show weight 0 = 1 from rfl, one_mul]

variable {P : ℕ → Prop} (hp : ∀ n, P n ↔ P (shortcutStep n))
include hp

end CollatzConjecture.ThreeOriginalPrices
end

section
namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree ThreeOriginalPrices

def W (b : ℕ) : ℕ :=
  if (¬ Bottom b) ∨
      (b%288=244 ∧ 2^19 ∣ 56+72*(b/288) ∧ ¬2^27 ∣ 56+72*(b/288)) ∨
      (b%144=91 ∧ 2^23 ∣ 3*b-1) ∨
      (b%288=82 ∧ 2^22 ∣ 46+162*(b/288)) then
    2097152 * rank b
  else if b%288=82 ∧ 4 ∣ 46+162*(b/288) ∧ ¬8 ∣ 46+162*(b/288) then
    16384 * rank b
  else residueRank b

end CollatzConjecture.ThreeExtendedSkipRank

namespace CollatzConjecture.ThreeExtendedSkipRank
open TriplingNineStackedThree ThreeOriginalPrices

end CollatzConjecture.ThreeExtendedSkipRank
end

section
set_option maxHeartbeats 200000

namespace CollatzConjecture.ThreeLow224RankWindow
open TriplingNineStackedThree

def W (L b : ℕ) : ℕ :=
  if b % 288 = 244 ∧ 2^39 ∣ 56 + 72 * (b / 288) then
    60831 * b
  else if (b % 144 = 91 ∧ ¬2^23 ∣ 3 * b - 1) ∨
      (b % 288 = 82 ∧ ¬2^22 ∣ 46 + 162 * (b / 288) ∧ (b / 288) % 4 ≠ 3) then
    1000 * ThreeExtendedSkipRank.W b
  else 1000 * L * ThreeExtendedSkipRank.W b

end CollatzConjecture.ThreeLow224RankWindow
end

section
namespace CollatzConjecture.EvenCoverActualParent
open Function TriplingNineStackedThree

abbrev W := ThreeLow224RankWindow.W 1

end CollatzConjecture.EvenCoverActualParent
end
