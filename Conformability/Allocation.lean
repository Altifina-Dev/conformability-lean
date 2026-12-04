import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card

/-! Signed weights of the independent edge choices in §6, Step 3. -/

namespace Conformability.SignedAllocation

open Finset

/-- Free edges at a single exceptional vertex, classified by their ordinary endpoint. -/
structure Star (E : Type*) where
  neg : Finset E
  zero : Finset E
  pos : Finset E
  neg_zero : Disjoint neg zero
  neg_pos : Disjoint neg pos
  zero_pos : Disjoint zero pos
  quota : ℕ
  room : quota ≤ neg.card + zero.card + pos.card
  hasZero : 0 < zero.card

variable {E : Type*}

def Star.lower (s : Star E) : ℤ :=
  max (-(s.quota : ℤ)) (max (-(s.neg.card : ℤ))
    ((s.quota : ℤ) - 2 * s.neg.card - s.zero.card))

def Star.upper (s : Star E) : ℤ :=
  min (s.quota : ℤ) (min (s.pos.card : ℤ)
    (2 * (s.pos.card : ℤ) + s.zero.card - s.quota))

/-- Actual selected edge sets, with exactly the residual quota at the center. -/
def Star.realizes (s : Star E) (w : ℤ) : Prop :=
  ∃ N ⊆ s.neg, ∃ Z ⊆ s.zero, ∃ P ⊆ s.pos,
    N.card + Z.card + P.card = s.quota ∧ w = (P.card : ℤ) - N.card

/-- The free zero edge removes the parity obstruction in the choice at one star. -/
theorem Star.realizes_iff (s : Star E) (w : ℤ) :
    s.realizes w ↔ s.lower ≤ w ∧ w ≤ s.upper := by
  classical
  simp only [Star.lower, Star.upper, max_le_iff, le_min_iff]
  constructor
  · rintro ⟨N, hN, Z, hZ, P, hP, hquota, rfl⟩
    have := card_le_card hN
    have := card_le_card hZ
    have := card_le_card hP
    omega
  · intro h
    let m : ℤ := max 0 (max (-w) (((s.quota : ℤ) - w - s.zero.card + 1) / 2))
    have hroom := s.room
    have hz := s.hasZero
    have hm : 0 ≤ m ∧ m ≤ s.neg.card ∧ 0 ≤ m + w ∧ m + w ≤ s.pos.card ∧
        0 ≤ (s.quota : ℤ) - 2*m - w ∧ (s.quota : ℤ) - 2*m - w ≤ s.zero.card := by
      dsimp [m]
      omega
    obtain ⟨N, hN, n⟩ := exists_subset_card_eq (s := s.neg)
      (show m.toNat ≤ s.neg.card by omega)
    obtain ⟨Z, hZ, z⟩ := exists_subset_card_eq (s := s.zero)
      (show ((s.quota : ℤ) - 2*m - w).toNat ≤ s.zero.card by omega)
    obtain ⟨P, hP, p⟩ := exists_subset_card_eq (s := s.pos)
      (show (m + w).toNat ≤ s.pos.card by omega)
    exact ⟨N, hN, Z, hZ, P, hP, by omega, by omega⟩

theorem Star.lower_le_upper (s : Star E) : s.lower ≤ s.upper := by
  have := s.room
  have := s.hasZero
  unfold Star.lower Star.upper
  omega

theorem Star.lower_lt_upper (s : Star E) (hk : 0 < s.quota)
    (hfree : s.quota < s.neg.card + s.zero.card + s.pos.card)
    (hneighbor : 0 < s.neg.card + s.pos.card) : s.lower < s.upper := by
  have := s.hasZero
  unfold Star.lower Star.upper
  omega

/-- Each selected edge of one sign contributes one unit of that sign. -/
def freeUnit (N P : Finset E) (w : ℤ) : Prop :=
  ∃ n ⊆ N, ∃ p ⊆ P, w = (p.card : ℤ) - n.card

theorem freeUnit_iff (N P : Finset E) (w : ℤ) :
    freeUnit N P w ↔ -(N.card : ℤ) ≤ w ∧ w ≤ P.card := by
  constructor
  · rintro ⟨n, hn, p, hp, rfl⟩
    have := card_le_card hn
    have := card_le_card hp
    omega
  · intro h
    obtain ⟨n, hn, ns⟩ := exists_subset_card_eq (s := N) (show (-w).toNat ≤ N.card by omega)
    obtain ⟨p, hp, ps⟩ := exists_subset_card_eq (s := P) (show w.toNat ≤ P.card by omega)
    exact ⟨n, hn, p, hp, by omega⟩

/-- The unit contributions come from the stars and the ordinary private edges. -/
def unitChoices (N P : Finset E) : List (Star E) → ℤ → Prop
  | [], w => freeUnit N P w
  | s :: t, w => ∃ a b, s.realizes a ∧ unitChoices N P t b ∧ w = a + b

def lower (N : Finset E) : List (Star E) → ℤ
  | [] => -(N.card : ℤ)
  | s :: t => s.lower + lower N t

def upper (P : Finset E) : List (Star E) → ℤ
  | [] => P.card
  | s :: t => s.upper + upper P t

theorem lower_le_upper (N P : Finset E) (stars : List (Star E)) :
    lower N stars ≤ upper P stars := by
  induction stars with
  | nil => simp [lower, upper]
  | cons s t ih => exact add_le_add s.lower_le_upper ih

theorem unitChoices_iff (N P : Finset E) (stars : List (Star E)) (w : ℤ) :
    unitChoices N P stars w ↔ lower N stars ≤ w ∧ w ≤ upper P stars := by
  induction stars generalizing w with
  | nil => exact freeUnit_iff N P w
  | cons s t ih =>
    simp only [unitChoices, lower, upper, Star.realizes_iff, ih]
    have := s.lower_le_upper
    have := lower_le_upper N P t
    constructor
    · rintro ⟨a, b, ha, hb, rfl⟩
      omega
    · intro hw
      let a := max s.lower (w - upper P t)
      refine ⟨a, w - a, ?_, ?_, by omega⟩ <;> dsimp [a] <;> omega

theorem unit_width_of_private (N P : Finset E) (stars : List (Star E))
    (h : 0 < N.card + P.card) : lower N stars < upper P stars := by
  induction stars with
  | nil => simp only [lower, upper]; omega
  | cons s t ih => exact add_lt_add_of_le_of_lt s.lower_le_upper ih

theorem unit_width_of_star (N P : Finset E) (stars : List (Star E)) {s : Star E}
    (hs : s ∈ stars) (hquota : 0 < s.quota)
    (hfree : s.quota < s.neg.card + s.zero.card + s.pos.card)
    (hneighbor : 0 < s.neg.card + s.pos.card) : lower N stars < upper P stars := by
  induction stars with
  | nil => simp at hs
  | cons a t ih =>
    rcases List.mem_cons.mp hs with rfl | hs
    · exact add_lt_add_of_lt_of_le (s.lower_lt_upper hquota hfree hneighbor) (lower_le_upper N P t)
    · exact add_lt_add_of_le_of_lt a.lower_le_upper (ih hs)

/-- With no ordinary neighbor and no ordinary private edge, all unit contributions vanish. -/
theorem no_unit_weights (N P : Finset E) (stars : List (Star E)) (hn : N = ∅) (hp : P = ∅)
    (h : ∀ s ∈ stars, s.neg = ∅ ∧ s.pos = ∅) :
    lower N stars = 0 ∧ upper P stars = 0 := by
  induction stars with
  | nil => simp [lower, upper, hn, hp]
  | cons s t ih =>
    have hs := h s (by simp)
    have ht := ih (fun a ha => h a (by simp [ha]))
    have room := s.room
    simp only [hs.1, hs.2, card_empty, zero_add, add_zero] at room
    simp only [lower, upper, Star.lower, Star.upper, hs.1, hs.2, card_empty,
      ht.1, ht.2, add_zero]
    omega

/-- Select the ordinary internal edges independently; each has signed weight two or minus two. -/
def realizes (stars : List (Star E)) (privNeg privPos intNeg intPos : Finset E) (w : ℤ) : Prop :=
  ∃ x y, unitChoices privNeg privPos stars x ∧ freeUnit intNeg intPos y ∧ w = x + 2*y

/-- Exact feasible weights. The only possible gaps occur when the unit-weight range
has width zero, in which case every other integer is attained. -/
theorem realizes_iff (stars : List (Star E)) (privNeg privPos intNeg intPos : Finset E) (w : ℤ) :
    realizes stars privNeg privPos intNeg intPos w ↔
      lower privNeg stars - 2*intNeg.card ≤ w ∧ w ≤ upper privPos stars + 2*intPos.card ∧
      (lower privNeg stars < upper privPos stars ∨ (w - lower privNeg stars) % 2 = 0) := by
  simp only [realizes, unitChoices_iff, freeUnit_iff]
  have hl := lower_le_upper privNeg privPos stars
  constructor
  · rintro ⟨x, y, hx, hy, rfl⟩
    omega
  · intro h
    let y := max (-(intNeg.card : ℤ)) ((w - upper privPos stars + 1)/2)
    refine ⟨w - 2*y, y, ?_, ?_, by omega⟩ <;> dsimp [y] <;> omega

/-- The exceptional-free parity case of §6 has exactly the even weights from
`-2 e(B₀)` to `2 e(A₀)`, independently of the residual quotas on the stars. -/
theorem parity_weights (stars : List (Star E)) (intNeg intPos : Finset E)
    (h : ∀ s ∈ stars, s.neg = ∅ ∧ s.pos = ∅) (w : ℤ) :
    realizes stars ∅ ∅ intNeg intPos w ↔
      -2*(intNeg.card : ℤ) ≤ w ∧ w ≤ 2*(intPos.card : ℤ) ∧ w % 2 = 0 := by
  obtain ⟨hn, hp⟩ := no_unit_weights (∅ : Finset E) ∅ stars rfl rfl h
  rw [realizes_iff, hn, hp]
  omega

end Conformability.SignedAllocation
