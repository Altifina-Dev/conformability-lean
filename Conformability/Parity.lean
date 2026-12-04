import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Parity and large deficiency, Lemma 2.1 of the 3 December manuscript. -/

open Finset

namespace Conformability

variable {V : Type*} [Fintype V]

/-- Sum of the vertex deficiencies relative to the degree bound `D`. -/
def deficiency (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) : ℕ :=
  ∑ v, (D - G.degree v)

/-- Size of one of the designated color classes, also defined for unused colors. -/
def colorClassSize {D : ℕ} (c : V → Fin (D + 1)) (i : Fin (D + 1)) : ℕ :=
  (univ.filter fun v => c v = i).card

/-- Number of labels whose class size has parity opposite to the graph order. -/
def oppositeParityCount {D : ℕ} (c : V → Fin (D + 1)) : ℕ :=
  (univ.filter fun i => colorClassSize c i % 2 ≠ Fintype.card V % 2).card

theorem sum_colorClassSize {D : ℕ} (c : V → Fin (D + 1)) :
    ∑ i, colorClassSize c i = Fintype.card V := by
  simpa [colorClassSize] using sum_card_fiberwise_eq_card_filter univ univ c

theorem deficiency_add_sum_degrees (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) :
    deficiency G D + ∑ v, G.degree v = Fintype.card V * D := by
  unfold deficiency
  rw [← sum_add_distrib]
  simp [Nat.sub_add_cancel (hD _)]

/-- Lemma 2.1, first assertion. Its parity identity holds for any assignment of labels. -/
theorem oppositeParityCount_mod_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (c : V → Fin (D + 1)) :
    oppositeParityCount c % 2 = deficiency G D % 2 := by
  have hsize (i : Fin (D + 1)) : colorClassSize c i ≤ Fintype.card V :=
    card_le_univ _
  have hcount : oppositeParityCount c =
      ∑ i, ((Fintype.card V - colorClassSize c i) % 2) := by
    rw [oppositeParityCount, card_eq_sum_ones, sum_filter]
    apply sum_congr rfl
    intro i _
    have := hsize i
    split <;> omega
  have hcomplement : ∑ i, (Fintype.card V - colorClassSize c i) =
      D * Fintype.card V := by
    rw [sum_tsub_distrib univ (fun i _ => hsize i), sum_colorClassSize]
    simp [Nat.add_mul]
  have hsum := deficiency_add_sum_degrees G hD
  rw [G.sum_degrees_eq_twice_card_edges, Nat.mul_comm (Fintype.card V)] at hsum
  rw [hcount, ← sum_nat_mod, hcomplement]
  omega

/-- Lemma 2.1, second assertion. Each proper coloring in particular meets the
conformability bound when the deficiency is at least the degree bound. -/
theorem oppositeParityCount_le_deficiency_of_high (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (hh : D ≤ deficiency G D)
    (c : V → Fin (D + 1)) : oppositeParityCount c ≤ deficiency G D := by
  have hparity := oppositeParityCount_mod_two G hD c
  have hcard : oppositeParityCount c ≤ D + 1 := by
    simpa [oppositeParityCount] using
      (card_le_univ (univ.filter fun i => colorClassSize c i % 2 ≠ Fintype.card V % 2))
  omega

end Conformability
