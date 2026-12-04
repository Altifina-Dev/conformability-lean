import Conformability.SignedRequests

/-! A common missing zero-demand color for the reserved pair in the rigid §6 parity case. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

omit [DecidableEq V] in
theorem common_zero_color {r : ℕ} (f : J.lineGraph.Coloring (Fin r)) (m : Fin r → ℕ)
    (even : ∀ i, Even (m i)) (spread : ∀ i j, m i ≤ m j+2) (smallMean : ∑ i,m i < 2*r)
    (u v : V) (budget : (∑ i,m i)+2*(J.degree u+J.degree v) < 2*r) :
    ∃ i, m i = 0 ∧ i ∈ missingColors J f u ∧ i ∈ missingColors J f v := by
  have minZero : ∃ i, m i=0 := by
    by_contra! h
    have low (i : Fin r) : 2 ≤ m i := by obtain ⟨z,hz⟩ := even i; have := h i; omega
    have enough := sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => low i)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at enough
    omega
  obtain ⟨z,hz⟩ := minZero
  have vals (i : Fin r) : m i=0 ∨ m i=2 := by
    have := spread i z
    obtain ⟨h,hh⟩ := even i
    omega
  let Z := univ.filter (fun i => m i=0)
  have each (i : Fin r) : m i = if m i=0 then 0 else 2 := by rcases vals i with h|h <;> simp [h]
  have sum : (∑ i,m i) + 2*Z.card = 2*r := by
    have total := sum_congr (s₁ := (univ : Finset (Fin r))) rfl (fun i _ => each i)
    simp only [sum_ite, sum_const_zero,zero_add,sum_const,nsmul_eq_mul,Nat.cast_id] at total
    change (∑ i,m i) = (univ.filter (fun i : Fin r => ¬m i=0)).card*2 at total
    have split := card_filter_add_card_filter_not (s := (univ : Finset (Fin r))) (fun i => m i=0)
    simp only [card_univ,Fintype.card_fin] at split
    change Z.card+_=r at split
    omega
  let excluded := (missingColors J f u)ᶜ ∪ (missingColors J f v)ᶜ
  have degree (x : V) : (missingColors J f x)ᶜ.card ≤ J.degree x := by
    rw [card_compl,Fintype.card_fin,card_missingColors]
    omega
  have count : excluded.card ≤ J.degree u+J.degree v := (card_union_le _ _).trans (Nat.add_le_add (degree u) (degree v))
  obtain ⟨i,hi,good⟩ := exists_mem_notMem_of_card_lt_card (show excluded.card < Z.card by omega)
  simp only [excluded,mem_union,mem_compl,not_or,not_not] at good
  exact ⟨i,(mem_filter.mp hi).2,good⟩

end Conformability.SignedRequests
