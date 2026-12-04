import Conformability.Statements

/-! The crossing independent pair in the rigid, even-component case of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At odd shores of an even-order conformable regular graph, a common vertex
color occurs on both shores. The two vertices form the required independent pair. -/
theorem crossing_independent_pair (D : ℕ) (regular : G.IsRegularOfDegree D)
    (even : Even (Fintype.card V)) (conform : Conformable G D) (A : Finset V) (odd : Odd A.card) :
    ∃ x ∈ A, ∃ y ∉ A, ¬G.Adj x y := by
  obtain ⟨c,hc⟩ := conform
  have zero : deficiency G D = 0 := by
    unfold deficiency
    exact sum_eq_zero fun v _ => Nat.sub_eq_zero_of_le (regular v).ge
  rw [zero] at hc
  have parity (i : Fin (D+1)) : (colorClassSize c i)%2 = 0 := by
    by_contra h
    have mem : i ∈ univ.filter (fun j => colorClassSize c j%2 ≠ Fintype.card V%2) :=
      mem_filter.mpr ⟨mem_univ _,by rwa [Nat.even_iff.mp even]⟩
    exact (Nat.not_lt_of_ge hc) (card_pos.mpr ⟨i,mem⟩)
  by_contra! all
  let size (i : Fin (D+1)) := (A.filter fun x => c x=i).card
  have total : ∑ i,size i = A.card := by
    simpa [size] using sum_card_fiberwise_eq_card_filter A univ (fun v => c v)
  have every (i : Fin (D+1)) : Even (size i) := by
    by_cases nonempty : (A.filter (fun x => c x=i)).Nonempty
    · obtain ⟨x,hx⟩ := nonempty
      have allIn : univ.filter (fun v => c v=i) ⊆ A := by
        intro v hv
        by_contra no
        have eq := (mem_filter.mp hx).2.trans (mem_filter.mp hv).2.symm
        exact c.valid (all x (mem_filter.mp hx).1 v no) eq
      have same : A.filter (fun v => c v=i) = univ.filter (fun v => c v=i) := by
        ext v
        simp only [mem_filter,mem_univ,true_and]
        exact ⟨And.right,fun eq => ⟨allIn (mem_filter.mpr ⟨mem_univ _,eq⟩),eq⟩⟩
      apply Nat.even_iff.mpr
      simpa [size,same,colorClassSize] using parity i
    · have eq := not_nonempty_iff_eq_empty.mp nonempty
      simp [size,eq]
  have sumEven : Even (∑ i,size i) := by
    choose half eq using every
    exact ⟨∑ i,half i,by simp_rw [eq,sum_add_distrib]⟩
  rw [total] at sumEven
  exact (Nat.not_even_iff_odd.mpr odd) sumEven

end Conformability.BipartiteAuxiliary
