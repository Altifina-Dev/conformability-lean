import Conformability.UpperTransfer

/-! The global loss for the upper assignment in §6, including a unique charged center. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj]

omit [DecidableEq V] in
/-- Orient the exceptional crossing edges away from a vertex of largest missing degree.
The nonzero charges then have a different exceptional vertex of at least their missing degree. -/
theorem protects_largest (U : Finset V) (ne : U.Nonempty) :
    ∃ z ∈ U, ∀ (assigned : V → ℕ), assigned z = 0 →
      ∀ u ∈ U, 0 < assigned u → ∃ v ∈ U, v ≠ u ∧ M.degree u ≤ M.degree v := by
  obtain ⟨z,hz,maximal⟩ := exists_max_image U (fun v => M.degree v) ne
  refine ⟨z,hz,?_⟩
  intro assigned protect u hu pos
  exact ⟨z,hz,by rintro rfl; omega,maximal u hu⟩

/-- All cases of the manuscript's transfer-loss argument. When at least two
centers move edges, sum missing incidences. With a single charged center, either
its own crossing assignment is empty or the two largest missing degrees count
at most one missing edge twice. -/
theorem total_transfer_loss (U T : Finset V) (sub : T ⊆ U) (r : ℤ)
    (margin : 6*(U.card : ℤ)+1 < r) (enough : r ≤ M.edgeFinset.card)
    (assigned : V → ℕ) (bound : ∀ u ∈ T, assigned u ≤ U.card)
    (protect : ∀ u ∈ T, 0 < assigned u → ∃ v ∈ U, v ≠ u ∧ M.degree u ≤ M.degree v)
    (loss : V → ℤ)
    (localLoss : ∀ u ∈ T, loss u ≤ (M.degree u:ℤ)-r+2*assigned u) :
    (∑ u ∈ T, loss u) ≤ M.edgeFinset.card - r := by
  by_cases many : 2 ≤ T.card
  · apply loss_of_many_centers M T U sub many r (by omega) loss
    intro u hu
    have := bound u hu
    have := localLoss u hu
    omega
  by_cases nonemp : T.Nonempty
  · have one : T.card = 1 := by have := card_pos.mpr nonemp; omega
    obtain ⟨u,rfl⟩ := card_eq_one.mp one
    rw [sum_singleton]
    have charged := localLoss u (mem_singleton_self u)
    by_cases zero : assigned u = 0
    · have h := card_le_card (M.incidenceFinset_subset u)
      rw [M.card_incidenceFinset_eq_degree] at h
      omega
    · obtain ⟨v,_,different,higher⟩ := protect u (mem_singleton_self u) (by omega)
      have pair := pair_missing_incidence_bound M different.symm
      have := bound u (mem_singleton_self u)
      omega
  · rw [not_nonempty_iff_eq_empty.mp nonemp,sum_empty]
    omega

end Conformability.ExceptionalEdges
