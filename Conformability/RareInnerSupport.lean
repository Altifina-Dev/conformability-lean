import Conformability.PhysicalBoundaryLists
import Conformability.ShoreEdgeConflicts

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}

noncomputable def innerSupport (p : PhysicalBoundaryData G D A B O k) (i : Fin (D+1)) :=
  univ.filter (fun v : S => i ∈ p.ban (.inl v))

theorem support_off_inside (p : PhysicalBoundaryData G D A B O k) (i : Fin (D+1))
    (off : ∀ a, p.inside a ≠ i) : (p.innerSupport i).card ≤ (requestClass p.boundary i).card := by
  classical
  apply (card_le_card ?_).trans (boundary_label_vertices coreBoundaryInner p.boundary i)
  intro v hv
  obtain h|h := mem_union.mp (mem_filter.mp hv).2
  · simpa only [mem_filter,mem_univ,true_and] using h
  · simp only [shoreIncidences,mem_image,mem_filter,mem_univ,true_and] at h
    obtain ⟨e,_,eq⟩ := h
    exact (off e eq).elim

theorem support_one_inside (p : PhysicalBoundaryData G D A B O k) (i : Fin (D+1))
    (blank : ∀ e, p.boundary e ≠ i) (a : (insideCenters (shoreGraph G) A).edgeSet)
    (unique : ∀ t, p.inside t = i → t=a) : (p.innerSupport i).card ≤ 2 := by
  classical
  apply (card_le_card (t := shoreEdgeEnds _ a) ?_).trans (shore_edge_two _ a).le
  intro v hv
  obtain h|h := mem_union.mp (mem_filter.mp hv).2
  · simp only [boundaryIncidences,mem_image] at h
    obtain ⟨e,_,eq⟩ := h
    exact (blank e eq).elim
  · simp only [shoreIncidences,mem_image,mem_filter,mem_univ,true_and] at h
    obtain ⟨e,hit,eq⟩ := h
    have same := unique e eq
    subst e
    exact Sym2.mem_toFinset.mpr hit

/-- If all odd classes are nonempty and already account for all boundary
edges, every other class is empty. -/
theorem blank_at_capacity {E C : Type*} [Fintype E] [Fintype C] (c : E → C) (O : Finset C)
    (odd : ∀ j∈O, (requestClass c j).card%2=1) (cap : O.card=Fintype.card E) (j : C) (outside : j∉O) :
    requestClass c j=∅ := by
  classical
  have count : (∑ i, (requestClass c i).card) = Fintype.card E := by
    simpa [requestClass] using sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset C) c
  have occupied : O.card ≤ ∑ i ∈ O, (requestClass c i).card := by
    calc _ = ∑ _i ∈ O, 1 := by simp
         _ ≤ _ := sum_le_sum (fun i hi => by have := odd i hi; omega)
  have both : (∑ i ∈ insert j O, (requestClass c i).card) ≤ ∑ i, (requestClass c i).card :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
  rw [sum_insert outside,count] at both
  apply card_eq_zero.mp
  omega

end Conformability.PhysicalBoundaryData
