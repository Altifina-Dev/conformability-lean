import Conformability.PhysicalBoundaryData

/-! Threshold counts for the two high vertex sets at a selected core. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

private theorem threshold_sum {V : Type*} [Fintype V] (f : V → ℕ) (t : ℕ) :
    (univ.filter (fun v => t ≤ f v)).card*t ≤ ∑ v, f v := by
  let Z := univ.filter (fun v => t ≤ f v)
  calc Z.card*t = ∑ _v ∈ Z, t := by simp
       _ ≤ ∑ v ∈ Z, f v := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
       _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)

/-- Choose both sets of marked vertices using their actual inner deficiencies
and exterior cut degrees. Their total size is bounded by the incidence count. -/
theorem marked_boundary_thresholds {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D t : ℕ) (cap : ∀ v, G.degree v ≤ D) :
    ∃ (A : Finset S) (B : Finset X),
      (∀ s ∈ A, t ≤ D-(shoreGraph G).degree s) ∧ (∀ s ∉ A, D-(shoreGraph G).degree s ≤ t) ∧
      (∀ x ∈ B, t ≤ (crossingAtOuter G x).card) ∧ (∀ x ∉ B, (crossingAtOuter G x).card ≤ t) ∧
      (A.card+B.card)*t ≤ 2*deficiency (shoreGraph G) D := by
  classical
  let A := univ.filter fun s => t ≤ D-(shoreGraph G).degree s
  let B := univ.filter fun x => t ≤ (crossingAtOuter G x).card
  have inside : A.card*t ≤ deficiency (shoreGraph G) D := threshold_sum _ _
  have outside : B.card*t ≤ Fintype.card (CrossingAt G) := by
    rw [← sum_crossingAtOuter_card]
    exact threshold_sum _ _
  have cut := Fintype.card_le_of_injective (Sum.inl : CrossingAt G → CoreBoundaryEdge G D) Sum.inl_injective
  change Fintype.card (CrossingAt G) ≤ Fintype.card (CoreBoundaryEdge G D) at cut
  rw [(core_boundary_sizes G D cap).1] at cut
  refine ⟨A,B,fun _ h => (mem_filter.mp h).2,?_,fun _ h => (mem_filter.mp h).2,?_,?_⟩
  · intro s hs
    exact le_of_not_ge (fun h => hs (mem_filter.mpr ⟨mem_univ _,h⟩))
  · intro x hx
    exact le_of_not_ge (fun h => hx (mem_filter.mpr ⟨mem_univ _,h⟩))
  · rw [Nat.add_mul]
    omega

end Conformability
