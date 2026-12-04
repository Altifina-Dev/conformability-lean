import Conformability.BoundaryPaletteCounts
import Conformability.EvenExteriorStars

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {S X : Type*} [Fintype S] [Fintype X]

/-- Every private leaf is a distinct right endpoint. -/
def coreBoundaryRight {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj] {D : ℕ} :
    CoreBoundaryEdge G D → X ⊕ CorePrivateLeaf G D :=
  Sum.elim (fun p => .inl p.val.2) Sum.inr

theorem core_boundary_simple (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj] (D : ℕ) :
    Function.Injective (fun e : CoreBoundaryEdge G D => (coreBoundaryInner e,coreBoundaryRight e)) := by
  rintro (a|a) (b|b) h
  all_goals have snd := congrArg (fun z : S × (X ⊕ CorePrivateLeaf G D) => z.2) h
  · have fst := congrArg (fun z : S × (X ⊕ CorePrivateLeaf G D) => z.1) h
    exact congrArg Sum.inl (Subtype.ext (Prod.ext fst (Sum.inl.inj snd)))
  · cases snd
  · cases snd
  · exact congrArg Sum.inr (Sum.inr.inj snd)

/-- The two physical fiber counts on the right, and the total size of Q. -/
theorem core_boundary_sizes (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj] (D : ℕ)
    (cap : ∀ v, G.degree v ≤ D) :
    Fintype.card (CoreBoundaryEdge G D) = deficiency (shoreGraph G) D ∧
    (∀ x : X, Fintype.card {e : CoreBoundaryEdge G D // coreBoundaryRight e = .inl x} =
      (crossingAtOuter G x).card) ∧
    (∀ p : CorePrivateLeaf G D, Fintype.card {e : CoreBoundaryEdge G D // coreBoundaryRight e = .inr p} = 1) := by
  classical
  refine ⟨?_,?_,?_⟩
  · have total := sum_card_fiberwise_eq_card_filter (univ : Finset (CoreBoundaryEdge G D))
      (univ : Finset S) coreBoundaryInner
    have total' : (∑ s, (univ.filter (fun e : CoreBoundaryEdge G D => coreBoundaryInner e = s)).card) =
        Fintype.card (CoreBoundaryEdge G D) := by simpa using total
    rw [← total']
    exact sum_congr rfl fun s _ => coreBoundary_fiber_card G cap s
  · intro x
    let j : {e : CoreBoundaryEdge G D // coreBoundaryRight e = .inl x} ≃ crossingAtOuter G x := {
      toFun := by
        rintro ⟨a|p,h⟩
        · exact ⟨a,mem_filter.mpr ⟨mem_univ _,Sum.inl.inj h⟩⟩
        · cases h
      invFun := fun a => ⟨.inl a.val,congrArg Sum.inl (mem_filter.mp a.property).2⟩
      left_inv := by rintro ⟨a|p,h⟩; rfl; cases h
      right_inv := fun _ => rfl }
    simpa only [Fintype.card_coe] using Fintype.card_congr j
  · intro p
    have unique (e : CoreBoundaryEdge G D) : coreBoundaryRight e = Sum.inr p ↔ e = Sum.inr p := by
      cases e <;> simp [coreBoundaryRight]
    rw [Fintype.card_subtype]
    simp only [unique,filter_eq',mem_univ,ite_true,card_singleton]

/-- The edge-coloring input for both cases of Corollary 3.10, on the actual
private, cut, and high-to-high edges of the given graph. -/
structure PhysicalBoundaryData (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj] (D : ℕ)
    (A : Finset S) (B : Finset X) (O : Finset (Fin (D+1))) (k : ℕ) where
  boundary : CoreBoundaryEdge G D → Fin (D+1)
  matching : RequestMatching coreBoundaryInner coreBoundaryRight boundary
  parity : ∀ i, (requestClass boundary i).card%2 = 1 ↔ i ∈ O
  uses : ∀ i, (requestClass boundary i).card ≤ k
  inside : (insideCenters (shoreGraph G) A).lineGraph.Coloring (Fin (D+1))
  outside : (insideCenters (exteriorGraph G) B).lineGraph.Coloring (Fin (D+1))
  innerAvoid : ∀ e f, coreBoundaryInner f ∈ e.val → inside e ≠ boundary f
  outerAvoid : ∀ e f x, coreBoundaryRight f = Sum.inl x → x ∈ e.val → outside e ≠ boundary f

end Conformability
