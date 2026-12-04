import Conformability.ShoreEdgeConflicts
import Conformability.ColorSparseAuxiliary
import Conformability.PhysicalBoundaryLists

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private filter_size from Conformability.PhysicalBoundaryLists

private theorem two_fibers {E W : Type*} [Fintype E] (l : E → W) (U : Finset W)
    (d : ℕ) (two : U.card=2) (cap : ∀ v, Fintype.card {e // l e=v} ≤ d) :
    (univ.filter (fun e => l e ∈ U)).card ≤ 2*d := by
  classical
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset E) U l
  have bound : (∑ w ∈ U, (univ.filter (fun e => l e=w)).card) ≤ ∑ _w ∈ U, d := by
    apply sum_le_sum
    intro w _
    have h := cap w
    rw [Fintype.card_subtype] at h
    exact (filter_size _ _ _ _).le.trans h
  simp only [sum_const,nsmul_eq_mul,two] at bound
  exact (filter_size _ _ _ _).le.trans (count.symm.le.trans bound)

theorem two_end_boundary_count {E L R : Type*} [Fintype E] (l : E → L) (r : E → R)
    (a : Finset L ⊕ Finset R) (two : Sum.elim Finset.card Finset.card a=2) (d : ℕ)
    (lm : ∀ v, Fintype.card {e // l e=v} ≤ d) (rm : ∀ v, Fintype.card {e // r e=v} ≤ d) :
    (boundaryHits l r a).card ≤ 2*d := by
  classical
  rcases a with s|s
  · exact (filter_size _ _ _ _).le.trans (two_fibers l s d two lm)
  · exact (filter_size _ _ _ _).le.trans (two_fibers r s d two rm)

theorem inner_two_end_boundary_count {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S⊕X))
    [DecidableRel G.Adj] (D : ℕ) (A : Finset S) (cap : ∀ v, G.degree v ≤ D)
    (limit : ∀ u∈A, ∀ v∈A, (shoreGraph G).Adj u v → (D-(shoreGraph G).degree u)+(D-(shoreGraph G).degree v)<D)
    (t : (insideCenters (shoreGraph G) A).edgeSet) :
    (boundaryHits (@coreBoundaryInner S X _ _ G _ D) coreBoundaryRight (.inl (shoreEdgeEnds _ t))).card < D := by
  classical
  let J := shoreGraph G
  let H := insideCenters J A
  rcases t with ⟨e,he⟩
  induction e using Sym2.ind with
  | h u v =>
    have inside : H.Adj u v := he
    have bound := limit u inside.2.1 v inside.2.2 inside.1
    let row (w : S) := (univ : Finset (CoreBoundaryEdge G D)).filter (fun b => coreBoundaryInner b=w)
    have sub : boundaryHits (@coreBoundaryInner S X _ _ G _ D) coreBoundaryRight
        (.inl (shoreEdgeEnds H ⟨s(u,v),he⟩)) ⊆ row u ∪ row v := by
      intro b hb
      have h := (mem_filter.mp hb).2
      change coreBoundaryInner b ∈ (s(u,v) : Sym2 S).toFinset at h
      rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp h) with hu|hv
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,hu⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hv⟩)
    have size (w) : (row w).card = D-J.degree w := (filter_size _ _ _ _).trans (coreBoundary_fiber_card G cap w)
    have count := (card_le_card sub).trans (card_union_le ..)
    rw [size,size] at count
    exact count.trans_lt bound

end Conformability
