import Conformability.WholeExteriorCompletion
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private degree_instance from Conformability.CommonInnerStars
open private filter_size from Conformability.PhysicalBoundaryLists

variable {V C : Type*} [Fintype V] {G H : SimpleGraph V} {P : V → Finset C}

/-- Removing the edges of a colored spanning subgraph gives exact row
sizes and preserves even request counts. The deleted edges can be
restored after any coloring from the remaining lists. -/
theorem remove_colored_subgraph (le : H ≤ G) (f : ListEdgeColoring H P)
    (rows : ∀ v, (P v).card=G.degree v)
    (even : ∀ c, Even ((univ.filter (fun v => c ∈ P v)).card)) :
    (∀ v, (f.free v).card=(G.deleteEdges H.edgeSet).degree v) ∧
    (∀ c, Even ((univ.filter (fun v => c∈f.free v)).card)) ∧
    (ListEdgeColoring (G.deleteEdges H.edgeSet) f.free → Nonempty (ListEdgeColoring G P)) := by
  classical
  let R := G.deleteEdges H.edgeSet
  have split (v : V) : R.neighborFinset v = G.neighborFinset v \ H.neighborFinset v := by
    ext w; simp [R,mem_neighborFinset]
  have sub (v : V) : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
    (G.mem_neighborFinset v w).mpr (le ((H.mem_neighborFinset v w).mp hw))
  refine ⟨?_,?_,?_⟩
  · intro v
    rw [f.free_card,rows]
    have size := congrArg Finset.card (split v)
    rw [card_sdiff_of_subset (sub v),card_neighborFinset_eq_degree,card_neighborFinset_eq_degree,
      card_neighborFinset_eq_degree] at size
    exact size.symm.trans (degree_instance _ _ _ _)
  · intro c
    let all := univ.filter (fun v => c∈P v)
    let used := univ.filter (fun v => c∈f.used v)
    have inc : used⊆all := fun v hv => mem_filter.mpr ⟨mem_univ _,f.used_subset v (mem_filter.mp hv).2⟩
    have remain : univ.filter (fun v => c∈f.free v) = all \ used := by
      ext v; simp [ListEdgeColoring.free,all,used]
    rw [remain,card_sdiff_of_subset inc]
    have a : Even all.card := even c
    have b : Even used.card := f.even_used c
    rw [Nat.even_iff] at a b ⊢
    omega
  · intro r
    obtain ⟨g,_⟩ := f.join_fresh r
    have same : H ⊔ G.deleteEdges H.edgeSet = G := by
      ext x y
      constructor
      · rintro (hit|other)
        · exact le hit
        · exact (deleteEdges_adj.mp other).1
      · intro adj
        by_cases hit : H.Adj x y
        · exact .inl hit
        · exact .inr (deleteEdges_adj.mpr ⟨adj,hit⟩)
    exact (congrArg (fun J => Nonempty (ListEdgeColoring J P)) same).mp ⟨g⟩

end Conformability
