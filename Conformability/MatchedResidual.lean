import Conformability.LargeMatchings
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] {G : SimpleGraph V}
    {W : C → Finset V} {S : Finset C} {M : C → G.Subgraph}

omit [Fintype C] in
/-- At a vertex, the neighbors lost upon coloring a family of perfect request
matchings correspond exactly to the selected colors requested there. -/
theorem matched_neighbors_exact (matchings : DisjointRequestMatchings G W S M) (v : V) :
    (univ.filter (fun u => s(v,u) ∈ matchedEdges S M)).card =
      (S.filter (fun i => v ∉ W i)).card := by
  classical
  let N (i : C) := univ.filter (fun u => (M i).Adj v u)
  have size (i : C) (hi : i ∈ S) : (N i).card = if v ∉ W i then 1 else 0 := by
    obtain ⟨matching,verts⟩ := matchings.1 i hi
    by_cases h : v ∈ W i
    · have eq : N i = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro u hu
        have hv : v ∈ (M i).verts := (M i).edge_vert ((mem_filter.mp hu).2)
        rw [verts] at hv
        exact hv h
      simp [h,eq]
    · have hv : v ∈ (M i).verts := by simpa [verts] using h
      obtain ⟨u,hu,uniq⟩ := matching hv
      have eq : N i = {u} := by
        ext w
        simp only [N,mem_filter,mem_univ,true_and,mem_singleton]
        exact ⟨uniq w,fun eq => eq ▸ hu⟩
      simp [h,eq]
  have disj : (S : Set C).PairwiseDisjoint N := by
    intro i hi j hj ne
    apply Finset.disjoint_left.mpr
    intro u hui huj
    exact Set.disjoint_left.mp (matchings.2 i hi j hj ne)
      (show s(v,u) ∈ (M i).edgeSet from (mem_filter.mp hui).2)
      (show s(v,u) ∈ (M j).edgeSet from (mem_filter.mp huj).2)
  have eq : univ.filter (fun u => s(v,u) ∈ matchedEdges S M) = S.biUnion N := by
    ext u; simp [matchedEdges,N,Subgraph.mem_edgeSet]
  rw [eq,card_biUnion disj,sum_congr rfl size,card_filter]

/-- Delete the already colored edges and remove their labels from the
available palette. Exact row sizes hold on the residual graph. This applies
to irregular graphs and allows prescribed omissions at individual vertices. -/
theorem matched_residual_rows [DecidableEq C] [DecidableRel G.Adj]
    (matchings : DisjointRequestMatchings G W S M)
    (exactRow : ∀ v, (univ.filter (fun i => v ∉ W i)).card = G.degree v) (v : V) :
    (univ.filter (fun i : ↥Sᶜ => v ∉ W i.val)).card =
      (G.deleteEdges (matchedEdges S M)).degree v := by
  classical
  let B := univ.filter (fun u => s(v,u) ∈ matchedEdges S M)
  let A := univ.filter (fun i => v ∉ W i)
  have cut : B ⊆ G.neighborFinset v := by
    intro u hu
    obtain ⟨i,_,h⟩ := (mem_filter.mp hu).2
    exact (G.mem_neighborFinset _ _).mpr ((M i).adj_sub h)
  have eq : (G.deleteEdges (matchedEdges S M)).neighborFinset v = G.neighborFinset v \ B := by
    ext u
    simp [B,deleteEdges_adj]
  have split : (univ.filter (fun i : ↥Sᶜ => v ∉ W i.val)).card +
      (S.filter (fun i => v ∉ W i)).card = A.card := by
    let T := univ.filter (fun i : ↥Sᶜ => v ∉ W i.val)
    have image : T.image Subtype.val = A \ S := by
      ext i
      simp [T,A]
    have left : T.card = (A \ S).card := (card_image_of_injective T Subtype.val_injective).symm.trans
      (congrArg Finset.card image)
    have right : S.filter (fun i => v ∉ W i) = A ∩ S := by ext i; simp [A,and_comm]
    calc _ = (A \ S).card + (A ∩ S).card := congrArg₂ (· + ·) left (congrArg Finset.card right)
         _ = _ := card_sdiff_add_card_inter ..
  rw [← card_neighborFinset_eq_degree,eq,card_sdiff_of_subset cut,card_neighborFinset_eq_degree]
  have removed : B.card = (S.filter (fun i => v ∉ W i)).card := matched_neighbors_exact matchings v
  have original : A.card = G.degree v := exactRow v
  omega

end Conformability
