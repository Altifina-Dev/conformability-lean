import Conformability.Padding
import Conformability.Components

/-! Padding the hypotheses of Theorem 2.6 to order 2D−1. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableEq W] in
private theorem old_neighbors (x : V) :
    ((withIsolates G W).neighborFinset (.inl x)) =
      (G.neighborFinset x).map Function.Embedding.inl := by
  ext y
  rw [(withIsolates G W).mem_neighborFinset]
  cases y with
  | inl v => simp [withIsolates]
  | inr w => simp [withIsolates]

theorem cut_with_isolates (A : Finset V) :
    edgeCutSize (withIsolates G W) (A.map Function.Embedding.inl) = edgeCutSize G A := by
  unfold edgeCutSize
  rw [sum_map]
  apply sum_congr rfl
  intro v _
  change (((withIsolates G W).neighborFinset (.inl v)) \ A.map Function.Embedding.inl).card=_
  rw [old_neighbors,← map_sdiff,card_map]

omit [DecidableEq V] [DecidableEq W] in
theorem degree_bound_with_isolates (D : ℕ) (cap : ∀ v,G.degree v ≤ D) :
    ∀ x,(withIsolates G W).degree x ≤ D := by
  rintro (v|w)
  · rw [← card_neighborFinset_eq_degree,old_neighbors,card_map,card_neighborFinset_eq_degree]
    exact cap v
  · have eq : (withIsolates G W).neighborFinset (Sum.inr w)=∅ := by
      ext y
      rw [(withIsolates G W).mem_neighborFinset]
      cases y <;> simp [withIsolates]
    rw [← card_neighborFinset_eq_degree,eq,card_empty]
    omega

private theorem image_component_mem {X Y : Type*} {H : SimpleGraph X} {J : SimpleGraph Y}
    (f : H →g J) (C : H.ConnectedComponent) (x : C) : f x.val ∈ (C.map f).supp :=
  congrArg (fun T : H.ConnectedComponent => T.map f) (show H.connectedComponentMk x.val=C from x.property)

omit [DecidableRel G.Adj] in
/-- Every regular component of positive degree consists of original vertices.
Retraction onto the original graph then identifies its component there. -/
theorem even_regular_with_isolates [Nonempty V] (D : ℕ) (pos : 0<D)
    (conform : ∀ C : G.ConnectedComponent, Even (Fintype.card C) →
      C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D)
    (K : (withIsolates G W).ConnectedComponent) (even : Even (Fintype.card K))
    (regular : K.toSimpleGraph.IsRegularOfDegree D) : Conformable K.toSimpleGraph D := by
  let H := withIsolates G W
  let old : V := Classical.choice ‹Nonempty V›
  let proj : H →g G := ⟨Sum.elim id (fun _ => old),by
    rintro (x|x) (y|y) a <;> first | exact a | exact False.elim a⟩
  let inc : G →g H := ⟨Sum.inl,fun a => a⟩
  have back (x : K) : inc (proj x.val)=x.val := by
    cases e : x.val with
    | inl v => rfl
    | inr w =>
      have no : K.toSimpleGraph.neighborFinset x=∅ := by
        ext y
        simp only [notMem_empty,iff_false,K.toSimpleGraph.mem_neighborFinset]
        intro a
        change H.Adj x.val y.val at a
        rw [e] at a
        cases y.val <;> exact a
      have s := regular x
      rw [← K.toSimpleGraph.card_neighborFinset_eq_degree,no,card_empty] at s
      omega
  let C := K.map proj
  have mapBack : C.map inc=K := by
    obtain ⟨x⟩ := K.connected_toSimpleGraph.nonempty
    have xk : H.connectedComponentMk x.val=K := x.property
    change (K.map proj).map inc=K
    conv_lhs => rw [← xk,ConnectedComponent.map_mk,ConnectedComponent.map_mk,back]
    exact xk
  let f (x : K) : C := ⟨proj x.val,image_component_mem proj K x⟩
  let g (x : C) : K := ⟨inc x.val,mapBack ▸ image_component_mem inc C x⟩
  let e : K.toSimpleGraph ≃g C.toSimpleGraph :=
    { toEquiv := ⟨f,g,fun x => Subtype.ext (back x),fun _ => rfl⟩
      map_rel_iff' := by
        intro x y
        change G.Adj (proj x.val) (proj y.val) ↔ H.Adj x.val y.val
        refine ⟨fun h => ?_,fun h => proj.map_rel h⟩
        have a := inc.map_rel h
        rwa [back x,back y] at a }
  apply conformable_of_iso e
  apply conform C ((Fintype.card_congr e.toEquiv) ▸ even)
  intro x
  have s := e.degree_eq (e.symm x)
  simpa using s.trans (regular (e.symm x))

end Conformability.BipartiteAuxiliary
