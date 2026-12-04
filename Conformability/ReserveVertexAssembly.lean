import Conformability.CutVertexLabels

/-! Gluing all three kinds of original vertex labels in the almost bipartite case. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V I J : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

theorem glue_reserved_labels (A U Z : Finset V) (reserved : I ⊕ J) (owners : U ↪ (I ⊕ J))
    (dis : Disjoint Z U) (independent : ∀ x ∈ Z, ∀ y ∈ Z, ¬G.Adj x y)
    (away : ∀ u ∈ U, ∀ x ∈ Z, ¬G.Adj u x)
    (left : (onShore G (Aᶜ \ (U ∪ Z))).Coloring I) (right : (onShore G (A \ (U ∪ Z))).Coloring J)
    (avoidLeft : ∀ (u : U) (v : (Aᶜ \ (U ∪ Z) : Finset V)), G.Adj u.val v.val → Sum.inl (left v) ≠ owners u)
    (avoidRight : ∀ (u : U) (v : (A \ (U ∪ Z) : Finset V)), G.Adj u.val v.val → Sum.inr (right v) ≠ owners u)
    (offLeft : Z.Nonempty → ∀ v, Sum.inl (left v) ≠ reserved)
    (offRight : Z.Nonempty → ∀ v, Sum.inr (right v) ≠ reserved) :
    ∃ c : G.Coloring (I ⊕ J), (∀ u : U, c u.val=owners u) ∧ (∀ x ∈ Z,c x=reserved) ∧
      (∀ v : (Aᶜ \ (U ∪ Z) : Finset V), c v.val=Sum.inl (left v)) ∧
      ∀ v : (A \ (U ∪ Z) : Finset V), c v.val=Sum.inr (right v) := by
  let Q := U ∪ Z
  let f (x : Q) := if h : x.val ∈ U then owners ⟨x.val,h⟩ else reserved
  have old {x : Q} (hx : x.val ∈ U) : f x = owners ⟨x.val,hx⟩ := dite_eq_left hx
  have kept {x : Q} (hx : x.val ∉ U) : f x=reserved := dite_eq_right hx
  have orig (x : Q) (hx : x.val ∉ U) : x.val ∈ Z := (mem_union.mp x.property).resolve_left hx
  let fixed : (onShore G Q).Coloring (I ⊕ J) := Coloring.mk f (by
    intro x y adj
    have e : G.Adj x.val y.val := adj
    by_cases xl : x.val ∈ U <;> by_cases yl : y.val ∈ U
    · rw [old xl,old yl]
      exact fun eq => e.ne (congrArg (fun p : U => p.val) (owners.injective eq))
    · exact (away _ xl _ (orig y yl) e).elim
    · exact (away _ yl _ (orig x xl) e.symm).elim
    · exact (independent _ (orig x xl) _ (orig y yl) e).elim)
  obtain ⟨c,cQ,cL,cR⟩ := glue_cut_vertex_labels G A Q fixed left right (by
    intro x v edge
    change Sum.inl (left v) ≠ f x
    by_cases h : x.val ∈ U
    · rw [old h]
      exact avoidLeft ⟨x.val,h⟩ v edge
    · rw [kept h]
      exact offLeft ⟨x.val,orig x h⟩ v) (by
    intro x v edge
    change Sum.inr (right v) ≠ f x
    by_cases h : x.val ∈ U
    · rw [old h]
      exact avoidRight ⟨x.val,h⟩ v edge
    · rw [kept h]
      exact offRight ⟨x.val,orig x h⟩ v)
  refine ⟨c,?_,?_,cL,cR⟩
  · intro u
    exact (cQ ⟨u.val,mem_union_left _ u.property⟩).trans (old u.property)
  · intro x hx
    exact (cQ ⟨x,mem_union_right _ hx⟩).trans (kept (fun hu => Finset.disjoint_left.mp dis hx hu))

end Conformability.BipartiteAuxiliary
