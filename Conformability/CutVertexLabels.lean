import Conformability.PhysicalShoreDegrees
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Gluing ordinary vertex labels and the labels already fixed at centers or a reserved pair. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V I J : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)

/-- Joining the two ordinary shores with the fixed vertices preserves all
prescribed labels. Between the two ordinary shores the two palettes are disjoint. -/
theorem glue_cut_vertex_labels (A Q : Finset V)
    (fixed : (onShore G Q).Coloring (I ⊕ J))
    (left : (onShore G (Aᶜ \ Q)).Coloring I) (right : (onShore G (A \ Q)).Coloring J)
    (avoidLeft : ∀ (u : Q) (v : (Aᶜ \ Q : Finset V)), G.Adj u.val v.val → Sum.inl (left v) ≠ fixed u)
    (avoidRight : ∀ (u : Q) (v : (A \ Q : Finset V)), G.Adj u.val v.val → Sum.inr (right v) ≠ fixed u) :
    ∃ c : G.Coloring (I ⊕ J), (∀ u : Q, c u.val=fixed u) ∧
      (∀ v : (Aᶜ \ Q : Finset V), c v.val=Sum.inl (left v)) ∧ ∀ v : (A \ Q : Finset V), c v.val=Sum.inr (right v) := by
  let f (v : V) : I ⊕ J := if inQ : v ∈ Q then fixed ⟨v,inQ⟩ else if inA : v ∈ A then
    Sum.inr (right ⟨v,mem_sdiff.mpr ⟨inA,inQ⟩⟩) else
    Sum.inl (left ⟨v,mem_sdiff.mpr ⟨mem_compl.mpr inA,inQ⟩⟩)
  have fQ (x : Q) : f x.val=fixed x := by simp [f,x.property]
  have fL (x : (Aᶜ \ Q : Finset V)) : f x.val=Sum.inl (left x) := by
    have h := mem_sdiff.mp x.property
    simp [f,h.2,mem_compl.mp h.1]
  have fR (x : (A \ Q : Finset V)) : f x.val=Sum.inr (right x) := by
    have h := mem_sdiff.mp x.property
    simp [f,h.2,h.1]
  have side (v : V) : v ∈ Q ∨ v ∈ Aᶜ \ Q ∨ v ∈ A \ Q := by
    by_cases q : v ∈ Q
    · exact Or.inl q
    · by_cases s : v ∈ A
      · exact Or.inr (Or.inr (mem_sdiff.mpr ⟨s,q⟩))
      · exact Or.inr (Or.inl (mem_sdiff.mpr ⟨mem_compl.mpr s,q⟩))
  have ok {x y : V} (edge : G.Adj x y) : f x ≠ f y := by
    rcases side x with xq|xl|xr <;> rcases side y with yq|yl|yr
    · rw [fQ ⟨x,xq⟩,fQ ⟨y,yq⟩]
      exact fixed.valid (show (onShore G Q).Adj ⟨x,xq⟩ ⟨y,yq⟩ from edge)
    · rw [fQ ⟨x,xq⟩,fL ⟨y,yl⟩]
      exact (avoidLeft _ _ edge).symm
    · rw [fQ ⟨x,xq⟩,fR ⟨y,yr⟩]
      exact (avoidRight _ _ edge).symm
    · rw [fL ⟨x,xl⟩,fQ ⟨y,yq⟩]
      exact avoidLeft _ _ edge.symm
    · rw [fL ⟨x,xl⟩,fL ⟨y,yl⟩]
      exact fun eq => left.valid (show (onShore G _).Adj ⟨x,xl⟩ ⟨y,yl⟩ from edge) (Sum.inl.inj eq)
    · rw [fL ⟨x,xl⟩,fR ⟨y,yr⟩]
      exact Sum.inl_ne_inr
    · rw [fR ⟨x,xr⟩,fQ ⟨y,yq⟩]
      exact avoidRight _ _ edge.symm
    · rw [fR ⟨x,xr⟩,fL ⟨y,yl⟩]
      exact Sum.inr_ne_inl
    · rw [fR ⟨x,xr⟩,fR ⟨y,yr⟩]
      exact fun eq => right.valid (show (onShore G _).Adj ⟨x,xr⟩ ⟨y,yr⟩ from edge) (Sum.inr.inj eq)
  exact ⟨Coloring.mk f ok,fQ,fL,fR⟩

end Conformability.BipartiteAuxiliary
