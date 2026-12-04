import Conformability.Statements

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph

variable {V C : Type*} (G H R : SimpleGraph V)

/-- Glue two edge colorings to actual host edges. The compatibility hypotheses only
involve incidence at original vertices, so an auxiliary graph may have additional leaves. -/
theorem glue_two_graphs (cover : ∀ e ∈ G.edgeSet, e ∈ H.edgeSet ∨ e ∈ R.edgeSet)
    (vc : G.Coloring C) (f : H.lineGraph.Coloring C) (g : R.lineGraph.Coloring C)
    (old : ∀ (e : H.edgeSet) v, v ∈ e.val → vc v ≠ f e)
    (new : ∀ (e : R.edgeSet) v, v ∈ e.val → vc v ≠ g e)
    (mixed : ∀ (e : H.edgeSet) (b : R.edgeSet) v, v ∈ e.val → v ∈ b.val → f e ≠ g b) :
    ∃ c : G.lineGraph.Coloring C, ∀ e v, v ∈ e.val → vc v ≠ c e := by
  classical
  let oldEdge (e : G.edgeSet) (h : e.val ∈ H.edgeSet) : H.edgeSet := ⟨e.val,h⟩
  let newEdge (e : G.edgeSet) (h : e.val ∉ H.edgeSet) : R.edgeSet :=
    ⟨e.val,(cover _ e.property).resolve_left h⟩
  let color (e : G.edgeSet) := if h : e.val ∈ H.edgeSet then f (oldEdge e h) else g (newEdge e h)
  let c : G.lineGraph.Coloring C := Coloring.mk color (by
    intro e b adj eq
    obtain ⟨ne,v,hv,hw⟩ := lineGraph_adj_iff_exists.mp adj
    by_cases h : e.val ∈ H.edgeSet <;> by_cases q : b.val ∈ H.edgeSet <;> simp only [color,h,q,↓reduceDIte] at eq
    · exact f.valid (lineGraph_adj_iff_exists.mpr
        ⟨(fun a => ne (Subtype.ext (congrArg (fun z : H.edgeSet => z.val) a))),v,hv,hw⟩) eq
    · exact mixed _ _ v hv hw eq
    · exact mixed _ _ v hw hv eq.symm
    · exact g.valid (lineGraph_adj_iff_exists.mpr
        ⟨(fun a => ne (Subtype.ext (congrArg (fun z : R.edgeSet => z.val) a))),v,hv,hw⟩) eq)
  refine ⟨c,?_⟩
  intro e v hv
  change vc v ≠ color e
  by_cases h : e.val ∈ H.edgeSet
  · simpa only [color,h,↓reduceDIte] using old (oldEdge e h) v hv
  · simpa only [color,h,↓reduceDIte] using new (newEdge e h) v hv

/-- A finite color type with exactly q labels yields a total q-coloring. -/
theorem total_on_color_type (q : ℕ) [Fintype C] (size : Fintype.card C = q)
    (v : G.Coloring C) (e : G.lineGraph.Coloring C)
    (ok : ∀ b x, x ∈ b.val → v x ≠ e b) : Nonempty (TotalColoring G q) := by
  let eq := (Fintype.equivFin C).trans (finCongr size)
  let vc : G.Coloring (Fin q) := Coloring.mk (fun x => eq (v x)) (fun h a => v.valid h (eq.injective a))
  let ec : G.lineGraph.Coloring (Fin q) := Coloring.mk (fun x => eq (e x)) (fun h a => e.valid h (eq.injective a))
  exact ⟨⟨vc,ec,fun b x hx same => ok b x hx (eq.injective same)⟩⟩

end Conformability.BipartiteAuxiliary
