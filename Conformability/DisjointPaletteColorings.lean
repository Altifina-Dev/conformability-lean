import Conformability.AllocatedSubgraphs
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Gluing the two disjoint color families on an allocation or on complementary vertex shores. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V X Y : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
theorem part_edge_iff (F : Finset (Sym2 V)) (e : Sym2 V) :
    e ∈ (part J F).edgeSet ↔ e ∈ J.edgeSet ∧ e ∈ F := by
  induction e using Sym2.inductionOn with
  | _ x y => rfl

/-- Two proper edge colorings of complementary edge sets give a proper coloring of
the original graph's edges over the disjoint sum of their color sets. -/
noncomputable def join_edge_colors (F : Finset (Sym2 V))
    (f : (part J F).lineGraph.Coloring X)
    (g : (part J (J.edgeFinset \ F)).lineGraph.Coloring Y) :
    J.lineGraph.Coloring (X ⊕ Y) := by
  let left (e : J.edgeSet) (h : e.val ∈ F) : (part J F).edgeSet :=
    ⟨e.val,(part_edge_iff J F e.val).mpr ⟨e.property,h⟩⟩
  let right (e : J.edgeSet) (h : e.val ∉ F) : (part J (J.edgeFinset \ F)).edgeSet :=
    ⟨e.val,(part_edge_iff J _ e.val).mpr ⟨e.property,mem_sdiff.mpr ⟨J.mem_edgeFinset.mpr e.property,h⟩⟩⟩
  let val (e : J.edgeSet) : X ⊕ Y :=
    if h : e.val ∈ F then Sum.inl (f (left e h)) else Sum.inr (g (right e h))
  refine Coloring.mk val ?_
  intro e b adj eq
  obtain ⟨ne,v,hv,hw⟩ := lineGraph_adj_iff_exists.mp adj
  by_cases a : e.val ∈ F <;> by_cases b' : b.val ∈ F <;> simp [val,a,b'] at eq
  · exact f.valid (lineGraph_adj_iff_exists.mpr
      ⟨(fun h => ne (Subtype.ext (congrArg (fun z : (part J F).edgeSet => z.val) h))),v,hv,hw⟩) eq
  · exact g.valid (lineGraph_adj_iff_exists.mpr
      ⟨(fun h => ne (Subtype.ext (congrArg (fun z : (part J (J.edgeFinset \ F)).edgeSet => z.val) h))),v,hv,hw⟩) eq

/-- Proper colorings on complementary induced shores give a proper color to every
original vertex, since opposite shores use disjoint color families. -/
def join_vertex_colors (A : Finset V) (f : (J.induce (Aᶜ : Finset V)).Coloring X)
    (g : (J.induce (A : Set V)).Coloring Y) : J.Coloring (X ⊕ Y) := by
  let val (v : V) : X ⊕ Y := if h : v ∈ A then Sum.inr (g ⟨v,h⟩) else
    Sum.inl (f ⟨v,mem_compl.mpr h⟩)
  refine Coloring.mk val ?_
  intro x y h equal
  by_cases ax : x ∈ A <;> by_cases ay : y ∈ A <;> simp [val,ax,ay] at equal
  · exact g.valid (show (J.induce (A : Set V)).Adj ⟨x,ax⟩ ⟨y,ay⟩ from h) equal
  · exact f.valid (show (J.induce (Aᶜ : Finset V)).Adj ⟨x,mem_compl.mpr ax⟩ ⟨y,mem_compl.mpr ay⟩ from h) equal

end Conformability.BipartiteAuxiliary
