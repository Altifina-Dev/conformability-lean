import Conformability.AllocatedCompatibility
import Conformability.TwoColoredPieces
import Conformability.BipartiteIncidences

/-! Recovering an actual total coloring of the original graph from the completed §6 crossing palettes. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Proper colorings of the two assigned auxiliary subgraphs and prescribed ordinary
vertex labels lift to the original graph after the remaining crossing palettes are
realized. The private leaves and the unused dummy center disappear on restriction. -/
theorem finish_allocated_cut (A : Finset V) (D k l : ℕ) (size : k+l = D+1)
    (F : Finset (Sym2 (Vertex G D)))
    (f : (part (graph G A ∅ D) F).lineGraph.Coloring (Fin k))
    (g : (part (graph G A ∅ D) ((graph G A ∅ D).edgeFinset \ F)).lineGraph.Coloring (Fin l))
    (left : (G.induce (Aᶜ : Finset V)).Coloring (Fin k)) (right : (G.induce (A : Set V)).Coloring (Fin l))
    (safe₁ : ∀ v, left v ∈ missingColors _ f (Sum.inl v.val))
    (safe₂ : ∀ v, right v ∈ missingColors _ g (Sum.inl v.val))
    (r : (remaining G A ∅).lineGraph.Coloring (Fin k ⊕ Fin l))
    (real : Realizes (remaining G A ∅)
      (fun v => (residualPalette (graph G A ∅ D) F f g Function.Embedding.inl A left right v : Set _)) r) :
    Nonempty (TotalColoring G (D+1)) := by
  let J := graph G A ∅ D
  let inc : V ↪ Vertex G D := Function.Embedding.inl
  let H := J.comap inc
  let R := remaining G A ∅
  let embedding : H.Copy J := ⟨⟨inc, fun h => h⟩,inc.injective⟩
  let ac := join_edge_colors J F f g
  let hc := ac.comap embedding.toLineGraphEmbedding.toHom
  let vc := join_vertex_colors G A left right
  have cover (e : Sym2 V) (he : e ∈ G.edgeSet) : e ∈ H.edgeSet ∨ e ∈ R.edgeSet := by
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
    by_cases same : x ∈ A ↔ y ∈ A
    · exact Or.inl (show keep G A ∅ x y from ⟨he,Or.inr (Or.inr same)⟩)
    · exact Or.inr ⟨he,notMem_empty _,notMem_empty _,same⟩
  have mapped (e : H.edgeSet) (v : V) (hv : v ∈ e.val) : inc v ∈ (embedding.toLineGraphEmbedding e).val :=
    Sym2.mem_map.mpr ⟨v,hv,rfl⟩
  have old (e : H.edgeSet) (v : V) (hv : v ∈ e.val) : vc v ≠ hc e := by
    have free := vertex_is_missing G J F f g inc A left right safe₁ safe₂ v
    exact (joined_avoids J F f g (embedding.toLineGraphEmbedding e) (inc v) (mapped e v hv) _ free).symm
  have residue (e : R.edgeSet) (v : V) (hv : v ∈ e.val) :
      r e ∈ residualPalette J F f g inc A left right v := (real v (r e)).mpr ⟨e,hv,rfl⟩
  have new (e : R.edgeSet) (v : V) (hv : v ∈ e.val) : vc v ≠ r e :=
    (residual_free G J F f g inc A left right v _ (residue e v hv)).2
  have mixed (e : H.edgeSet) (b : R.edgeSet) (v : V) (hv : v ∈ e.val) (hb : v ∈ b.val) : hc e ≠ r b :=
    joined_avoids J F f g (embedding.toLineGraphEmbedding e) (inc v) (mapped e v hv) _
      (residual_free G J F f g inc A left right v _ (residue b v hb)).1
  obtain ⟨c,ok⟩ := glue_two_graphs G H R cover vc hc r old new mixed
  exact total_on_color_type G (D+1) (by simpa using size) vc c ok

end Conformability.BipartiteAuxiliary
