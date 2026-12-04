import Conformability.DisjointPaletteColorings
import Conformability.SectionSixPalettes

/-! Compatibility of the ordinary vertex colors and the remaining palettes with colored edges. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull
open scoped Classical

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (G : SimpleGraph V) (J : SimpleGraph W) [DecidableRel J.Adj] (F : Finset (Sym2 W)) {k l : ℕ}
variable (f : (part J F).lineGraph.Coloring (Fin k))
variable (g : (part J (J.edgeFinset \ F)).lineGraph.Coloring (Fin l))
variable (inc : V ↪ W) (A : Finset V) (left : (G.induce (Aᶜ : Finset V)).Coloring (Fin k))
variable (right : (G.induce (A : Set V)).Coloring (Fin l))

omit [DecidableEq W] in
private theorem misses_edge {r : ℕ} (H : SimpleGraph W) [DecidableRel H.Adj]
    (h : H.lineGraph.Coloring (Fin r)) (e : H.edgeSet) (v : W) (hv : v ∈ e.val)
    (i : Fin r) (free : i ∈ missingColors H h v) : h e ≠ i := fun same =>
  (mem_missingColors H h v i).mp free ⟨⟨e.val,e.property,hv⟩,same⟩

theorem joined_avoids (e : J.edgeSet) (v : W) (hv : v ∈ e.val) (i : Fin k ⊕ Fin l)
    (free : i ∈ (missingColors _ f v).disjSum (missingColors _ g v)) :
    join_edge_colors J F f g e ≠ i := by
  by_cases he : e.val ∈ F
  · let old : (part J F).edgeSet := ⟨e.val,(part_edge_iff J F e.val).mpr ⟨e.property,he⟩⟩
    have eq : join_edge_colors J F f g e = Sum.inl (f old) := by simp [join_edge_colors,Coloring.mk,he,old]
    rw [eq]
    rcases i with c|c
    · exact fun h => misses_edge _ f old v hv c (by simpa using free) (Sum.inl.inj h)
    · exact Sum.inl_ne_inr
  · let old : (part J (J.edgeFinset \ F)).edgeSet := ⟨e.val,(part_edge_iff J _ e.val).mpr
      ⟨e.property,mem_sdiff.mpr ⟨J.mem_edgeFinset.mpr e.property,he⟩⟩⟩
    have eq : join_edge_colors J F f g e = Sum.inr (g old) := by simp [join_edge_colors,Coloring.mk,he,old]
    rw [eq]
    rcases i with c|c
    · exact Sum.inr_ne_inl
    · exact fun h => misses_edge _ g old v hv c (by simpa using free) (Sum.inr.inj h)

theorem vertex_is_missing (safe₁ : ∀ v : (Aᶜ : Finset V), left v ∈ missingColors _ f (inc v))
    (safe₂ : ∀ v : A, right v ∈ missingColors _ g (inc v)) (v : V) :
    join_vertex_colors G A left right v ∈
      (missingColors _ f (inc v)).disjSum (missingColors _ g (inc v)) := by
  by_cases hv : v ∈ A
  · simpa [join_vertex_colors,Coloring.mk,hv] using safe₂ ⟨v,hv⟩
  · simpa [join_vertex_colors,Coloring.mk,hv] using safe₁ ⟨v,mem_compl.mpr hv⟩

theorem residual_free (v : V) (i : Fin k ⊕ Fin l)
    (requests : i ∈ residualPalette J F f g inc A left right v) :
    i ∈ (missingColors _ f (inc v)).disjSum (missingColors _ g (inc v)) ∧
      join_vertex_colors G A left right v ≠ i := by
  rcases i with i|i <;> by_cases hv : v ∈ A <;>
    simp [residualPalette,afterVertex,onlyOn,join_vertex_colors,Coloring.mk,hv] at requests ⊢ <;> tauto

end Conformability.BipartiteAuxiliary
