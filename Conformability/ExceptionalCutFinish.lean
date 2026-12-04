import Conformability.OrdinaryCrossingCore
import Conformability.TwoColoredPieces
import Conformability.UpperBaseEdges

/-! Restoring the original graph from a coloring of its ordinary crossing core. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V L : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The extra edge to the common dummy vertex specifies the exceptional
vertex color. Properness makes the resulting map injective. -/
noncomputable def centerLabels (A U : Finset V) (D : ℕ) (f : (graph G A U D).lineGraph.Coloring L) :
    U ↪ L where
  toFun := fun u => f ⟨zEdge G D u.val,(show u.val ∈ U from u.property)⟩
  inj' := by
    intro x y eq
    by_contra no
    apply f.valid (lineGraph_adj_iff_exists.mpr ⟨?_,Sum.inr (Sum.inl ()),?_,?_⟩) eq
    · intro same
      apply no
      have := congrArg (fun z : (graph G A U D).edgeSet => z.val) same
      apply Subtype.ext
      simpa [zEdge,Sym2.eq_iff] using this
    · exact Sym2.mem_iff.mpr (Or.inr rfl)
    · exact Sym2.mem_iff.mpr (Or.inr rfl)

theorem center_avoids_original_edge (A U : Finset V) (D : ℕ) (f : (graph G A U D).lineGraph.Coloring L)
    (u : U) (x y : V) (adj : keep G A U x y) (hu : u.val ∈ s(x,y)) :
    centerLabels G A U D f u ≠ f ⟨s(Sum.inl x,Sum.inl y),adj⟩ := by
  apply f.valid (lineGraph_adj_iff_exists.mpr ⟨?_,Sum.inl u.val,Sym2.mem_iff.mpr (Or.inl rfl),?_⟩)
  · intro same
    have := congrArg (fun z : (graph G A U D).edgeSet => z.val) same
    simp [zEdge] at this
  · rcases Sym2.mem_iff.mp hu with h|h
    · exact Sym2.mem_iff.mpr (Or.inl (congrArg Sum.inl h))
    · exact Sym2.mem_iff.mpr (Or.inr (congrArg Sum.inl h))

/-- The three physical colorings on original vertices, auxiliary edges and the
ordinary crossing core give the required total coloring. At exceptional vertices
the dummy color already avoids every surviving original edge. -/
theorem finish_exceptional_cut [Fintype L] (A U : Finset V) (D : ℕ) (size : Fintype.card L=D+1)
    (vc : G.Coloring L) (f : (graph G A U D).lineGraph.Coloring L)
    (exceptional : ∀ u : U, vc u.val=centerLabels G A U D f u)
    (ordinary : ∀ v ∉ U, ∀ e : (graph G A U D).edgeSet, Sum.inl v ∈ e.val → vc v ≠ f e)
    (r : (core G A U).lineGraph.Coloring L)
    (valid : ∀ v : Ordinary U, ∀ e : (core G A U).edgeSet, v ∈ e.val →
      vc v.val ≠ r e ∧ ∀ h : (graph G A U D).edgeSet, Sum.inl v.val ∈ h.val → f h ≠ r e) :
    Nonempty (TotalColoring G (D+1)) := by
  let J := graph G A U D
  let R := remaining G A U
  let K := core G A U
  let inc : V ↪ Vertex G D := Function.Embedding.inl
  let H := J.comap inc
  let emb : H.Copy J := ⟨⟨inc,fun h => h⟩,inc.injective⟩
  let hc := f.comap emb.toLineGraphEmbedding.toHom
  let b := (Copy.induce R {v | v ∉ U}).toLineGraphEmbedding
  have surj : Function.Surjective b := by
    rintro ⟨⟨x,y⟩,he⟩
    change R.Adj x y at he
    exact ⟨⟨s((⟨x,he.2.1⟩:Ordinary U),⟨y,he.2.2.1⟩),he⟩,rfl⟩
  let lift (e : R.edgeSet) := (surj e).choose
  have eq (e : R.edgeSet) : b (lift e) = e := (surj e).choose_spec
  let rc : R.lineGraph.Coloring L := Coloring.mk (fun e => r (lift e)) (by
    intro e h adj
    apply r.valid
    apply b.map_rel_iff.mp
    rwa [eq,eq])
  have incident (e : R.edgeSet) (v : V) (hv : v ∈ e.val) : ∃ x : Ordinary U, x.val=v ∧ x ∈ (lift e).val := by
    rw [← eq e] at hv
    exact (Sym2.mem_map.mp hv).imp fun x h => ⟨h.2,h.1⟩
  have mapped (e : H.edgeSet) (v : V) (hv : v ∈ e.val) : inc v ∈ (emb.toLineGraphEmbedding e).val :=
    Sym2.mem_map.mpr ⟨v,hv,rfl⟩
  have cover (e : Sym2 V) (he : e ∈ G.edgeSet) : e ∈ H.edgeSet ∨ e ∈ R.edgeSet := by
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
    by_cases keep' : keep G A U x y
    · exact Or.inl keep'
    · apply Or.inr
      change G.Adj x y ∧ x ∉ U ∧ y ∉ U ∧ ¬(x ∈ A ↔ y ∈ A)
      change G.Adj x y at he
      simp only [keep,he,true_and,not_or] at keep'
      exact ⟨he,keep'⟩
  have safe (e : H.edgeSet) (v : V) (hv : v ∈ e.val) : vc v ≠ hc e := by
    by_cases ex : v ∈ U
    · rw [exceptional ⟨v,ex⟩]
      rcases e with ⟨⟨x,y⟩,adj⟩
      exact center_avoids_original_edge G A U D f ⟨v,ex⟩ x y adj hv
    · exact ordinary v ex _ (mapped e v hv)
  have fresh (e : R.edgeSet) (v : V) (hv : v ∈ e.val) : vc v ≠ rc e := by
    obtain ⟨x,rfl,hx⟩ := incident e v hv
    exact (valid x (lift e) hx).1
  have mixed (e : H.edgeSet) (h : R.edgeSet) (v : V) (hv : v ∈ e.val) (hz : v ∈ h.val) : hc e ≠ rc h := by
    obtain ⟨x,rfl,hx⟩ := incident h v hz
    exact (valid x (lift h) hx).2 _ (mapped e x.val hv)
  obtain ⟨edge,legal⟩ := glue_two_graphs G H R cover vc hc rc safe fresh mixed
  exact total_on_color_type G (D+1) size vc edge legal

end Conformability.BipartiteAuxiliary
