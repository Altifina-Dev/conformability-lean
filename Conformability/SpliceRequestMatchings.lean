import Conformability.MatchedResidual
import Conformability.Palettes

namespace Conformability

open SimpleGraph Finset Overfull
open scoped Classical

variable {V C : Type*} [Fintype C] {G : SimpleGraph V}
    {W : C → Finset V} {S : Finset C} {M : C → G.Subgraph}

private theorem unique_matching_edge_at {H : G.Subgraph} (mat : H.IsMatching) {v : V}
    {e f : Sym2 V} (he : e ∈ H.edgeSet) (hf : f ∈ H.edgeSet) (ve : v ∈ e) (vf : v ∈ f) :
    e = f := by
  obtain ⟨x,rfl⟩ := ve
  obtain ⟨y,rfl⟩ := vf
  exact congrArg (fun w => s(v,w)) (mat.eq_of_adj_left (show H.Adj v x from he)
    (show H.Adj v y from hf))

/-- A coloring of the residual graph using the remaining color labels glues
to the disjoint perfect matchings. Every original request is realized. -/
theorem splice_request_matchings [DecidableEq C] (matchings : DisjointRequestMatchings G W S M)
    (f : (G.deleteEdges (matchedEdges S M)).lineGraph.Coloring (↥Sᶜ))
    (hf : Realizes (G.deleteEdges (matchedEdges S M)) (fun v => {i : ↥Sᶜ | v ∉ W i.val}) f) :
    ∃ c : G.lineGraph.Coloring C, Realizes G (fun v => {i | v ∉ W i}) c := by
  classical
  let R := G.deleteEdges (matchedEdges S M)
  have part (x : Sym2 V) : x ∈ R.edgeSet ↔ x ∈ G.edgeSet ∧ x ∉ matchedEdges S M := by
    rw [show R.edgeSet = G.edgeSet \ matchedEdges S M from G.edgeSet_deleteEdges _]
    rfl
  let inc (e : R.edgeSet) : G.edgeSet := ⟨e.val,((part e.val).mp e.property).1⟩
  let rest (e : G.edgeSet) (h : e.val ∉ matchedEdges S M) : R.edgeSet :=
    ⟨e.val,by rw [edgeSet_deleteEdges]; exact ⟨e.property,h⟩⟩
  let paint (e : G.edgeSet) : C := if h : e.val ∈ matchedEdges S M then h.choose
    else (f (rest e h)).val
  have known {i : C} (hi : i ∈ S) (e : G.edgeSet) :
      paint e = i ↔ e.val ∈ (M i).edgeSet := by
    by_cases h : e.val ∈ matchedEdges S M
    · have hgood : h.choose ∈ S ∧ e.val ∈ (M h.choose).edgeSet := h.choose_spec
      simp only [paint,dite_eq_left h]
      constructor
      · rintro rfl; exact hgood.2
      · intro ei
        by_contra ne
        exact Set.disjoint_left.mp (matchings.2 _ hgood.1 _ hi ne) hgood.2 ei
    · have no : e.val ∉ (M i).edgeSet := fun ei => h ⟨i,hi,ei⟩
      have off := mem_compl.mp (f (rest e h)).property
      simp [paint,h,no,ne_of_mem_of_not_mem hi off |>.symm]
  have leftover (e : R.edgeSet) : paint (inc e) = (f e).val := by
    have h : (inc e).val ∉ matchedEdges S M := ((part e.val).mp e.property).2
    simp only [paint,dite_eq_right h]
    rfl
  have recover {i : C} (hi : i ∉ S) {e : G.edgeSet} (he : paint e = i) :
      e.val ∉ matchedEdges S M := by
    rintro ⟨j,hj,hje⟩
    exact hi ((he.symm.trans ((known hj e).mpr hje)) ▸ hj)
  have col : ∀ {e z : G.edgeSet}, G.lineGraph.Adj e z → paint e ≠ paint z := by
    intro e z adj same
    obtain ⟨neq,v,ve,vz⟩ := lineGraph_adj_iff_exists.mp adj
    by_cases h : paint e ∈ S
    · exact neq (Subtype.ext (unique_matching_edge_at (matchings.1 _ h).1
        ((known h e).mp rfl) ((known h z).mp same.symm) ve vz))
    · have he := recover h (rfl : paint e = paint e)
      have hz := recover h same.symm
      let a := rest e he
      let b := rest z hz
      have ad : R.lineGraph.Adj a b := lineGraph_adj_iff_exists.mpr
        ⟨fun eq => neq (congrArg inc eq),v,ve,vz⟩
      apply f.valid ad
      exact Subtype.ext ((leftover a).symm.trans (same.trans (leftover b)))
  let c : G.lineGraph.Coloring C := SimpleGraph.Coloring.mk paint col
  refine ⟨c,?_⟩
  intro v i
  change v ∉ W i ↔ ∃ e : G.edgeSet, v ∈ e.val ∧ paint e = i
  by_cases hi : i ∈ S
  · obtain ⟨mat,verts⟩ := matchings.1 i hi
    constructor
    · intro hv
      have vm : v ∈ (M i).verts := by simpa [verts] using hv
      obtain ⟨u,vu,_⟩ := mat vm
      let e : G.edgeSet := ⟨s(v,u),(M i).adj_sub vu⟩
      exact ⟨e,Sym2.mem_mk_left _ _,(known hi e).mpr vu⟩
    · rintro ⟨e,ve,ei⟩
      obtain ⟨w,hw⟩ := ve
      have used := (known hi e).mp ei
      rw [hw] at used
      have vm := (M i).edge_vert used
      rwa [verts] at vm
  · let j : ↥Sᶜ := ⟨i,mem_compl.mpr hi⟩
    constructor
    · intro hv
      obtain ⟨e,ve,ei⟩ := (hf v j).mp hv
      exact ⟨inc e,ve,(leftover e).trans (congrArg Subtype.val ei)⟩
    · rintro ⟨e,ve,ei⟩
      let a := rest e (recover hi ei)
      exact (hf v j).mpr ⟨a,ve,Subtype.ext ((leftover a).symm.trans ei)⟩

end Conformability
