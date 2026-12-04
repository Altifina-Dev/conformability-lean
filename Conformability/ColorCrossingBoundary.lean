import Conformability.ColorBoundaryEdges
import Conformability.CrossingReservationBounds

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] [DecidableEq C] [Nonempty C] {G : SimpleGraph V}

omit [Fintype V] in
private theorem pair_exists (e : Sym2 V) : ∃ x y, e=s(x,y) := by
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨x,y,rfl⟩

noncomputable def edgeLoad (S : Finset G.edgeSet) (v : V) :=
  (univ.filter (fun e : S => v∈e.val.val)).card

omit [Fintype V] in
/-- A boundary edge conflicts with edges at one of its two endpoints.
The bound counts actual ambient edges from the selected set. -/
theorem line_degree_le_ends (S : Finset G.edgeSet) (e : S) (x y : V) (pair : e.val.val=s(x,y)) :
    (G.lineGraph.induce (S : Set _)).degree e ≤ edgeLoad S x+edgeLoad S y := by
  classical
  let H := G.lineGraph.induce (S : Set _)
  let inc (x : V) := univ.filter (fun f : S => x∈f.val.val)
  have sub : H.neighborFinset e⊆inc x∪inc y := by
    intro f hf
    obtain ⟨_,v,ve,vf⟩ := lineGraph_adj_iff_exists.mp ((H.mem_neighborFinset _ _).mp hf)
    change v∈e.val.val at ve
    change v∈f.val.val at vf
    rw [pair,Sym2.mem_iff] at ve
    rcases ve with rfl|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vf⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,vf⟩)
  exact (card_le_card sub).trans (card_union_le ..)

/-- Color all edges in a boundary group after excluding the reservations at
both ends. The cap persists for individual colors, and every new edge
respects the original palettes at both endpoints. -/
theorem color_with_vertex_exclusions (Q : PartialTotalColoring G C) (S : Finset G.edgeSet)
    (F : V → Finset C) (k b : ℕ) (unused : ∀ e : S, Q.edge e.val=none)
    (free : ∀ (e : S) v, v∈e.val.val → ∀ i∉F v, Q.Free v i)
    (room : ∀ (e : S) x y, e.val.val=s(x,y) →
      edgeLoad S x+edgeLoad S y+k+(F x).card+(F y).card≤Fintype.card C)
    (budget : S.card≤k*b) :
    ∃ (R : PartialTotalColoring G C) (f : S → C), R.vertex=Q.vertex ∧
      (∀ e : S, R.edge e.val=some (f e) ∧ ∀ v∈e.val.val, f e∉F v) ∧
      (∀ e∉S, R.edge e=Q.edge e) ∧ (∀ i, (univ.filter (fun e => f e=i)).card≤b) ∧
      ∀ v i, R.Free v i ↔ Q.Free v i ∧ ∀ e : S, v∈e.val.val → f e≠i := by
  classical
  let row (e : S) := univ.filter (fun i => ∀ v∈e.val.val, i∉F v)
  have enough (e : S) : (G.lineGraph.induce (S : Set _)).degree e+k≤(row e).card := by
    obtain ⟨x,y,h⟩ := pair_exists e.val.val
    have eq : row e=(F x∪F y)ᶜ := by
      ext i
      simp only [row,mem_filter,mem_univ,true_and,h,Sym2.mem_iff,mem_compl,mem_union]
      constructor
      · intro all'
        exact fun q => q.elim (all' x (Or.inl rfl)) (all' y (Or.inr rfl))
      · intro ok v vh
        rcases vh with rfl|rfl
        · exact fun hz => ok (.inl hz)
        · exact fun hz => ok (.inr hz)
    rw [eq,card_compl]
    have := card_union_le (F x) (F y)
    have := line_degree_le_ends S e x y h
    have := room e x y h
    omega
  obtain ⟨R,f,vert,inside,outside,counts,requests⟩ := Q.color_edges_with_cap S row k b unused
    (fun e i hi v hv => free e v hv i ((mem_filter.mp hi).2 v hv)) enough budget
  exact ⟨R,f,vert,fun e => ⟨(inside e).2,(mem_filter.mp (inside e).1).2⟩,outside,counts,requests⟩
end Conformability.CrossingSelection
