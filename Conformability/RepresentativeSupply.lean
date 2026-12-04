import Conformability.SeparatorBound
import Conformability.RepresentativeIncidences

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz aug from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

noncomputable def componentCell (G : SimpleGraph V) (Z : Finset V) (E : Set (Sym2 V))
    (v : V) : Finset V :=
  univ.filter (fun w => ∃ (hv : v ∉ Z) (hw : w ∉ Z),
    (requestGraph G Z E).Reachable ⟨v,hv⟩ ⟨w,hw⟩)

structure DistinctRepresentatives (G : SimpleGraph V) (Z : Finset V) (E : Set (Sym2 V))
    (R : Finset V) : Prop where
  outside : ∀ r ∈ R, r ∉ Z
  distinct : ∀ r ∈ R, ∀ s ∈ R, r ≠ s →
    Disjoint (componentCell G Z E r) (componentCell G Z E s)

omit [DecidableRel G.Adj] in
theorem representative_component_budget {Z R : Finset V} {E : Set (Sym2 V)}
    (h : DistinctRepresentatives G Z E R) :
    (∑ r ∈ R, (componentCell G Z E r).card) ≤ Fintype.card V := by
  rw [← card_biUnion (by
    intro r hr s hs diff
    exact h.distinct r hr s hs diff)]
  exact card_le_univ _

theorem representatives_avoided {Z R : Finset V} {E : Set (Sym2 V)}
    (h : DistinctRepresentatives G Z E R) (w : V) (hw : w ∉ Z) {d : ℕ}
    (used : (univ.filter (fun r => s(w,r) ∈ E)).card ≤ d) :
    (R.filter (fun r => r = w ∨ G.Adj r w)).card ≤ 1+d ∧
    (w ∈ R → (R.filter (fun r => G.Adj w r)).card ≤ d) := by
  classical
  let A := R.filter (fun r => w ∈ componentCell G Z E r)
  let B := univ.filter (fun r => s(w,r) ∈ E)
  have size : A.card ≤ 1 := by
    apply card_le_one.mpr
    intro r hr s hs
    by_contra ne
    obtain ⟨rR,rw⟩ := mem_filter.mp hr
    obtain ⟨sR,sw⟩ := mem_filter.mp hs
    exact Finset.disjoint_left.mp (h.distinct r rR s sR ne) rw sw
  have self (wR : w ∈ R) : w ∈ A :=
    mem_filter.mpr ⟨wR,mem_filter.mpr ⟨mem_univ _,hw,hw,.refl _⟩⟩
  have clean {r : V} (hr : r ∈ R) (edge : G.Adj w r) (free : s(w,r) ∉ E) : r ∈ A := by
    have rr := h.outside r hr
    have g : (requestGraph G Z E).Adj ⟨w,hw⟩ ⟨r,rr⟩ :=
      SimpleGraph.deleteEdges_adj.mpr ⟨edge,free⟩
    exact mem_filter.mpr ⟨hr,mem_filter.mpr ⟨mem_univ _,rr,hw,g.symm.reachable⟩⟩
  constructor
  · have sub : R.filter (fun r => r = w ∨ G.Adj r w) ⊆ A ∪ B := by
      intro r hr
      obtain ⟨rR,eq|edge⟩ := mem_filter.mp hr
      · subst r; exact mem_union_left _ (self rR)
      · by_cases used : s(w,r) ∈ E
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,used⟩)
        · exact mem_union_left _ (clean rR edge.symm used)
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add size used))
  · intro wR
    apply le_trans (card_le_card (t := B) _) used
    intro r hr
    obtain ⟨rR,edge⟩ := mem_filter.mp hr
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    by_contra free
    exact edge.ne ((card_le_one.mp size) w (self wR) r (clean rR edge free))

/-- Each nonreplaceable source neighbor is charged to a repeated incidence.
Other neighbors of a representative are inside its residual component,
among deleted vertices outside the source, or along already used edges. -/
theorem representative_degree_cost {Z : Finset V} (E : Set (Sym2 V)) (c : G.Coloring (Fin (D+1)))
    (i : Fin (D+1)) (r : V) (hr : r ∉ Z) {d : ℕ}
    (used : (univ.filter (fun v => s(r,v) ∈ E)).card ≤ d) :
    G.degree r ≤ (componentCell G Z E r).card + (Z \ cls c i).card + d +
      (replacementVertices c i r).card + (repeatedNeighbors c i r).card := by
  classical
  let A := componentCell G Z E r
  let T := Z \ cls c i
  let B := univ.filter (fun v => s(r,v) ∈ E)
  let U := replacementVertices c i r
  let P := repeatedNeighbors c i r
  have dis (x : V) (e : G.Adj r x) (hi : x ∈ cls c i) : x ∈ U ∪ P := by
    by_cases ok : ∀ w, c w = c r → w ≠ r → ¬ G.Adj x w
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,ok⟩)
    push Not at ok
    obtain ⟨w,cw,ne,ed⟩ := ok
    have inc : {w,r} ⊆ classNeighbors c x (c r) := by
      intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr ed,cw⟩
      · obtain rfl := mem_singleton.mp hv
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr e.symm,rfl⟩
    have n : 2 ≤ (classNeighbors c x (c r)).card := by simpa [ne] using card_le_card inc
    exact mem_union_right _ (mem_filter.mpr ⟨hi,e.symm,n⟩)
  have cover : G.neighborFinset r ⊆ ((A ∪ T) ∪ B) ∪ (U ∪ P) := by
    intro v hv
    have edge := (G.mem_neighborFinset _ _).mp hv
    by_cases vi : v ∈ cls c i
    · exact mem_union_right _ (dis v edge vi)
    by_cases vz : v ∈ Z
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨vz,vi⟩)))
    by_cases ve : s(r,v) ∈ E
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,ve⟩))
    have clean : (requestGraph G Z E).Adj ⟨r,hr⟩ ⟨v,vz⟩ :=
      SimpleGraph.deleteEdges_adj.mpr ⟨edge,ve⟩
    exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr
      ⟨mem_univ _,hr,vz,clean.reachable⟩)))
  have deg := card_le_card cover
  rw [card_neighborFinset_eq_degree] at deg
  have a := card_union_le A T
  have b := card_union_le (A ∪ T) B
  have p := card_union_le U P
  have both := card_union_le ((A ∪ T) ∪ B) (U ∪ P)
  change _ ≤ A.card + T.card + d + U.card + P.card
  change B.card ≤ d at used
  omega

end Conformability
