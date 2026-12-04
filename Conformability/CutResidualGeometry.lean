import Conformability.CutResidualRoutes

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [DecidableEq V] [Fintype V] in
theorem inside_shore_card (S W : Finset V) (incl : W⊆S) : (insideShore S W).card=W.card := by
  classical
  apply card_bij (fun v _ => v.val)
  · intro v hv;exact (mem_insideShore v).mp hv
  · intro _ _ _ _ eq;exact Subtype.ext eq
  · intro v hv;exact ⟨⟨v,incl hv⟩,(mem_insideShore _).mpr hv,rfl⟩

omit [Fintype V] [DecidableEq V] in
theorem inside_shore_card_le (S W : Finset V) : (insideShore S W).card≤W.card := by
  classical
  let f : ↥(S : Set V) ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have sub : (insideShore S W).map f⊆W := by
    intro x hx;obtain ⟨w,hw,rfl⟩ := mem_map.mp hx;exact (mem_insideShore w).mp hw
  simpa only [card_map] using card_le_card sub

omit [Fintype V] in
/-- Edges with two high ends cannot change the degree into a protected
shore. The right-hand side is calculated on the original host. -/
theorem inside_shore_neighbors (S W : Finset V) (Z : Finset ↥(S : Set V)) (inc : W⊆S)
    (safe : ∀ v∈insideShore S W, v∉Z) (v : ↥(S : Set V)) :
    let J := shoreGraph (coreSplitGraph G S)
    let H := J.deleteEdges (insideCenters J Z).edgeSet
    (H.neighborFinset v∩insideShore S W).card=degreeInto G W v.val := by
  classical
  dsimp only
  let J := shoreGraph (coreSplitGraph G S)
  let H := J.deleteEdges (insideCenters J Z).edgeSet
  unfold degreeInto
  apply card_bij (fun x _ => x.val)
  · intro w hw
    obtain ⟨adj,ww⟩ := mem_inter.mp hw
    exact mem_filter.mpr ⟨(mem_insideShore _).mp ww,(SimpleGraph.deleteEdges_adj.mp ((H.mem_neighborFinset _ _).mp adj)).1⟩
  · intro _ _ _ _ eq;exact Subtype.ext eq
  · intro x hx
    obtain ⟨wx,adj⟩ := mem_filter.mp hx
    let w : ↥(S : Set V) := ⟨x,inc wx⟩
    have ws : w∈insideShore S W := (mem_insideShore _).mpr wx
    have edge : H.Adj v w := SimpleGraph.deleteEdges_adj.mpr ⟨adj,fun high =>
      safe _ ws ((insideCenters J Z).mem_edgeSet.mp high).2.2⟩
    exact ⟨w,mem_inter.mpr ⟨(H.mem_neighborFinset _ _).mpr edge,ws⟩,rfl⟩

theorem cut_residual_geometry (S A B Y : Finset V) (Z : Finset ↥(S : Set V)) (D a : ℕ)
    (cap : ∀ v, G.degree v≤D) (ab : Disjoint A B) (away : Disjoint (A∪B) Y) (cover : A∪B∪Y=univ)
    (inc : A∪B⊆S) (clean : ∀ v : ↥(S : Set V), v.val∈A∪B → v∉Z)
    (left : ∀ v∈A, D≤degreeInto G A v+a) (right : ∀ v∈B, D≤degreeInto G B v+a) :
    let J := shoreGraph (coreSplitGraph G S)
    let H := J.deleteEdges (insideCenters J Z).edgeSet
    let L := insideShore S A
    let R := insideShore S B
    let E := insideShore S Y
    L.card=A.card ∧ R.card=B.card ∧ E.card≤Y.card ∧ Disjoint L R ∧ Disjoint (L∪R) E ∧ L∪R∪E=univ ∧
    (∀ v∈L, (H.neighborFinset v∩R).card≤a) ∧ (∀ v∈R, (H.neighborFinset v∩L).card≤a) ∧
    (∀ v : L, D≤(H.induce (L : Set _)).degree v+a) ∧ (∀ v : R, D≤(H.induce (R : Set _)).degree v+a) ∧
    (∀ v∈L∪R, v∉Z) ∧ (∀ x∈Z, ∀ y∈Z, ¬H.Adj x y) := by
  classical
  dsimp only
  let J := shoreGraph (coreSplitGraph G S)
  let H := J.deleteEdges (insideCenters J Z).edgeSet
  have secure (W : Finset V) (wsub : W⊆A∪B) (v) (hv : v∈insideShore S W) : v∉Z :=
    clean v (wsub ((mem_insideShore v).mp hv))
  have side (W : Finset V) (wsub : W⊆A∪B) (v : ↥(S : Set V)) :=
    inside_shore_neighbors G S W Z (wsub.trans inc) (secure W wsub) v
  have separate (W X : Finset V) (dis : Disjoint W X) (v : V) :
      degreeInto G W v + degreeInto G X v≤D := by
    have wnx : Disjoint (W.filter (G.Adj v)) (X.filter (G.Adj v)) := dis.mono (filter_subset ..) (filter_subset ..)
    have sub : (W.filter (G.Adj v))∪(X.filter (G.Adj v))⊆G.neighborFinset v := by
      intro x hx;rcases mem_union.mp hx with w|z
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp w).2
      · exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp z).2
    have count := card_le_card sub
    rw [card_union_of_disjoint wnx,G.card_neighborFinset_eq_degree] at count
    exact count.trans (cap v)
  have inner (W : Finset V) (wsub : W⊆A∪B) (low : ∀ v∈W, D≤degreeInto G W v+a)
      (v : insideShore S W) : D≤(H.induce (insideShore S W : Set _)).degree v+a := by
    have eq : (H.induce (insideShore S W : Set _)).degree v=(H.neighborFinset v.val∩insideShore S W).card := by
      rw [degreeInto_induce];unfold degreeInto;congr 1;ext w;simp [and_comm]
    rw [eq,side W wsub v.val]
    exact low _ ((mem_insideShore _).mp v.property)
  have member (v : ↥(S : Set V)) : v∈insideShore S A∪insideShore S B ↔ v.val∈A∪B := by
    simp only [mem_union,mem_insideShore]
  refine ⟨inside_shore_card S A (subset_union_left.trans inc),inside_shore_card S B (subset_union_right.trans inc),
    inside_shore_card_le S Y,Finset.disjoint_left.mpr (fun x l r => Finset.disjoint_left.mp ab ((mem_insideShore x).mp l) ((mem_insideShore x).mp r)),
    Finset.disjoint_left.mpr (fun v h y => Finset.disjoint_left.mp away ((member v).mp h) ((mem_insideShore v).mp y)),?_,?_,?_,
    inner A subset_union_left left,inner B subset_union_right right,fun v h => clean v ((member v).mp h),?_⟩
  · apply eq_univ_of_forall
    intro v
    have m := (cover ▸ mem_univ v.val : v.val∈A∪B∪Y)
    exact (mem_union.mp m).elim (fun h => mem_union_left _ ((member v).mpr h)) (fun h => mem_union_right _ ((mem_insideShore v).mpr h))
  · intro v hv;rw [side B subset_union_right];have := left _ ((mem_insideShore _).mp hv);have := separate A B ab v.val;omega
  · intro v hv;rw [side A subset_union_left];have := right _ ((mem_insideShore _).mp hv);have := separate A B ab v.val;omega
  · intro x hx y hy adj
    obtain ⟨edge,no⟩ := SimpleGraph.deleteEdges_adj.mp adj
    exact no ((insideCenters J Z).mem_edgeSet.mpr ⟨edge,hx,hy⟩)

end Conformability.CrossingSelection
