import Conformability.SecondClassObstruction

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private component_closed from Conformability.SecondClassCells

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem empty_edge_component_sizes (Z : Finset V)
    (gap : deficiency G D < 2*(D-Z.card-1)) :
    (∀ C : (requestGraph G Z ∅).ConnectedComponent,
      (residualComponentVertices Z ∅ C).card = 1 ∨ D-Z.card ≤ (residualComponentVertices Z ∅ C).card) ∧
    (∀ C C' : (requestGraph G Z ∅).ConnectedComponent,
      (residualComponentVertices Z ∅ C).card = 1 → (residualComponentVertices Z ∅ C').card = 1 → C=C') := by
  let M : Unit → G.Subgraph := fun _ => ⊥
  let S : Finset Unit := ∅
  have hm : DisjointRequestMatchings G (fun _ : Unit => ∅) S M := by simp [S,DisjointRequestMatchings]
  have clear : matchedEdges S M = ∅ := by ext; simp [S,matchedEdges]
  rw [← clear]
  constructor
  · intro C
    simpa [S] using residual_component_singleton_or_large (D := D) hm Z C (by simpa [S] using gap)
  · intro C C' a b
    apply residual_singleton_unique (D := D) hm Z _ C C' a b
    simp [S]
    omega

/-- With no prior edges removed, a failing color has two large
anticomplete shores after deleting its augmented class and the Tutte
separator. A singleton component, if present, may join either shore. -/
theorem single_large_class_shores {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (degree : ∀ v, G.degree v ≤ D) (order : Fintype.card V+1 ≤ 2*D)
    (room : D+1+deficiency G D ≤ Fintype.card V)
    (hY : ∀ y ∈ Y, G.degree y < D) (hYs : 2 ≤ Y.card ∨ ∀ y, G.degree y < D → y ∈ Y)
    (i : Fin (D+1)) (large : 3 ≤ sz c i) (X R : Finset V)
    (rep : DistinctRepresentatives G (augmentedClass c O i ∪ X) ∅ R)
    (many : X.card+2 ≤ R.card)
    (gap : deficiency G D < 2*(D-(augmentedClass c O i ∪ X).card-1)) :
    ∃ A B : Finset V, Disjoint A B ∧ A ∪ B = (augmentedClass c O i ∪ X)ᶜ ∧
      D-(augmentedClass c O i ∪ X).card ≤ A.card ∧
      D-(augmentedClass c O i ∪ X).card ≤ B.card ∧
      ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b := by
  classical
  let W := augmentedClass c O i
  let Z := W ∪ X
  let K := requestGraph G Z ∅
  let A := residualComponentVertices (G := G) Z ∅
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let sing := univ.filter (fun C : K.ConnectedComponent => (A C).card = 1)
  have part := component_cells_partition (G := G) Z ∅
  obtain ⟨alt,uniq⟩ := empty_edge_component_sizes (G := G) Z gap
  have small : sing.card ≤ 1 := card_le_one.mpr fun C hC C' hC' =>
    uniq C C' (mem_filter.mp hC).2 (mem_filter.mp hC').2
  have noisolated (xe : X=∅) : sing=∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro C hC
    obtain ⟨v,eq⟩ := card_eq_one.mp ((mem_filter.mp hC).2)
    have hv : v ∈ A C := by rw [eq];simp
    have vz := mem_compl.mp ((part.1 C).2 hv)
    have vw : v ∉ W := fun hw => vz (mem_union_left _ hw)
    have stranded : G.neighborFinset v ⊆ W := by
      intro w hw
      by_contra ww
      have wz : w ∉ Z := by simpa [Z,xe] using ww
      have e := (G.mem_neighborFinset _ _).mp hw
      have wa : w ∈ A C := component_closed hv wz e (by simp)
      rw [eq,mem_singleton] at wa
      exact e.ne wa.symm
    have forced := (stranded_request_classification c hc hO degree order room hY hYs vw stranded).2.2.1
    change sz c i=2 at forced
    omega
  have size := component_count_of_representatives rep
  change _ ≤ Nat.card K.ConnectedComponent at size
  rw [Nat.card_eq_fintype_card] at size
  have two : 1 < singᶜ.card := by
    rw [card_compl]
    by_cases h : X=∅
    · have c0 := noisolated h
      rw [c0,card_empty,Nat.sub_zero]
      simp [h] at many
      omega
    · have pos := card_pos.mpr (nonempty_iff_ne_empty.mpr h)
      omega
  obtain ⟨C,hC,C',hC',ne⟩ := one_lt_card.mp two
  have big (a : K.ConnectedComponent) (ha : a ∈ singᶜ) : D-Z.card ≤ (A a).card :=
    (alt a).resolve_left (fun eq => (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,eq⟩))
  let B := Zᶜ \ A C
  have sub : A C' ⊆ B := fun w hw => mem_sdiff.mpr ⟨(part.1 C').2 hw,
    fun old => Finset.disjoint_left.mp (part.2.1 C C' ne) old hw⟩
  refine ⟨A C,B,?_,?_,big C hC,(big C' hC').trans (card_le_card sub),?_⟩
  · exact Finset.disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h
  · exact union_sdiff_of_subset (part.1 C).2
  · intro a ha b hb edge
    obtain ⟨bz,ba⟩ := mem_sdiff.mp hb
    exact ba (component_closed ha (mem_compl.mp bz) edge (by simp))
end Conformability
