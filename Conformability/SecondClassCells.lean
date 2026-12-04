import Conformability.RepresentativeSupply

/-! Degree accounting on residual components in the second-large-class argument. -/

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

omit [DecidableRel G.Adj] in
theorem component_cells_partition (Z : Finset V) (E : Set (Sym2 V)) :
    let A := residualComponentVertices (G := G) Z E
    (∀ C, (A C).Nonempty ∧ A C ⊆ Zᶜ) ∧
    (∀ C C', C ≠ C' → Disjoint (A C) (A C')) ∧
    (∀ v ∈ Zᶜ, ∃ C, v ∈ A C) := by
  classical
  refine ⟨?_,?_,?_⟩
  · intro C
    obtain ⟨v,hv⟩ := C.nonempty_supp
    exact ⟨⟨v.val,mem_image.mpr ⟨v,Set.mem_toFinset.mpr hv,rfl⟩⟩,fun w hw => by
      obtain ⟨x,_,rfl⟩ := mem_image.mp hw
      exact mem_compl.mpr x.property⟩
  · intro C C' ne
    apply Finset.disjoint_left.mpr
    intro w hw hw'
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hw
    obtain ⟨b,hb,eq⟩ := mem_image.mp hw'
    have ident : b = a := Subtype.ext eq
    subst b
    exact ne (((C.mem_supp_iff a).mp (Set.mem_toFinset.mp ha)).symm.trans
      ((C'.mem_supp_iff a).mp (Set.mem_toFinset.mp hb)))
  · intro v hv
    let x : {v : V // v ∉ Z} := ⟨v,mem_compl.mp hv⟩
    let C := (requestGraph G Z E).connectedComponentMk x
    exact ⟨C,mem_image.mpr ⟨x,Set.mem_toFinset.mpr ((C.mem_supp_iff x).mpr rfl),rfl⟩⟩

omit [DecidableRel G.Adj] in
private theorem component_closed {Z : Finset V} {E : Set (Sym2 V)}
    {C : (requestGraph G Z E).ConnectedComponent} {v w : V}
    (hv : v ∈ residualComponentVertices Z E C) (hw : w ∉ Z)
    (adj : G.Adj v w) (free : s(v,w) ∉ E) : w ∈ residualComponentVertices Z E C := by
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hv
  have edge : (requestGraph G Z E).Adj x ⟨w,hw⟩ := SimpleGraph.deleteEdges_adj.mpr ⟨adj,free⟩
  exact mem_image.mpr ⟨⟨w,hw⟩,Set.mem_toFinset.mpr
    (C.mem_supp_of_adj_mem_supp (Set.mem_toFinset.mp hx) edge),rfl⟩

/-- If the total deficiency is smaller than the residual degree parameter,
every component has more vertices than that parameter. -/
theorem residual_component_gt_of_deficiency {Z : Finset V} {E : Set (Sym2 V)} {d : ℕ}
    (used : ∀ v, (univ.filter (fun w => s(v,w) ∈ E)).card ≤ d)
    (gap : deficiency G D < D-(Z.card+d)) (C : (requestGraph G Z E).ConnectedComponent) :
    D-(Z.card+d) < (residualComponentVertices Z E C).card := by
  classical
  let A := residualComponentVertices Z E C
  have per (v : V) (hv : v ∈ A) : D+1-(A.card+Z.card+d) ≤ D-G.degree v := by
    let Q := univ.filter (fun w => s(v,w) ∈ E)
    have sub : G.neighborFinset v ⊆ (A.erase v ∪ Z) ∪ Q := by
      intro w hw
      have edge := (G.mem_neighborFinset _ _).mp hw
      by_cases wz : w ∈ Z
      · exact mem_union_left _ (mem_union_right _ wz)
      by_cases e : s(v,w) ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
      exact mem_union_left _ (mem_union_left _
        (mem_erase.mpr ⟨edge.ne.symm,component_closed hv wz edge e⟩))
    have deg := card_le_card sub
    rw [card_neighborFinset_eq_degree] at deg
    have e := card_erase_add_one hv
    have u1 := card_union_le (A.erase v) Z
    have u2 := card_union_le (A.erase v ∪ Z) Q
    have q : Q.card ≤ d := used v
    omega
  have bound : A.card*(D+1-(A.card+Z.card+d)) ≤ deficiency G D := calc
    _ = ∑ _ ∈ A, (D+1-(A.card+Z.card+d)) := by simp
    _ ≤ ∑ v ∈ A, (D-G.degree v) := sum_le_sum per
    _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have nonemp : 0 < A.card := card_pos.mpr ((component_cells_partition (G := G) Z E).1 C).1
  change _ < A.card
  by_contra! h
  let k := D-(Z.card+d)
  let a := A.card-1
  let b := k-A.card
  have ha : A.card=a+1 := by dsimp [a];omega
  have hb : D+1-(A.card+Z.card+d)=b+1 := by dsimp [b,k];omega
  have hk : k=a+b+1 := by dsimp [a,b,k];omega
  rw [hb,ha] at bound
  change deficiency G D < k at gap
  rw [hk] at gap
  nlinarith [Nat.zero_le (a*b)]

/-- A vertex of the second color has no neighbors among its own class in
the component. Its remaining neighbors are explicitly partitioned into
the component, the first class, the other deleted vertices, and used edges. -/
theorem second_class_component_degree {Z : Finset V} {E : Set (Sym2 V)} {d : ℕ}
    (used : ∀ v, (univ.filter (fun w => s(v,w) ∈ E)).card ≤ d)
    (c : G.Coloring (Fin (D+1))) (i j : Fin (D+1))
    (C : (requestGraph G Z E).ConnectedComponent) {v : V}
    (hv : v ∈ residualComponentVertices Z E C) (cj : c v = j) :
    let A := residualComponentVertices Z E C
    G.degree v + (A ∩ cls c j).card ≤ A.card + (classNeighbors c v i).card + (Z \ cls c i).card+d := by
  classical
  let A := residualComponentVertices Z E C
  let J := A ∩ cls c j
  let T := Z \ cls c i
  let P := classNeighbors c v i
  let Q := univ.filter (fun w => s(v,w) ∈ E)
  have sub : G.neighborFinset v ⊆ ((A \ J ∪ P) ∪ T) ∪ Q := by
    intro w hw
    have edge := (G.mem_neighborFinset _ _).mp hw
    by_cases ci : c w = i
    · exact mem_union_left _ (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hw,ci⟩)))
    by_cases wz : w ∈ Z
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨wz,fun h => ci (mem_filter.mp h).2⟩))
    by_cases e : s(v,w) ∈ E
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,e⟩)
    have wn : w ∉ J := fun h => c.valid edge (cj.trans (mem_filter.mp (mem_inter.mp h).2).2.symm)
    exact mem_union_left _ (mem_union_left _ (mem_union_left _
      (mem_sdiff.mpr ⟨component_closed hv wz edge e,wn⟩)))
  have deg := card_le_card sub
  rw [card_neighborFinset_eq_degree] at deg
  have a := card_union_le (A \ J) P
  have b := card_union_le ((A \ J) ∪ P) T
  have e := card_union_le (((A \ J) ∪ P) ∪ T) Q
  have q : Q.card ≤ d := used v
  have sj : (A \ J).card + J.card = A.card := card_sdiff_add_card_eq_card inter_subset_left
  change _ + J.card ≤ A.card+P.card+T.card+d
  omega
end Conformability
