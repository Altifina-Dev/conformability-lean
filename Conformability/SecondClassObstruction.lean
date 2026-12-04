import Conformability.SecondClassCount
import Conformability.SecondClassCells

/-! A second large color class is incompatible with a sufficiently large
bounded-separator obstruction. The estimate uses its actual residual components. -/

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private augmented_size from Conformability.Exchange

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

omit [DecidableRel G.Adj] in
theorem component_count_of_representatives {Z R : Finset V} {E : Set (Sym2 V)}
    (rep : DistinctRepresentatives G Z E R) :
    R.card ≤ Nat.card (requestGraph G Z E).ConnectedComponent := by
  classical
  let K := requestGraph G Z E
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let point (r : R) : {v : V // v ∉ Z} := ⟨r.val,rep.outside r.val r.property⟩
  let f (r : R) := K.connectedComponentMk (point r)
  have inj : Function.Injective f := by
    intro r s eq
    by_contra ne
    have d := rep.distinct _ r.property _ s.property (fun e => ne (Subtype.ext e))
    have reach : K.Reachable (point s) (point r) := ConnectedComponent.exact eq.symm
    have h₁ : r.val ∈ componentCell G Z E r.val :=
      mem_filter.mpr ⟨mem_univ _,(point r).property,(point r).property,.refl _⟩
    have h₂ : r.val ∈ componentCell G Z E s.val :=
      mem_filter.mpr ⟨mem_univ _,(point s).property,(point r).property,reach⟩
    exact Finset.disjoint_left.mp d h₁ h₂
  have bound := Fintype.card_le_of_injective f inj
  change R.card ≤ Nat.card K.ConnectedComponent
  rw [Nat.card_eq_fintype_card]
  simpa only [Fintype.card_coe] using bound

/-- Finite form of the second-large-class contradiction. If n ≤ h |Wj|,
a failed matching with this separator forces an explicit upper bound on n. -/
theorem order_bound_of_second_class {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    {i j : Fin (D+1)} (ij : i ≠ j) (X : Finset V) (E : Set (Sym2 V)) (d h : ℕ)
    (used : ∀ v, (univ.filter (fun w => s(v,w) ∈ E)).card ≤ d)
    (components : 2 ≤ Nat.card (requestGraph G (augmentedClass c O i ∪ X) E).ConnectedComponent)
    (large : 7 ≤ sz c i) (degree : ∀ v, G.degree v ≤ D) (order : Fintype.card V+1 ≤ 2*D)
    (room : D+1+deficiency G D ≤ Fintype.card V)
    (many : Fintype.card V ≤ h*(augmentedClass c O j).card)
    (margin : 2*(X.card+d+5) ≤ (augmentedClass c O j).card) :
    Fintype.card V ≤ 4*h^2*(40*h^2+X.card+1+2*d) := by
  classical
  let n := Fintype.card V
  let W := augmentedClass c O i
  let Wj := augmentedClass c O j
  let Z := W ∪ X
  let I := cls c i
  let J := cls c j
  let K := requestGraph G Z E
  let A := residualComponentVertices (G := G) Z E
  let t := D-(Z.card+d)
  let _ : Fintype K.ConnectedComponent := Fintype.ofFinite _
  let m := Fintype.card K.ConnectedComponent
  change n ≤ h*Wj.card at many
  change 2*(X.card+d+5) ≤ Wj.card at margin
  change n+1 ≤ 2*D at order
  change D+1+deficiency G D ≤ n at room
  have cres : 2 ≤ m := by simpa [m,← Nat.card_eq_fintype_card] using components
  have full := two_augmented_class_budget c hc hO ij room
  change W.card+Wj.card+D+deficiency G D ≤ n+5 at full
  have boundZ : Z.card ≤ W.card+X.card := card_union_le _ _
  have gap : deficiency G D < t := by dsimp [t];omega
  have kt : Wj.card ≤ 2*t := by dsimp [t];omega
  have tpos : 0 < t := by omega
  have eqt : t+Z.card+d=D := by dsimp [t];omega
  let col := univ.filter (fun v => i ∈ O v)
  have sizeCol : col.card ≤ 1 := by
    change (univ.filter (fun v => i ∈ O v)).card ≤ 1
    rw [hO.column]
    exact Nat.sub_le _ _
  have extZ : (Z \ I).card ≤ X.card+1 := by
    have sub : Z \ I ⊆ X ∪ col := by
      intro r hr
      obtain ⟨rz,ri⟩ := mem_sdiff.mp hr
      rcases mem_union.mp rz with rw | rx
      · exact mem_union_right _ ((mem_union.mp rw).resolve_left ri)
      · exact mem_union_left _ rx
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left sizeCol _))
  have jsize : Wj.card ≤ J.card+1 := by
    have eq : Wj.card = J.card+evenClassIndicator J.card := augmented_size c hO j
    unfold evenClassIndicator at eq
    omega
  have jz : (J ∩ Z).card ≤ X.card+1 := by
    apply le_trans (card_le_card (t := Z \ I) _) extZ
    intro r hr
    obtain ⟨rj,rz⟩ := mem_inter.mp hr
    exact mem_sdiff.mpr ⟨rz,fun ri => ij ((mem_filter.mp ri).2.symm.trans (mem_filter.mp rj).2)⟩
  have part := component_cells_partition (G := G) Z E
  have dis : ((univ : Finset K.ConnectedComponent) : Set K.ConnectedComponent).PairwiseDisjoint A :=
    fun _ _ _ _ ne => part.2.1 _ _ ne
  have cover : univ.biUnion A = Zᶜ := by
    ext v
    exact ⟨fun h => by obtain ⟨C,_,hv⟩ := mem_biUnion.mp h; exact (part.1 C).2 hv,
      fun h => by obtain ⟨C,hC⟩ := part.2.2 v h; exact mem_biUnion.mpr ⟨C,mem_univ _,hC⟩⟩
  have small (C : K.ConnectedComponent) : t < (A C).card :=
    residual_component_gt_of_deficiency used gap C
  have amass : ∑ C, (A C).card = n-Z.card := by
    rw [← card_biUnion dis,cover,card_compl]
  have mt : m*t ≤ n := calc
    _ = ∑ _ : K.ConnectedComponent, t := by simp [m]
    _ ≤ ∑ C, (A C).card := sum_le_sum (fun C _ => (small C).le)
    _ ≤ _ := by omega
  have msmall : m ≤ 2*h := by
    apply Nat.le_of_mul_le_mul_right _ tpos
    calc
      m*t ≤ n := mt
      _ ≤ h*Wj.card := many
      _ ≤ h*(2*t) := Nat.mul_le_mul_left _ kt
      _ = _ := by ring
  let p (C : K.ConnectedComponent) := (A C ∩ J).card
  have pne : (univ : Finset K.ConnectedComponent).Nonempty := card_pos.mp (by simpa [m] using
    (show 0 < m by omega))
  obtain ⟨C,_,maxC⟩ := exists_max_image univ p pne
  have jmass : ∑ C', p C' = (J \ Z).card := by
    have dp : ((univ : Finset K.ConnectedComponent) : Set K.ConnectedComponent).PairwiseDisjoint (fun C' => A C' ∩ J) :=
      fun x _ y _ ne => (part.2.1 x y ne).mono inter_subset_left inter_subset_left
    change (∑ C', (A C' ∩ J).card) = _
    rw [← card_biUnion dp]
    congr 1
    ext v
    constructor
    · intro hv
      obtain ⟨a,_,hv⟩ := mem_biUnion.mp hv
      obtain ⟨ha,hj⟩ := mem_inter.mp hv
      exact mem_sdiff.mpr ⟨hj,mem_compl.mp ((part.1 a).2 ha)⟩
    · intro hv
      obtain ⟨hj,hz⟩ := mem_sdiff.mp hv
      obtain ⟨a,ha⟩ := part.2.2 v (mem_compl.mpr hz)
      exact mem_biUnion.mpr ⟨a,mem_univ _,mem_inter.mpr ⟨ha,hj⟩⟩
  have jbig : Wj.card ≤ 2*(J \ Z).card := by
    have := card_inter_add_card_sdiff J Z
    omega
  have jm : (J \ Z).card ≤ m * p C := by
    rw [← jmass]
    simpa [m] using sum_le_sum (s := univ) (fun C' hc' => maxC C' hc')
  have dens : n ≤ 4*h^2*p C := calc
    n ≤ h*Wj.card := many
    _ ≤ h*(2*(J \ Z).card) := Nat.mul_le_mul_left _ jbig
    _ ≤ h*(2*(m*p C)) := by gcongr
    _ ≤ h*(2*((2*h)*p C)) := by gcongr
    _ = _ := by ring
  obtain ⟨C',ne⟩ : ∃ C' : K.ConnectedComponent, C' ≠ C := by
    by_contra! h
    have cl : (univ : Finset K.ConnectedComponent) = {C} := by ext x; simp [h x]
    have b := congrArg Finset.card cl
    simp at b
    omega
  have sizes : (A C).card + (A C').card ≤ n-Z.card := by
    rw [← card_union_of_disjoint (part.2.1 C C' ne.symm)]
    have sub : A C ∪ A C' ⊆ Zᶜ := union_subset (part.1 _).2 (part.1 _).2
    exact (card_le_card sub).trans_eq (card_compl Z)
  have maxA : (A C).card ≤ D+d := by
    have := small C'
    have nz : Z.card ≤ n := card_le_univ _
    omega
  let cost (v : V) := (classNeighbors c v i).card + (D-G.degree v)
  have per (v : V) (hv : v ∈ A C ∩ J) : p C ≤ (X.card+1+2*d) + cost v := by
    obtain ⟨ha,hj⟩ := mem_inter.mp hv
    have b := second_class_component_degree used c i j C ha (mem_filter.mp hj).2
    change G.degree v+p C ≤ (A C).card+(classNeighbors c v i).card+(Z \ I).card+d at b
    have := degree v
    dsimp [cost]
    omega
  have allcost : (∑ v ∈ A C ∩ J, cost v) ≤ 10*n :=
    (sum_le_sum_of_subset_of_nonneg (inter_subset_right (s₁ := A C) (s₂ := J))
      (fun _ _ _ => Nat.zero_le _)).trans (second_class_incidence_budget c hc large degree (by omega) (by omega))
  have pc := sum_le_sum per
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib] at pc
  change p C*p C ≤ p C*(X.card+1+2*d) + ∑ v ∈ A C ∩ J, cost v at pc
  have bound : p C*p C ≤ p C*(40*h^2+X.card+1+2*d) := by
    nlinarith [Nat.mul_le_mul_left 10 dens]
  have npos : 0 < n := by omega
  have ppos : 0 < p C := by by_contra! h;rw [show p C=0 by omega,mul_zero] at dens;omega
  exact dens.trans (Nat.mul_le_mul_left _ (Nat.le_of_mul_le_mul_left bound ppos))
end Conformability
