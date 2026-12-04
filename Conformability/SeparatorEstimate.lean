import Conformability.RepresentativeSupply
namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz aug from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The separator bound with the actual graph, legal augmented class,
residual components and earlier edge set.  The integer ratios retain at
least the strength of the manuscript's 96/λ and 4/λ constants. -/
theorem separator_bound_with_representatives {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (i : Fin (D+1)) (X R : Finset V) (E : Set (Sym2 V)) (d : ℕ)
    (used : ∀ w, (univ.filter (fun r => s(w,r) ∈ E)).card ≤ d)
    (reps : DistinctRepresentatives G (augmentedClass c O i ∪ X) E R)
    (many : X.card + 2 ≤ R.card)
    (bar : 2*X.card+2 ≤ Fintype.card V - (augmentedClass c O i).card)
    (degree : ∀ x, G.degree x ≤ D) (order : Fintype.card V+1 ≤ 2*D)
    (room : D+1+deficiency G D ≤ Fintype.card V)
    (large : 7 ≤ sz c i) (margin : 8*d+40 ≤ (augmentedClass c O i).card)
    (gap : 4*Fintype.card V/(augmentedClass c O i).card+3 < sz c i) :
    X.card ≤ 96*Fintype.card V/(augmentedClass c O i).card +
      (4*Fintype.card V/(augmentedClass c O i).card)*(1+d) + d + 4 := by
  classical
  let W := augmentedClass c O i
  let Z := W ∪ X
  let I := cls c i
  let n := Fintype.card V
  let T := Z \ I
  let a := 96*n/W.card
  let b := 4*n/W.card
  change X.card ≤ a+b*(1+d)+d+4
  change 2*X.card+2 ≤ n-W.card at bar
  change 8*d+40 ≤ W.card at margin
  change b+3 < sz c i at gap
  change n+1 ≤ 2*D at order
  change D+1+deficiency G D ≤ n at room
  have pos : 0 < W.card := by omega
  have Iw : I ⊆ W := subset_union_left
  have iz : I ⊆ Z := Iw.trans subset_union_left
  have outside : ∀ r ∈ R, c r ≠ i := fun r hr eq =>
    reps.outside r hr (iz (mem_filter.mpr ⟨mem_univ _,eq⟩))
  let omitters := univ.filter (fun v => i ∈ O v)
  have sizeO : omitters.card ≤ 1 := by
    change (univ.filter (fun v => i ∈ O v)).card ≤ 1
    rw [hO.column]
    unfold evenClassIndicator
    omega
  have tsize : T.card ≤ X.card+1 := by
    have sub : T ⊆ X ∪ omitters := by
      intro r hr
      obtain ⟨rz,ri⟩ := mem_sdiff.mp hr
      rcases mem_union.mp rz with rw | rx
      · exact mem_union_right _ ((mem_union.mp rw).resolve_left ri)
      · exact mem_union_left _ rx
    exact (card_le_card sub).trans ((card_union_le X omitters).trans (Nat.add_le_add_left sizeO _))
  have cardW : W.card ≤ n := card_le_univ _
  let L := (univ.erase i) \ T.image (fun v => c v)
  have nL : W.card ≤ 2*L.card := by
    have s := card_le_card_sdiff_add_card (s := univ.erase i) (t := T.image (fun v => c v))
    have p := card_image_le (s := T) (f := fun v => c v)
    change (univ.erase i).card ≤ L.card + _ at s
    simp only [mem_univ,card_erase_of_mem,card_univ,Fintype.card_fin,Nat.add_sub_cancel] at s
    omega
  have find_j : ∃ j ∈ L, sz c j ≤ b := by
    by_contra! h
    have s : L.card*(b+1) ≤ n := calc
      _ = ∑ _ ∈ L, (b+1) := by simp
      _ ≤ ∑ j ∈ L, sz c j := sum_le_sum (fun j hj => by have := h j hj;omega)
      _ ≤ n := by
        change _ ≤ Fintype.card V
        rw [← sum_colorClassSize (fun v => c v)]
        exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have upper := Nat.mul_le_mul_right (b+1) nL
    have lower : 4*n < W.card*(b+1) := Nat.lt_mul_div_succ _ pos
    rw [Nat.mul_assoc] at upper
    omega
  obtain ⟨j,hj,hjb⟩ := find_j
  obtain ⟨jer,escape⟩ := mem_sdiff.mp hj
  have ij : i ≠ j := (mem_erase.mp jer).1.symm
  have avoidZ (w : V) (hw : w ∈ cls c j) : w ∉ Z := by
    intro wz
    have cw := (mem_filter.mp hw).2
    have nw : w ∉ I := fun q => ij ((mem_filter.mp q).2.symm.trans cw)
    exact escape (mem_image.mpr ⟨w,mem_sdiff.mpr ⟨wz,nw⟩,cw⟩)
  have gap' : aug c j+2 < aug c i := by
    unfold aug evenClassIndicator
    omega
  let B := R.filter (fun r => (replacementVertices c i r).card < 4)
  let cost (r : V) := (componentCell G Z E r).card + (D-G.degree r) + (repeatedNeighbors c i r).card
  have total : (∑ r ∈ B, cost r) ≤ 10*n := by
    have costR : (∑ r ∈ R, cost r) ≤ 10*n := by
      have cells := representative_component_budget reps
      have ds : (∑ r ∈ R, (D-G.degree r)) ≤ deficiency G D :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      have inc := repeated_neighbor_budget c hc i large degree (by omega)
      have incR : (∑ r ∈ R, (repeatedNeighbors c i r).card) ≤ ∑ r, (repeatedNeighbors c i r).card :=
        sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      change (∑ r ∈ R, (componentCell G Z E r).card) ≤ n at cells
      change _ ≤ 8*n at inc
      simp only [cost,sum_add_distrib]
      omega
    exact (sum_le_sum_of_subset_of_nonneg (filter_subset _ R) (fun _ _ _ => Nat.zero_le _)).trans costR
  have minCost (r : V) (hr : r ∈ B) : W.card ≤ 8 * cost r := by
    obtain ⟨rR,scarce⟩ := mem_filter.mp hr
    have bound := representative_degree_cost E c i r (reps.outside r rR) (used r)
    change G.degree r ≤ (componentCell G Z E r).card + T.card + d +
      (replacementVertices c i r).card + (repeatedNeighbors c i r).card at bound
    have := degree r
    dsimp [cost]
    omega
  have bad : B.card ≤ a := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    have h := sum_le_sum minCost
    simp only [sum_const,Nat.nsmul_eq_mul,← mul_sum] at h
    omega
  apply separator_bound_from_representatives c hc ij gap' R B X.card a b d many outside bad hjb
  · intro r hr good
    have : ¬ (replacementVertices c i r).card < 4 := fun z => good (mem_filter.mpr ⟨hr,z⟩)
    omega
  · intro w hw
    exact (representatives_avoided reps w (avoidZ w hw) (used w)).1
  · intro r hr
    exact (representatives_avoided reps r (reps.outside r hr) (used r)).2 hr
end Conformability
