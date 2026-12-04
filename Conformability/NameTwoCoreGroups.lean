import Conformability.NearShoreGroups
import Conformability.NameMarkedGroups
import Conformability.CrossingGroupNames
import Conformability.OriginalBoundaryGroups

/-! Legal vertex colors for the two dense shores of §4.3. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V W C : Type*} [Fintype V] [Fintype W] [Fintype C]

omit [Fintype C] in
private theorem fiber_two {J : SimpleGraph V} {Z : Finset V} {P E : Finset C} {ban : V → Finset C}
    (g : PrescribedShoreGroups J Z P E ban) (i : C) : (univ.filter (fun v => g.vertex v=i)).card≤2 := by
  change boundaryGroupSize (fun v => g.vertex v) i≤2
  rw [g.size];split
  · omega
  · split <;> omega

set_option maxHeartbeats 1300000 in
/-- Simultaneous legal shore colors, retaining every prescribed pair or
empty inner class. Outer classes all have at most two vertices. -/
theorem name_two_core_groups (G : SimpleGraph (V ⊕ W)) (Z : Finset V) (Y : Finset W)
    (P E P' E' : Finset C) (A : V → Finset C) (B : W → Finset C)
    (f : PrescribedShoreGroups (shoreGraph G) Z P E A)
    (g : PrescribedShoreGroups (exteriorGraph G) Y P' E' (fun _ => ∅))
    (a M k : ℕ) (sm : a≤M)
    (rowV : ∀ v, (A v).card≤M) (rowW : ∀ w, (B w).card≤M)
    (lowV : ∀ v ∉ Z, (A v).card≤a) (lowW : ∀ w ∉ Y, (B w).card≤a)
    (colV : ∀ i, (univ.filter (fun v => i ∈ A v)).card≤k)
    (colW : ∀ i, (univ.filter (fun w => i ∈ B w)).card≤k)
    (crossV : ∀ v, (univ.filter (fun w => G.Adj (.inl v) (.inr w))).card≤M)
    (crossW : ∀ w, (univ.filter (fun v => G.Adj (.inl v) (.inr w))).card≤M)
    (ordinaryV : ∀ v ∉ Z, (univ.filter (fun w => G.Adj (.inl v) (.inr w))).card≤a)
    (ordinaryW : ∀ w ∉ Y, (univ.filter (fun v => G.Adj (.inl v) (.inr w))).card≤a)
    (room : 4*a+k+(M+a)+P.card+E.card+Z.card+Y.card<Fintype.card C) :
    ∃ c : G.Coloring C, (∀ v, c (.inl v) ∉ A v) ∧ (∀ w, c (.inr w) ∉ B w) ∧
      (∀ i, boundaryGroupSize (fun v => c (.inl v)) i = if i ∈ P then 2 else if i ∈ E then 0 else 1) ∧
      ∀ i, boundaryGroupSize (fun w => c (.inr w)) i ≤ 2 := by
  classical
  let R := P ∪ E
  let F := R ∪ Z.image (fun v => f.vertex v)
  let T := Y.image (fun w => g.vertex w)
  let bagV (i : C) := univ.filter (fun v => f.vertex v=i)
  let bagW (i : C) := univ.filter (fun w => g.vertex w=i)
  let forbidV (i : C) := (bagV i).biUnion A
  let forbidW (i : C) := (bagW i).biUnion B
  have sizeF : F.card≤P.card+E.card+Z.card := (card_union_le ..).trans (Nat.add_le_add (card_union_le ..) card_image_le)
  have sizeT : T.card≤Y.card := card_image_le
  have sub : R ⊆ F := subset_union_left
  have fixed (i) (hi : i ∈ R) : i ∉ forbidV i := by
    intro hit
    obtain ⟨v,hv,hitV⟩ := mem_biUnion.mp hit
    exact f.legal i hi v (mem_filter.mp hv).2 hitV
  have bv (i) : (forbidV i).card≤M+a :=
    shore_group_union_bound _ Z A a M sm (fiber_two f i) (f.high i) rowV lowV
  have bw (i) : (forbidW i).card≤M+a :=
    shore_group_union_bound _ Y B a M sm (fiber_two g i) (g.high i) rowW lowW
  obtain ⟨p,keep,goodP⟩ := name_marked_groups R F ∅ forbidV (M+a) sub
    (fun i hi => ⟨fixed i hi,notMem_empty _⟩) (fun i _ _ => bv i) (by rw [card_empty];omega)
  let used := univ.map p
  have usedSize : used.card=F.card := by simp [used]
  obtain ⟨s,_,goodS⟩ := name_marked_groups ∅ T used forbidW (M+a) (empty_subset _) (by simp)
    (fun i _ _ => bw i) (by omega)
  have lowF (v) (lv : f.vertex v ∉ F) : v ∉ Z := fun vz => lv (mem_union_right _ (mem_image_of_mem _ vz))
  have lowT (w) (lv : g.vertex w ∉ T) : w ∉ Y := fun wy => lv (mem_image_of_mem _ wy)
  let adj (v : V) (w : W) := G.Adj (.inl v) (.inr w)
  obtain ⟨l,r,old,_,left,right,across⟩ := name_both_shores adj (fun v => f.vertex v) (fun w => g.vertex w)
    F T p s A B a a k (M+a) rfl rfl (fun i _ => fiber_two f i) (fun i _ => fiber_two g i)
    (fun i v vi hit => (goodP i).1 (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,vi⟩,hit⟩))
    (fun j w wj hit => (goodS j).1 (mem_biUnion.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,wj⟩,hit⟩))
    (fun i j _ _ _ _ _ eq => (goodS j).2 (mem_map.mpr ⟨i,mem_univ _,eq⟩))
    (fun v h => lowV v (lowF v h)) (fun w h => lowW w (lowT w h))
    (fun v h => ordinaryV v (lowF v h)) (fun w h => ordinaryW w (lowT w h))
    colV colW (fun i => shore_group_crossing_bound (fun w v => adj v w) _ Z i a M sm
      (fiber_two f i) (f.high i) crossV ordinaryV) (fun j => shore_group_crossing_bound adj _ Y j a M sm
      (fiber_two g j) (g.high j) crossW ordinaryW) (by omega) (by omega)
  let c : G.Coloring C := ⟨Sum.elim (fun v => l (f.vertex v)) (fun w => r (g.vertex w)),by
    rintro (v|w) (v'|w') h
    · exact l.injective.ne (f.vertex.valid h)
    · exact across v w' h
    · exact (across v' w h.symm).symm
    · exact r.injective.ne (g.vertex.valid h)⟩
  have stays (i) (hi : i ∈ R) : l i=i := (old ⟨i,sub hi⟩).trans (keep ⟨i,sub hi⟩ hi)
  have fiberL (i) : boundaryGroupSize (fun v => c (.inl v)) i=boundaryGroupSize (fun v => f.vertex v) (l.symm i) := by
    apply congrArg Finset.card; ext v
    simp only [mem_filter,mem_univ,true_and]
    exact (l.eq_symm_apply).symm
  have fiberR (i) : boundaryGroupSize (fun w => c (.inr w)) i=boundaryGroupSize (fun w => g.vertex w) (r.symm i) := by
    apply congrArg Finset.card; ext w
    simp only [mem_filter,mem_univ,true_and]
    exact (r.eq_symm_apply).symm
  refine ⟨c,left,right,fun i => ?_,fun i => (fiberR i).le.trans (fiber_two g _)⟩
  rw [fiberL,f.size]
  by_cases inside : i ∈ R
  · rw [show l.symm i=i from l.symm_apply_eq.mpr (stays i inside).symm]
  · have off : l.symm i ∉ R := by
      intro member
      have eq := stays (l.symm i) member
      rw [l.apply_symm_apply] at eq
      exact inside (eq.symm ▸ member)
    have h := not_or.mp (fun h => inside (mem_union.mpr h))
    have h' := not_or.mp (fun h => off (mem_union.mpr h))
    simp [h.1,h.2,h'.1,h'.2]

end Conformability
