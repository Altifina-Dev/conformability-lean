import Conformability.FinishShoreNames

/-! Naming the two sets of groups successively, while avoiding every actual crossing adjacency. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V W I J C : Type*} [Fintype V] [Fintype W] [Fintype I] [Fintype J] [Fintype C]

noncomputable def occupiedAcross (R : V → W → Prop) (g : W → J) (e : J ↪ C) (A : Finset J) (v : V) :=
  ((univ.filter (fun w => R v w ∧ g w ∈ A)).image (fun w => e (g w)))

omit [Fintype V] [Fintype J] [Fintype C] in
private theorem occupied_iff (R : V → W → Prop) (g : W → J) (e : J ↪ C) (A : Finset J) (v : V) (i : C) :
    i ∈ occupiedAcross R g e A v ↔ ∃ w, R v w ∧ g w ∈ A ∧ e (g w)=i := by
  simp only [occupiedAcross,mem_image,mem_filter,mem_univ,true_and,and_assoc]

private theorem complete_against_names (R : V → W → Prop) (f : V → I) (g : W → J)
    (F : Finset I) (fixed : ↥F ↪ C) (e : J ↪ C) (T : Finset J)
    (ban : V → Finset C) (a t k m : ℕ) (size : Fintype.card I=Fintype.card C)
    (pairs : ∀ i ∉ F, (univ.filter (fun v => f v=i)).card ≤ 2)
    (old : ∀ i : F, ∀ v, f v=i.val → fixed i ∉ ban v)
    (cross : ∀ i : F, ∀ v w, f v=i.val → g w ∈ T → R v w → fixed i ≠ e (g w))
    (rows : ∀ v, f v ∉ F → (ban v).card ≤ a)
    (cut : ∀ v, f v ∉ F → (univ.filter (fun w => R v w)).card ≤ t)
    (cols : ∀ c, (univ.filter (fun v => c ∈ ban v)).card ≤ k)
    (saw : ∀ j, (univ.filter (fun v => ∃ w, g w=j ∧ R v w)).card ≤ m)
    (room : 2*(a+t)+(k+m)+F.card < Fintype.card C) :
    ∃ assign : I ≃ C, (∀ i : F, assign i.val=fixed i) ∧ (∀ v, assign (f v) ∉ ban v) ∧
      ∀ v w, g w ∈ T → R v w → assign (f v) ≠ e (g w) := by
  classical
  let B v := ban v ∪ occupiedAcross R g e T v
  have allowed (i : F) (v : V) (fv : f v=i.val) : fixed i ∉ B v := by
    intro hit
    rcases mem_union.mp hit with localHit|other
    · exact old i v fv localHit
    · obtain ⟨w,adj,inT,eq⟩ := (occupied_iff ..).mp other
      exact cross i v w fv inT adj eq.symm
  have row (v) (lv : f v ∉ F) : (B v).card ≤ a+t := by
    have small : (occupiedAcross R g e T v).card ≤ (univ.filter (fun w => R v w)).card := card_image_le.trans
      (card_le_card (fun w hw => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2.1⟩))
    exact (card_union_le ..).trans (Nat.add_le_add (rows v lv) (small.trans (cut v lv)))
  have col (i : C) : (univ.filter (fun v => f v ∉ F ∧ i ∈ B v)).card ≤ k+m := by
    let L := univ.filter (fun v => i ∈ ban v)
    let X := univ.filter (fun v => i ∈ occupiedAcross R g e T v)
    have cover : univ.filter (fun v => f v ∉ F ∧ i ∈ B v) ⊆ L ∪ X := by
      intro v hv
      rcases mem_union.mp (mem_filter.mp hv).2.2 with h|h
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
    have small : X.card ≤ m := by
      by_cases existsGroup : ∃ j, e j=i
      · obtain ⟨j,hj⟩ := existsGroup
        apply (card_le_card ?_).trans (saw j)
        intro v hv
        obtain ⟨w,adj,_,eq⟩ := (occupied_iff ..).mp (mem_filter.mp hv).2
        exact mem_filter.mpr ⟨mem_univ _,w,e.injective (eq.trans hj.symm),adj⟩
      · have empty : X=∅ := eq_empty_iff_forall_notMem.mpr (fun x hx => by
          obtain ⟨w,_,_,eq⟩ := (occupied_iff ..).mp (mem_filter.mp hx).2
          exact existsGroup ⟨_,eq⟩)
        simp [empty]
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add (cols i) small))
  obtain ⟨assign,keep,good⟩ := finish_shore_names f F fixed B (a+t) (k+m) size pairs allowed row col room
  refine ⟨assign,keep,fun v hit => good v (mem_union_left _ hit),fun v w inT adj eq => ?_⟩
  exact good v (mem_union_right _ ((occupied_iff ..).mpr ⟨w,adj,inT,eq.symm⟩))

/-- The two shores may be colored in succession. Initially fixed names are
distinct across every crossing edge joining two fixed groups. All subsequent
steps respect every preassigned name, local list, and crossing edge. -/
theorem name_both_shores (R : V → W → Prop) (f : V → I) (g : W → J)
    (F : Finset I) (T : Finset J) (p : ↥F ↪ C) (s : ↥T ↪ C)
    (A : V → Finset C) (B : W → Finset C) (a t k m : ℕ)
    (sizeI : Fintype.card I=Fintype.card C) (sizeJ : Fintype.card J=Fintype.card C)
    (pairsI : ∀ i ∉ F, (univ.filter (fun v => f v=i)).card ≤ 2)
    (pairsJ : ∀ j ∉ T, (univ.filter (fun w => g w=j)).card ≤ 2)
    (legalI : ∀ i : F, ∀ v, f v=i.val → p i ∉ A v) (legalJ : ∀ j : T, ∀ w, g w=j.val → s j ∉ B w)
    (fixedCross : ∀ i : F, ∀ j : T, ∀ v w, f v=i.val → g w=j.val → R v w → p i ≠ s j)
    (rowsI : ∀ v, f v ∉ F → (A v).card ≤ a) (rowsJ : ∀ w, g w ∉ T → (B w).card ≤ a)
    (cutI : ∀ v, f v ∉ F → (univ.filter (R v)).card ≤ t)
    (cutJ : ∀ w, g w ∉ T → (univ.filter (fun v => R v w)).card ≤ t)
    (colsI : ∀ c, (univ.filter (fun v => c ∈ A v)).card ≤ k) (colsJ : ∀ c, (univ.filter (fun w => c ∈ B w)).card ≤ k)
    (sawI : ∀ i, (univ.filter (fun w => ∃ v, f v=i ∧ R v w)).card ≤ m)
    (sawJ : ∀ j, (univ.filter (fun v => ∃ w, g w=j ∧ R v w)).card ≤ m)
    (roomI : 2*(a+t)+(k+m)+F.card < Fintype.card C) (roomJ : 2*(a+t)+(k+m)+T.card < Fintype.card C) :
    ∃ (lhs : I ≃ C) (rhs : J ≃ C), (∀ i : F, lhs i.val=p i) ∧ (∀ j : T, rhs j.val=s j) ∧
      (∀ v, lhs (f v) ∉ A v) ∧ (∀ w, rhs (g w) ∉ B w) ∧ ∀ v w, R v w → lhs (f v) ≠ rhs (g w) := by
  classical
  let l : ↥T ⊕ {j : J // j ∉ T} ≃ J := Equiv.sumCompl (fun j => j ∈ T)
  let r : Set.range s ⊕ {c : C // c ∉ Set.range s} ≃ C := Equiv.sumCompl (fun c => c ∈ Set.range s)
  let z := Equiv.ofInjective s s.injective
  have cl := Fintype.card_congr l
  have cr := Fintype.card_congr r
  rw [Fintype.card_sum] at cl cr
  have cz := Fintype.card_congr z
  let other : {j : J // j ∉ T} ≃ {c : C // c ∉ Set.range s} := Fintype.equivOfCardEq (by omega)
  let e := l.symm.trans ((z.sumCongr other).trans r)
  have keeps (j : T) : e j.val=s j := by
    change (r ((z.sumCongr other) (l.symm j.val)))=_
    rw [show l.symm j.val=.inl j from l.symm_apply_eq.mpr rfl]
    rfl
  obtain ⟨lhs,keep,allowed,across⟩ := complete_against_names R f g F p e.toEmbedding T A a t k m sizeI pairsI legalI
    (by intro i v w eq mem adj; rw [show e.toEmbedding (g w)=s ⟨g w,mem⟩ from keeps ⟨_,mem⟩]
        exact fixedCross i ⟨_,mem⟩ v w eq rfl adj) rowsI cutI colsI sawJ roomI
  obtain ⟨rhs,keep',allowed',cross⟩ := complete_against_names (fun w v => R v w) g f T s lhs.toEmbedding univ
    B a t k m sizeJ pairsJ legalJ (by
      intro j w v eq _ adj
      have h := across v w (eq ▸ j.property) adj
      rw [show e.toEmbedding (g w)=s j by rw [eq]; exact keeps j] at h
      exact h.symm) rowsJ cutJ colsJ sawI roomJ
  exact ⟨lhs,rhs,keep,keep',allowed,allowed',fun v w adj => (cross w v (mem_univ _) adj).symm⟩

end Conformability
