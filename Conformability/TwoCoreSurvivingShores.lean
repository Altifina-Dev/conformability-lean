import Conformability.MinimizeBetweenCores

/-! Identification of the two remaining graphs and every original private omission after the constrained split. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def exceptionalInner (S B : Finset V) := univ.filter (fun v : ↥(S : Set V) => v.val ∉ B)
noncomputable def exceptionalOuter (S A : Finset V) := univ.filter (fun v : CoreOutside S => v.val ∉ A)

private noncomputable abbrev remainingShore {Y : Type*} [Fintype Y] (F : Finset Y) := Fᶜ

private theorem removed_plus_remaining {Y : Type*} [Fintype Y] (F : Finset Y) : F.card+(remainingShore F).card=Fintype.card Y := card_add_card_compl F

omit [Fintype V] in
private theorem inner_rest_mem (S B : Finset V) (x : ↥(S : Set V)) : x ∈ (remainingShore (exceptionalInner S B)) ↔ x.val ∈ B := by
  simp [remainingShore,exceptionalInner]

private theorem outer_rest_mem (S A : Finset V) (x : CoreOutside S) : x ∈ (remainingShore (exceptionalOuter S A)) ↔ x.val ∈ A := by
  simp [remainingShore,exceptionalOuter]

private def innerRestEquiv (S B : Finset V) (sub : B ⊆ S) : ↥(remainingShore (exceptionalInner S B)) ≃ B where
  toFun x := ⟨x.val.val,(inner_rest_mem S B x.val).mp x.property⟩
  invFun x := ⟨⟨x.val,sub x.property⟩,(inner_rest_mem S B _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def outerRestEquiv (S A : Finset V) (dis : Disjoint A S) : ↥(remainingShore (exceptionalOuter S A)) ≃ A where
  toFun x := ⟨x.val.val,(outer_rest_mem S A x.val).mp x.property⟩
  invFun x := ⟨⟨x.val,disjoint_left.mp dis x.property⟩,(outer_rest_mem S A _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem two_core_split_cardinals (S A B : Finset V) (bs : B ⊆ S) (as' : Disjoint A S) :
    Fintype.card ↥(remainingShore (exceptionalInner S B))=B.card ∧ Fintype.card ↥(remainingShore (exceptionalOuter S A))=A.card ∧
      (exceptionalInner S B).card+B.card=S.card ∧ (exceptionalOuter S A).card+A.card=Fintype.card (CoreOutside S) := by
  have bi := (Fintype.card_congr (innerRestEquiv S B bs)).trans (Fintype.card_coe _)
  have ao := (Fintype.card_congr (outerRestEquiv S A as')).trans (Fintype.card_coe _)
  refine ⟨bi,ao,?_,?_⟩
  · have eq := removed_plus_remaining (exceptionalInner S B)
    rw [Fintype.card_coe] at bi
    rw [show Fintype.card ↥(S : Set V)=S.card from Fintype.card_coe S] at eq
    omega
  · have eq := removed_plus_remaining (exceptionalOuter S A)
    rw [Fintype.card_coe] at ao
    omega

theorem two_core_surviving_degrees (G : SimpleGraph V) [DecidableRel G.Adj] (S A B : Finset V)
    (bs : B ⊆ S) (as' : Disjoint A S) (D a : ℕ)
    (denseA : ∀ v ∈ A, D≤degreeInto G A v+a) (denseB : ∀ v ∈ B, D≤degreeInto G B v+a) :
    (∀ x, D≤(afterStars (shoreGraph (coreSplitGraph G S)) (exceptionalInner S B)).degree x+a) ∧
      (∀ x, D≤(afterStars (exteriorGraph (coreSplitGraph G S)) (exceptionalOuter S A)).degree x+a) := by
  let i : afterStars (shoreGraph (coreSplitGraph G S)) (exceptionalInner S B) ≃g G.induce (B : Set V) :=
    ⟨innerRestEquiv S B bs,Iff.rfl⟩
  let j : afterStars (exteriorGraph (coreSplitGraph G S)) (exceptionalOuter S A) ≃g G.induce (A : Set V) :=
    ⟨outerRestEquiv S A as',Iff.rfl⟩
  constructor
  · intro x
    have eq := (i.degree_eq x).symm.trans (degreeInto_induce G B (i x))
    exact (denseB _ (i x).property).trans (Nat.add_le_add_right (eq.symm.trans (core_degree_instance_eq _ _)).le a)
  · intro x
    have eq := (j.degree_eq x).symm.trans (degreeInto_induce G A (j x))
    exact (denseA _ (j x).property).trans (Nat.add_le_add_right (eq.symm.trans (core_degree_instance_eq _ _)).le a)

theorem outer_private_preserved (G : SimpleGraph V) [DecidableRel G.Adj] (S A : Finset V)
    (dis : Disjoint A S) (D : ℕ) :
    (∑ x : ↥(remainingShore (exceptionalOuter S A)), (D-(coreSplitGraph G S).degree (.inr x.val))) = ∑ v ∈ A,(D-G.degree v) ∧
      (univ.filter (fun x : ↥(remainingShore (exceptionalOuter S A)) => 0<D-(coreSplitGraph G S).degree (.inr x.val))).card =
        (A.filter (fun v => G.degree v<D)).card := by
  classical
  let j : coreSplitGraph G S ≃g G := ⟨coreSplitEquiv S,Iff.rfl⟩
  let e := outerRestEquiv S A dis
  have degree (x : ↥(remainingShore (exceptionalOuter S A))) : (coreSplitGraph G S).degree (.inr x.val)=G.degree (e x).val :=
    (core_degree_instance_eq _ _).trans (j.degree_eq (.inr x.val)).symm
  constructor
  · calc _ = ∑ v : A, (D-G.degree v.val) := Fintype.sum_equiv e _ _ (fun x => congrArg (D-·) (degree x))
         _ = _ := sum_bij (fun v _ => v.val) (fun v _ => v.property) (fun _ _ _ _ eq => Subtype.ext eq)
           (fun v hv => ⟨⟨v,hv⟩,mem_univ _,rfl⟩) (fun _ _ => rfl)
  · apply card_bij (fun x _ => (e x).val)
    · intro x hx
      have pos := (mem_filter.mp hx).2
      have eq := degree x
      exact mem_filter.mpr ⟨(e x).property,by omega⟩
    · intro x _ y _ eq; exact e.injective (Subtype.ext eq)
    · intro v hv
      let z : A := ⟨v,(mem_filter.mp hv).1⟩
      obtain ⟨x,hx⟩ := e.surjective z
      have deg := degree x
      rw [hx] at deg
      have lt := (mem_filter.mp hv).2
      refine ⟨x,mem_filter.mpr ⟨mem_univ _,?_⟩,congrArg Subtype.val hx⟩
      change _=G.degree v at deg
      omega

end Conformability
