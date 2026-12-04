import Conformability.LargeExteriorFillers

/-! Distinct allowed colors for high vertices on both shores of a boundary. -/

namespace Conformability

open Finset
open scoped Classical
open private row_choice from Conformability.LargeExteriorFillers

private noncomputable def imageEquiv {A C : Type*} [Fintype A] (f : A ↪ C) : A ≃ ↥(univ.map f) :=
  Equiv.ofBijective (fun a => (⟨f a,mem_map.mpr ⟨a,mem_univ _,rfl⟩⟩ : ↥(univ.map f))) ⟨
    fun _ _ h => f.injective (congrArg Subtype.val h),
    fun y => by obtain ⟨a,_,eq⟩ := mem_map.mp y.property; exact ⟨a,Subtype.ext eq⟩⟩

/-- Every high vertex obtains a distinct color avoiding its boundary and
high–high edge colors. The inverses index the centers by their actual labels. -/
theorem distinct_high_labels {S U C : Type*} [Fintype C]
    (A : Finset S) (B : Finset U) (ban : S ⊕ U → Finset C)
    (inner : ∀ a ∈ A, A.card+B.card+(ban (.inl a)).card ≤ Fintype.card C)
    (outer : ∀ b ∈ B, A.card+B.card+(ban (.inr b)).card ≤ Fintype.card C) :
    ∃ I O : Finset C, Disjoint I O ∧ ∃ (e : ↥I ≃ ↥A) (f : ↥O ≃ ↥B),
      (∀ i, i.val ∉ ban (.inl (e i).val)) ∧ (∀ i, i.val ∉ ban (.inr (f i).val)) ∧
      I.card=A.card ∧ O.card=B.card := by
  classical
  let rows (z : ↥A ⊕ ↥B) := (ban (z.elim (fun a => .inl a.val) (fun b => .inr b.val)))ᶜ
  obtain ⟨labels,allowed⟩ := row_choice rows (fun z => by
    rcases z with a | b
    · have h := inner a.val a.property
      change Fintype.card (↥A ⊕ ↥B) ≤ (ban (.inl a.val))ᶜ.card
      simp only [Fintype.card_sum,Fintype.card_coe,card_compl]; omega
    · have h := outer b.val b.property
      change Fintype.card (↥A ⊕ ↥B) ≤ (ban (.inr b.val))ᶜ.card
      simp only [Fintype.card_sum,Fintype.card_coe,card_compl]; omega)
  let left : ↥A ↪ C := ⟨fun a => labels (.inl a),fun _ _ h => Sum.inl.inj (labels.injective h)⟩
  let right : ↥B ↪ C := ⟨fun b => labels (.inr b),fun _ _ h => Sum.inr.inj (labels.injective h)⟩
  let e := imageEquiv left
  let f := imageEquiv right
  refine ⟨univ.map left,univ.map right,?_,e.symm,f.symm,?_,?_,by simp,by simp⟩
  · apply disjoint_left.mpr
    intro i hi ho
    obtain ⟨a,_,ha⟩ := mem_map.mp hi
    obtain ⟨b,_,hb⟩ := mem_map.mp ho
    have same : Sum.inl a = Sum.inr b := labels.injective (ha.trans hb.symm)
    cases same
  · intro i
    obtain ⟨a,rfl⟩ := e.surjective i
    rw [e.symm_apply_apply]
    exact mem_compl.mp (allowed (.inl a))
  · intro i
    obtain ⟨b,rfl⟩ := f.surjective i
    rw [f.symm_apply_apply]
    exact mem_compl.mp (allowed (.inr b))

end Conformability
