import Conformability.RepartitionMatchings

namespace Conformability

open Finset
open scoped Classical

/-- Rename the existing colors, leaving the other labels empty. A prescribed
set of the same size as the odd classes becomes exactly the odd labels. -/
theorem prescribe_odd_labels {E L R C X : Type*} [Fintype E] [Fintype C] [Fintype X]
    (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (O : Finset X) (room : Fintype.card C ≤ Fintype.card X)
    (count : (∑ i, (requestClass c i).card % 2) = O.card) :
    ∃ (h : C ↪ X) (f : E → X), RequestMatching l r f ∧ (∀ e, f e = h (c e)) ∧
      (∀ j, (requestClass f j).card % 2 = 1 ↔ j ∈ O) ∧
      (∀ i, requestClass f (h i) = requestClass c i) ∧
      ∀ j ∉ Set.range h, requestClass f j = ∅ := by
  classical
  let S := univ.filter (fun i : C => (requestClass c i).card % 2 = 1)
  have size : S.card = O.card := by
    rw [← count,show S.card = ∑ i, (if (requestClass c i).card % 2 = 1 then 1 else 0) by
      rw [← card_filter]]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  let odd : S ≃ O := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using size)
  obtain ⟨even⟩ : Nonempty (↥Sᶜ ↪ ↥Oᶜ) := Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_coe,card_compl,size]; omega)
  let h (i : C) : X := if hi : i ∈ S then (odd ⟨i,hi⟩).val
    else (even ⟨i,mem_compl.mpr hi⟩).val
  have two (i : C) : h i ∈ O ↔ i ∈ S := by
    by_cases hi : i ∈ S
    · simp [h,hi]
    · simpa [h,hi] using (mem_compl.mp (even ⟨i,mem_compl.mpr hi⟩).property)
  have hinj : Function.Injective h := by
    intro i j he
    have same : i ∈ S ↔ j ∈ S := (two i).symm.trans (he ▸ two j)
    by_cases hi : i ∈ S
    · have hj := same.mp hi
      have hh : odd ⟨i,hi⟩ = odd ⟨j,hj⟩ := Subtype.ext (by simpa [h,hi,hj] using he)
      exact congrArg Subtype.val (odd.injective hh)
    · have hj := mt same.mpr hi
      have hh : even ⟨i,mem_compl.mpr hi⟩ = even ⟨j,mem_compl.mpr hj⟩ :=
        Subtype.ext (by simpa [h,hi,hj] using he)
      exact congrArg Subtype.val (even.injective hh)
  have cover {j : X} (hj : j ∈ O) : j ∈ Set.range h := by
    let i := odd.symm ⟨j,hj⟩
    refine ⟨i.val,?_⟩
    simp only [h,dite_eq_left i.property]
    exact congrArg Subtype.val (odd.apply_symm_apply ⟨j,hj⟩)
  let f := h ∘ c
  have original (i : C) : requestClass f (h i) = requestClass c i := by
    ext e
    simp [f,hinj.eq_iff]
  have unused (j : X) (miss : j ∉ Set.range h) : requestClass f j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    exact fun e he => miss ⟨c e,(mem_requestClass (c := f)).mp he⟩
  refine ⟨⟨h,hinj⟩,f,fun e e' eq => proper e e' (hinj eq),fun _ => rfl,?_,original,unused⟩
  intro j
  by_cases used : j ∈ Set.range h
  · obtain ⟨i,rfl⟩ := used
    rw [original,two]
    simp [S]
  · simp [unused j used,mt cover used]

end Conformability
