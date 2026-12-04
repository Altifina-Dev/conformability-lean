import Conformability.Hall
import Conformability.BoundaryGroupSlots

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Assign each exterior vertex to a distinct pair of low inner vertices,
avoiding all its neighbors. The possible singleton labels already occupy
their own groups. -/
theorem exterior_group_choice {V X I : Type*} [Fintype V] [Fintype X] [Fintype I] {q : ℕ}
    (group : V → Fin q) (single : I ↪ Fin q) (Z : Finset V) (N : X → Finset V)
    (room : ∀ x, Fintype.card I+Z.card+(N x).card+Fintype.card X ≤ q) :
    ∃ assign : X ↪ Fin q, ∀ x, assign x ∉ Set.range single ∧
      (∀ v ∈ Z, group v ≠ assign x) ∧ ∀ v ∈ N x, group v ≠ assign x := by
  classical
  let row (x : X) := ((univ.map single ∪ Z.image group) ∪ (N x).image group)ᶜ
  have large (x : X) : Fintype.card X ≤ (row x).card := by
    have a := card_union_le (univ.map single) (Z.image group)
    have b := card_union_le (univ.map single ∪ Z.image group) ((N x).image group)
    have z := card_image_le (f := group) (s := Z)
    have n := card_image_le (f := group) (s := N x)
    have rx := room x
    simp only [card_map,card_univ] at a
    simpa only [row,card_compl,Fintype.card_fin] using
      (show Fintype.card X ≤ q-((univ.map single ∪ Z.image group) ∪ (N x).image group).card by omega)
  have hall (T : Finset X) : T.card ≤ (T.biUnion row).card := by
    rcases T.eq_empty_or_nonempty with h | ⟨x,hx⟩
    · simp [h]
    · exact T.card_le_univ.trans ((large x).trans (card_le_card (subset_biUnion_of_mem row hx)))
  obtain ⟨f,inj,allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  refine ⟨⟨f,inj⟩,fun x => ?_⟩
  have h := mem_compl.mp (allowed x)
  refine ⟨?_,?_,?_⟩
  · rintro ⟨i,hi⟩
    exact h (mem_union_left _ (mem_union_left _ (mem_map.mpr ⟨i,mem_univ _,hi⟩)))
  · intro v hv eq
    exact h (mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨v,hv,eq⟩)))
  · intro v hv eq
    exact h (mem_union_right _ (mem_image.mpr ⟨v,hv,eq⟩))

end Conformability
