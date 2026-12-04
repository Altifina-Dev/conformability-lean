import Conformability.LargeExteriorFillers

/-! Legal names for exceptional groups, preserving previously prescribed pair and empty colors. -/

namespace Conformability

open Finset
open scoped Classical
open private row_choice from Conformability.LargeExteriorFillers

/-- Name every marked group before the two Hall matchings on the remaining
vertices. Previously prescribed group names are retained. The other names
avoid the prescribed names and the reserved colors on the opposite shore. -/
theorem name_marked_groups {C : Type*} [Fintype C] (R F reserved : Finset C)
    (forbid : C → Finset C) (m : ℕ) (sub : R ⊆ F)
    (fixed : ∀ i ∈ R, i ∉ forbid i ∧ i ∉ reserved)
    (rows : ∀ i ∈ F, i ∉ R → (forbid i).card≤m)
    (room : F.card+reserved.card+m ≤ Fintype.card C) :
    ∃ assign : ↥F ↪ C, (∀ i : F, i.val ∈ R → assign i=i.val) ∧
      ∀ i : F, assign i ∉ forbid i.val ∧ assign i ∉ reserved := by
  classical
  let L := F \ R
  let ok (i : L) := (R ∪ reserved ∪ forbid i.val)ᶜ
  obtain ⟨pick,keep⟩ := row_choice ok (by
    intro i
    have mem := mem_sdiff.mp i.property
    have b := rows i.val mem.1 mem.2
    have cut := card_union_le (R ∪ reserved) (forbid i.val)
    have cut' := card_union_le R reserved
    have count : L.card=F.card-R.card := card_sdiff_of_subset sub
    have sz := card_le_card sub
    rw [Fintype.card_coe,show (ok i).card=Fintype.card C-(R ∪ reserved ∪ forbid i.val).card from card_compl _]
    omega)
  have legal (i : L) : pick i ∉ R ∧ pick i ∉ reserved ∧ pick i ∉ forbid i.val := by
    simpa [ok,not_or,and_assoc] using keep i
  let label (i : F) := if h : i.val ∈ R then i.val else pick ⟨i.val,mem_sdiff.mpr ⟨i.property,h⟩⟩
  have inj : Function.Injective label := by
    intro i j eq
    by_cases im : i.val ∈ R <;> by_cases jm : j.val ∈ R
    · exact Subtype.ext (by simpa [label,im,jm] using eq)
    · let j' : L := ⟨j.val,mem_sdiff.mpr ⟨j.property,jm⟩⟩
      have e : i.val=pick j' := by simpa [label,im,jm,j'] using eq
      exact False.elim ((legal j').1 (e ▸ im))
    · let i' : L := ⟨i.val,mem_sdiff.mpr ⟨i.property,im⟩⟩
      have e : pick i'=j.val := by simpa [label,im,jm,i'] using eq
      exact False.elim ((legal i').1 (e.symm ▸ jm))
    · let i' : L := ⟨i.val,mem_sdiff.mpr ⟨i.property,im⟩⟩
      let j' : L := ⟨j.val,mem_sdiff.mpr ⟨j.property,jm⟩⟩
      have e : pick i'=pick j' := by simpa [label,im,jm,i',j'] using eq
      exact Subtype.ext (congrArg (fun z : L => z.val) (pick.injective e))
  refine ⟨⟨label,inj⟩,fun i h => by simp [label,h],fun i => ?_⟩
  by_cases im : i.val ∈ R
  · simpa [label,im] using fixed i.val im
  · let i' : L := ⟨i.val,mem_sdiff.mpr ⟨i.property,im⟩⟩
    have good := legal i'
    simpa [label,im,i'] using And.intro good.2.2 good.2.1

end Conformability
