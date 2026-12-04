import Conformability.LabelBoundaryGroups
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Conformability

open Finset
open scoped Classical

variable {V K C : Type*} [Fintype V]

/-- Every label used at a vertex of the group is forbidden to the group. -/
noncomputable def groupExclusions (group : V → K) (ban : V → Finset C) (k : K) :=
  (univ.filter (fun v => group v = k)).biUnion ban

theorem mem_groupExclusions {group : V → K} {ban : V → Finset C} {k : K} {c : C} :
    c ∈ groupExclusions group ban k ↔ ∃ v, group v = k ∧ c ∈ ban v := by
  simp [groupExclusions]

theorem exclusion_column [Fintype K] (group : V → K) (ban : V → Finset C) (c : C) :
    (univ.filter (fun k => c ∈ groupExclusions group ban k)).card ≤
      (univ.filter (fun v => c ∈ ban v)).card := by
  classical
  have eq : univ.filter (fun k => c ∈ groupExclusions group ban k) =
      (univ.filter (fun v => c ∈ ban v)).image group := by
    ext k
    simp [mem_groupExclusions,and_comm]
  rw [eq]; exact card_image_le

theorem exclusion_row (group : V → K) (ban : V → Finset C) (Z : Finset V) (k : K)
    (h l : ℕ) (high : ∀ v ∈ Z, (ban v).card ≤ h) (low : ∀ v ∉ Z, (ban v).card ≤ l)
    (one : (Z.filter (fun v => group v = k)).card ≤ 1)
    (two : (Zᶜ.filter (fun v => group v = k)).card ≤ 2) :
    (groupExclusions group ban k).card ≤ h+2*l := by
  classical
  let A := Z.filter (fun v => group v = k)
  let B := Zᶜ.filter (fun v => group v = k)
  have eq : groupExclusions group ban k = A.biUnion ban ∪ B.biUnion ban := by
    ext c
    constructor
    · intro hc
      obtain ⟨v,hv,hc⟩ := mem_groupExclusions.mp hc
      by_cases hz : v ∈ Z
      · exact mem_union_left _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨hz,hv⟩,hc⟩)
      · exact mem_union_right _ (mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_compl.mpr hz,hv⟩,hc⟩)
    · intro hc
      rcases mem_union.mp hc with a | b
      · obtain ⟨v,hv,hit⟩ := mem_biUnion.mp a; exact mem_groupExclusions.mpr ⟨v,(mem_filter.mp hv).2,hit⟩
      · obtain ⟨v,hv,hit⟩ := mem_biUnion.mp b; exact mem_groupExclusions.mpr ⟨v,(mem_filter.mp hv).2,hit⟩
  have ah : (A.biUnion ban).card ≤ A.card*h := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := A) (g := fun _ => h) (fun v hv => high v (mem_filter.mp hv).1)
  have bl : (B.biUnion ban).card ≤ B.card*l := by
    apply card_biUnion_le.trans
    simpa using sum_le_sum (s := B) (g := fun _ => l)
      (fun v hv => low v (mem_compl.mp (mem_filter.mp hv).1))
  rw [eq]
  apply (card_union_le ..).trans
  exact Nat.add_le_add (ah.trans (by simpa using Nat.mul_le_mul_right h one))
    (bl.trans (Nat.mul_le_mul_right l two))

end Conformability
