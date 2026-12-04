import Conformability.Hall
import Conformability.LargeExteriorFillers

/-! Hall assignment of the remaining pairs, singletons and exterior vertices in Corollary 3.11(2). -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private row_choice from Conformability.LargeExteriorFillers

/-- Give distinct allowable labels to disjoint groups of at most two low
vertices. Each forbidden incidence is counted at an actual member of the group. -/
theorem label_low_groups {V I C : Type*} [Fintype V] [Fintype I] [Fintype C]
    (members : I → Finset V) (ban : V → Finset C)
    (unique : ∀ i j v, v ∈ members i → v ∈ members j → i=j)
    (pairs : ∀ i, (members i).card ≤ 2) (t k : ℕ)
    (row : ∀ i v, v ∈ members i → (ban v).card ≤ t)
    (column : ∀ c, (univ.filter (fun v => c ∈ ban v)).card ≤ k)
    (sizes : Fintype.card I = Fintype.card C) (room : 2*t+k < Fintype.card C) :
    ∃ assign : I ≃ C, ∀ i v, v ∈ members i → assign i ∉ ban v := by
  classical
  let blocked (i : I) := (members i).biUnion ban
  let allow (i : I) := (blocked i)ᶜ
  have first (i) : Fintype.card C - (allow i).card ≤ 2*t := by
    have total : (blocked i).card ≤ 2*t := calc
      _ ≤ ∑ v ∈ members i,(ban v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ members i,t := sum_le_sum (fun v hv => row i v hv)
      _ = (members i).card*t := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ (pairs i)
    have := (blocked i).card_le_univ
    change Fintype.card C-(blocked i)ᶜ.card ≤ _
    rw [card_compl]; omega
  have second (c : C) : (univ.filter (fun i => c ∉ allow i)).card ≤ k := by
    let M := univ.filter (fun i => c ∉ allow i)
    let F := univ.filter (fun v => c ∈ ban v)
    have witnessed (i : M) : ∃ v ∈ members i.val, c ∈ ban v := by
      have h := (mem_filter.mp i.property).2
      have b : c ∈ blocked i.val := by simpa [allow] using h
      exact mem_biUnion.mp b
    choose point hm hb using witnessed
    let out (i : M) : F := ⟨point i,mem_filter.mpr ⟨mem_univ _,hb i⟩⟩
    have inj : Function.Injective out := by
      intro i j eq
      have same : point i=point j := congrArg Subtype.val eq
      exact Subtype.ext (unique _ _ _ (hm i) (same ▸ hm j))
    have count : M.card ≤ F.card := by simpa only [Fintype.card_coe] using Fintype.card_le_of_injective out inj
    exact count.trans (column c)
  obtain ⟨f,fit⟩ := hall_of_bounded_omissions allow (2*t) k sizes.le first second room
  let e := Equiv.ofBijective f (Fintype.bijective_iff_injective_and_card f |>.mpr ⟨f.injective,sizes⟩)
  exact ⟨e,fun i v hv hb => mem_compl.mp (fit i) (mem_biUnion.mpr ⟨v,hv,hb⟩)⟩

/-- Extend fixed distinct high exterior colors over all exterior vertices.
The low forbidden sets include their incident edge colors and all colors
of inner neighbors. -/
theorem extend_exterior_injection {U C : Type*} [Fintype U] [Fintype C]
    (H : Finset U) (given : H ↪ C) (ban : U → Finset C)
    (fixed : ∀ h : H, given h ∉ ban h.val)
    (room : ∀ u ∉ H, Fintype.card U+(ban u).card ≤ Fintype.card C) :
    ∃ color : U ↪ C, (∀ h : H, color h.val = given h) ∧ ∀ u, color u ∉ ban u := by
  classical
  let L := {u : U // u ∉ H}
  let marked := univ.map given
  let row (u : L) := (marked ∪ ban u.val)ᶜ
  have count : Fintype.card ↥H+Fintype.card L = Fintype.card U :=
    Fintype.card_sum.symm.trans (Fintype.card_congr (Equiv.sumCompl (fun u => u ∈ H)))
  obtain ⟨new,legal⟩ := row_choice row (fun u => by
    have bound := card_union_le marked (ban u.val)
    have h := room _ u.property
    have markedSize : marked.card = Fintype.card ↥H := by simp [marked]
    change Fintype.card L ≤ (marked ∪ ban u.val)ᶜ.card
    rw [card_compl]; omega)
  have other (u : L) (h : H) : new u ≠ given h := fun eq =>
    (mem_compl.mp (legal u)) (mem_union_left _ (mem_map.mpr ⟨h,mem_univ _,eq.symm⟩))
  let f (u : U) := if h : u ∈ H then given ⟨u,h⟩ else new ⟨u,h⟩
  have inj : Function.Injective f := by
    intro u v eq
    by_cases hu : u ∈ H <;> by_cases hv : v ∈ H
    · simpa [f,hu,hv] using eq
    · exact False.elim (other ⟨v,hv⟩ ⟨u,hu⟩ (by simpa [f,hu,hv] using eq.symm))
    · exact False.elim (other ⟨u,hu⟩ ⟨v,hv⟩ (by simpa [f,hu,hv] using eq))
    · have h : new ⟨u,hu⟩ = new ⟨v,hv⟩ := by simpa only [f,dite_eq_right hu,dite_eq_right hv] using eq
      exact congrArg Subtype.val (new.injective h)
  refine ⟨⟨f,inj⟩,fun h => by simp [f,h.property],fun u => ?_⟩
  by_cases hu : u ∈ H
  · simpa [f,hu] using fixed ⟨u,hu⟩
  · simpa [f,hu] using (show new ⟨u,hu⟩ ∉ ban u from fun h =>
      (mem_compl.mp (legal ⟨u,hu⟩)) (mem_union_right _ h))

end Conformability
