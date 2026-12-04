import Conformability.RestrictedCenterEdges
import Conformability.Hall

namespace Conformability

open Finset
open scoped Classical

/-- Extend the assignment on all singleton groups to a permutation of all
labels. Forbidden colors on the remaining groups are measured before the
singleton labels are taken away. -/
theorem label_boundary_groups {K C I : Type*} [Fintype K] [Fintype C] [Fintype I]
    (group : I ↪ K) (label : I ↪ C) (ban : K → Finset C)
    (size : Fintype.card K = Fintype.card C)
    (singles : ∀ i, label i ∉ ban (group i)) (a b : ℕ)
    (rowMiss : ∀ k ∉ Set.range group, (ban k).card ≤ a)
    (colMiss : ∀ c ∉ Set.range label, (univ.filter (fun k => k ∉ Set.range group ∧ c ∈ ban k)).card ≤ b)
    (room : a+b+Fintype.card I < Fintype.card C) :
    ∃ assign : K ≃ C, (∀ i, assign (group i) = label i) ∧ ∀ k, assign k ∉ ban k := by
  classical
  let S := (univ.map group)ᶜ
  let T := (univ.map label)ᶜ
  have sm (k : K) : k ∈ S ↔ k ∉ Set.range group := by simp [S,Set.mem_range]
  have tm (c : C) : c ∈ T ↔ c ∉ Set.range label := by simp [T,Set.mem_range]
  have equal : Fintype.card S = Fintype.card T := by
    simp only [Fintype.card_coe,S,T,card_compl,card_map,card_univ,size]
  let row (k : S) := restrictedRows T (ban k.val)ᶜ
  obtain ⟨pick,hp⟩ := hall_of_bounded_omissions row a b equal.le (by
    intro k
    rw [Fintype.card_coe]
    have h := restricted_rows_missing T (ban k.val)ᶜ
    have le := (ban k.val).card_le_univ
    have comp : ((ban k.val)ᶜ).card = Fintype.card C-(ban k.val).card := card_compl _
    rw [comp] at h
    have small := rowMiss _ ((sm _).mp k.property)
    change T.card-(restrictedRows T (ban k.val)ᶜ).card ≤ a
    omega) (by
    intro c
    apply le_trans _ (colMiss c.val ((tm _).mp c.property))
    apply card_le_card_of_injOn Subtype.val
    · intro k hk
      refine mem_filter.mpr ⟨mem_univ _,(sm _).mp k.property,?_⟩
      by_contra notBlocked
      exact (mem_filter.mp hk).2 (mem_filter.mpr ⟨mem_univ _,mem_compl.mpr notBlocked⟩)
    · exact Subtype.val_injective.injOn) (by
      have count := (univ.map label).card_le_univ
      simp only [card_map,card_univ] at count
      simp only [T,Fintype.card_coe,card_compl,card_map,card_univ]
      omega)
  let f (k : K) := if h : k ∈ Set.range group then label h.choose else (pick ⟨k,(sm _).mpr h⟩).val
  have fixed (i : I) : f (group i) = label i := by
    have h : group i ∈ Set.range group := ⟨i,rfl⟩
    simp only [f,dite_eq_left h]
    exact congrArg label (group.injective h.choose_spec)
  have other {k : K} (h : k ∉ Set.range group) : f k = (pick ⟨k,(sm _).mpr h⟩).val := dite_eq_right h
  have outside {k : K} (h : k ∉ Set.range group) : f k ∉ Set.range label := by
    rw [other h]; exact (tm _).mp (pick _).property
  have inj : Function.Injective f := by
    intro x y eq
    by_cases hx : x ∈ Set.range group
    · obtain ⟨i,rfl⟩ := hx
      rw [fixed] at eq
      by_cases hy : y ∈ Set.range group
      · obtain ⟨j,rfl⟩ := hy; rw [fixed] at eq; exact congrArg group (label.injective eq)
      · exact False.elim (outside hy ⟨i,eq⟩)
    · by_cases hy : y ∈ Set.range group
      · obtain ⟨j,rfl⟩ := hy; rw [fixed] at eq; exact False.elim (outside hx ⟨j,eq.symm⟩)
      · rw [other hx,other hy] at eq
        exact congrArg Subtype.val (pick.injective (Subtype.ext eq))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩),fixed,?_⟩
  intro k
  change f k ∉ ban k
  by_cases hk : k ∈ Set.range group
  · obtain ⟨i,rfl⟩ := hk; rw [fixed]; exact singles _
  · rw [other hk]; exact mem_compl.mp (mem_filter.mp (hp ⟨k,(sm _).mpr hk⟩)).2

end Conformability
