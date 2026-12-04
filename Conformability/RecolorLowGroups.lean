import Conformability.LargeExteriorLabels
import Conformability.BoundaryGroupSize
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! Permuting the two low label pools independently in Corollary 3.11(2). -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

private theorem permute_one_pool {V C : Type*} [Fintype V] [Fintype C]
    (c : V → C) (L F : Finset C) (ban : V → Finset C) (t k : ℕ)
    (low : ∀ i ∈ L, i ∉ F) (size : ∀ i ∈ L, boundaryGroupSize c i ≤ 2)
    (row : ∀ v, c v ∉ F → (ban v).card ≤ t)
    (col : ∀ i, (univ.filter (fun v => c v ∉ F ∧ i ∈ ban v)).card ≤ k)
    (room : 2*t+k < L.card) :
    ∃ assign : Equiv.Perm ↥L, ∀ (i : L) v, c v = i.val → (assign i).val ∉ ban v := by
  classical
  let members (i : L) := univ.filter (fun v => c v=i.val)
  let bad (v : V) := univ.filter (fun i : L => c v ∈ L ∧ i.val ∈ ban v)
  have localBad (i : L) (v : V) (hv : v ∈ members i) : (bad v).card ≤ t := by
    have count : (bad v).card ≤ (ban v).card := card_le_card_of_injOn Subtype.val
      (fun z hz => (mem_filter.mp hz).2.2) Subtype.val_injective.injOn
    exact count.trans (row v (by rw [(mem_filter.mp hv).2]; exact low _ i.property))
  have column (i : L) : (univ.filter (fun v => i ∈ bad v)).card ≤ k := by
    apply (card_le_card ?_).trans (col i.val)
    intro v hv
    obtain ⟨hl,hi⟩ := (mem_filter.mp (mem_filter.mp hv).2).2
    exact mem_filter.mpr ⟨mem_univ _,low _ hl,hi⟩
  obtain ⟨e,good⟩ := label_low_groups members bad (fun i j v vi vj => Subtype.ext
    ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)) (fun i => size _ i.property) t k
    localBad (fun i => (congrArg Finset.card (filter_congr_decidable _ _ _)).le.trans (column i)) rfl (by simpa using room)
  exact ⟨e,fun i v h hi => good i v (mem_filter.mpr ⟨mem_univ _,h⟩)
    (mem_filter.mpr ⟨mem_univ _,h ▸ i.property,hi⟩)⟩

/-- Starting with the correct independent pairs and singletons, keep every
high label fixed and assign all other labels while respecting all incident
color bans. Both the exact class sizes and high names are preserved. -/
theorem recolor_low_groups {V C : Type*} [Fintype V] [Fintype C] (J : SimpleGraph V)
    (base : J.Coloring C) (P F : Finset C) (ban : V → Finset C) (t k : ℕ)
    (size : ∀ i, boundaryGroupSize (fun v => base v) i = if i ∈ P then 2 else 1)
    (fixed : ∀ v, base v ∈ F → base v ∉ ban v)
    (row : ∀ v, base v ∉ F → (ban v).card ≤ t)
    (col : ∀ i, (univ.filter (fun v => base v ∉ F ∧ i ∈ ban v)).card ≤ k)
    (pairRoom : 2*t+k < (P \ F).card) (singleRoom : 2*t+k < (P ∪ F)ᶜ.card) :
    ∃ c : J.Coloring C, (∀ v, base v ∈ F → c v=base v) ∧ (∀ v, c v ∉ ban v) ∧
      ∀ i, boundaryGroupSize (fun v => c v) i = if i ∈ P then 2 else 1 := by
  classical
  let A := P \ F
  let B := (P ∪ F)ᶜ
  have sizes (i : C) : boundaryGroupSize (fun v => base v) i ≤ 2 := by rw [size]; split <;> decide
  obtain ⟨a,ha⟩ := permute_one_pool base A F ban t k (fun _ h => (mem_sdiff.mp h).2)
    (fun i _ => sizes i) row col pairRoom
  obtain ⟨b,hb⟩ := permute_one_pool base B F ban t k (by intro i hi; exact fun h => mem_compl.mp hi (mem_union_right _ h))
    (fun i _ => sizes i) row col singleRoom
  let rename (j : C) := if h : j ∈ A then (a ⟨j,h⟩).val else if h : j ∈ B then (b ⟨j,h⟩).val else j
  have dis (i : C) (hi : i ∈ A) : i ∉ B := fun h => mem_compl.mp h (mem_union_left _ (mem_sdiff.mp hi).1)
  have mapA (i : C) (hi : i ∈ A) : rename i = (a ⟨i,hi⟩).val := by simp [rename,hi]
  have mapB (i : C) (hi : i ∈ B) : rename i = (b ⟨i,hi⟩).val := by
    have notA : i ∉ A := fun g => dis i g hi
    simp [rename,hi,notA]
  have rest (i : C) (hi : i ∈ F) : rename i=i := by
    simp [rename,A,B,hi]
  have out {i : C} (ha : i ∉ A) (hb : i ∉ B) : i ∈ F := by
    by_contra nf
    have np : i ∉ P := fun g => ha (mem_sdiff.mpr ⟨g,nf⟩)
    exact hb (mem_compl.mpr (fun h => (mem_union.mp h).elim np nf))
  have inject : Function.Injective rename := by
    intro i j eq
    by_cases ia : i ∈ A <;> by_cases ja : j ∈ A
    · rw [mapA _ ia,mapA _ ja] at eq
      exact congrArg Subtype.val (a.injective (Subtype.ext eq))
    · rw [mapA _ ia] at eq
      have mem : rename j ∈ A := eq ▸ (a ⟨i,ia⟩).property
      by_cases jb : j ∈ B
      · rw [mapB _ jb] at mem
        exact False.elim (dis _ mem (b ⟨j,jb⟩).property)
      · rw [rest _ (out ja jb)] at mem
        exact False.elim (ja mem)
    · rw [mapA _ ja] at eq
      have mem : rename i ∈ A := eq.symm ▸ (a ⟨j,ja⟩).property
      by_cases ib : i ∈ B
      · rw [mapB _ ib] at mem
        exact False.elim (dis _ mem (b ⟨i,ib⟩).property)
      · rw [rest _ (out ia ib)] at mem
        exact False.elim (ia mem)
    · by_cases ib : i ∈ B <;> by_cases jb : j ∈ B
      · rw [mapB _ ib,mapB _ jb] at eq
        exact congrArg Subtype.val (b.injective (Subtype.ext eq))
      · rw [mapB _ ib,rest _ (out ja jb)] at eq
        exact False.elim (jb (eq ▸ (b ⟨i,ib⟩).property))
      · rw [rest _ (out ia ib),mapB _ jb] at eq
        exact False.elim (ib (eq.symm ▸ (b ⟨j,jb⟩).property))
      · rwa [rest _ (out ia ib),rest _ (out ja jb)] at eq
  let c : J.Coloring C := ⟨fun v => rename (base v),fun {_ _} h eq => base.valid h (inject eq)⟩
  refine ⟨c,fun v hv => rest _ hv,fun v => ?_,fun i => ?_⟩
  · change rename (base v) ∉ ban v
    by_cases av : base v ∈ A
    · rw [mapA _ av]; exact ha _ _ rfl
    by_cases bv : base v ∈ B
    · rw [mapB _ bv]; exact hb _ _ rfl
    rw [rest _ (out av bv)]
    exact fixed _ (out av bv)
  · obtain ⟨j,rfl⟩ := (Finite.injective_iff_surjective.mp inject) i
    have tally : boundaryGroupSize (fun v => c v) (rename j) = boundaryGroupSize (fun v => base v) j := by
      apply congrArg Finset.card
      ext v
      simp [c,inject.eq_iff]
    rw [tally,size]
    by_cases ja : j ∈ A
    · simp [mapA _ ja,(mem_sdiff.mp ja).1,(mem_sdiff.mp (a ⟨j,ja⟩).property).1]
    by_cases jb : j ∈ B
    · have no {z : C} (hz : z ∈ B) : z ∉ P := fun g => mem_compl.mp hz (mem_union_left _ g)
      simp [mapB _ jb,no jb,no (b ⟨j,jb⟩).property]
    rw [rest _ (out ja jb)]

end Conformability
