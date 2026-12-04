import Conformability.OrdinaryPaletteCompletion

/-! Counting ordinary color classes before and after restoring the reserved positions. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V I C : Type*} [DecidableEq V] [DecidableEq C]

/-- View the ordinary part of a shore as vertices of the crossing core or as a
subset of the original graph without changing any label multiplicity. -/
theorem shore_filter_count (S U : Finset V) (p : V → Prop) [DecidablePred p] :
    ((shore S U).filter (fun x => p x.val)).card=((S \ U).filter p).card := by
  let inc := Function.Embedding.subtype (fun v => v ∉ U)
  have eq : ((shore S U).filter (fun x => p x.val)).map inc=(S \ U).filter p := by
    ext x
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_shore.mp (mem_filter.mp hv).1,v.property⟩,(mem_filter.mp hv).2⟩
    · intro h
      obtain ⟨vs,hp⟩ := mem_filter.mp h
      have u := mem_sdiff.mp vs
      exact mem_map.mpr ⟨⟨x,u.2⟩,mem_filter.mpr ⟨mem_shore.mpr u.1,hp⟩,rfl⟩
  rw [← eq,card_map]

/-- A fixed ordinary position on each shore contributes one to both columns for
the same color. Every other contribution is its surviving shore multiplicity. -/
theorem ordinary_label_count (S U Q : Finset V) (sub : U ⊆ Q) (label : V → C) (reserved : C)
    (colors : (S \ Q : Finset V) → I) (tag : I → C)
    (fixed : ∀ v ∈ (S \ U) ∩ Q, label v=reserved)
    (fresh : ∀ x : (S \ Q : Finset V), label x.val=tag (colors x)) (i : C) :
    ((shore S U).filter (fun v => label v.val=i)).card =
      (univ.filter (fun v => tag (colors v)=i)).card +
        (if reserved=i then ((S \ U) ∩ Q).card else 0) := by
  rw [shore_filter_count S U (fun v => label v=i)]
  let Z := (S \ U) ∩ Q
  let T := S \ Q
  have split : ((S \ U).filter (fun v => label v=i))=
      (T.filter (fun v => label v=i)) ∪ (Z.filter (fun v => label v=i)) := by
    ext x
    simp only [T,Z,mem_filter,mem_union,mem_inter,mem_sdiff]
    by_cases q : x ∈ Q
    · tauto
    · have u : x ∉ U := fun h => q (sub h)
      tauto
  have sep : Disjoint (T.filter (fun v => label v=i)) (Z.filter (fun v => label v=i)) :=
    Finset.disjoint_left.mpr fun _ l r => (mem_sdiff.mp (mem_filter.mp l).1).2 (mem_inter.mp (mem_filter.mp r).1).2
  have counted : (T.filter fun v => label v=i).card=(univ.filter (fun v => tag (colors v)=i)).card := by
    let inc := Function.Embedding.subtype (fun v => v ∈ T)
    have eq : (univ.filter (fun v => tag (colors v)=i)).map inc=T.filter (fun v => label v=i) := by
      ext x
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := mem_map.mp h
        exact mem_filter.mpr ⟨v.property,(fresh v).trans (mem_filter.mp hv).2⟩
      · intro h
        obtain ⟨hx,hh⟩ := mem_filter.mp h
        exact mem_map.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,(fresh ⟨x,hx⟩).symm.trans hh⟩,rfl⟩
    rw [← eq,card_map]
  have equal : Z.filter (fun v => label v=i) = if reserved=i then Z else ∅ := by
    by_cases c : reserved=i
    · exact (filter_eq_self.mpr fun v hv => (fixed v hv).trans c).trans (ite_eq_left c).symm
    · exact (filter_eq_empty_iff.mpr fun v hv eq => c ((fixed v hv).symm.trans eq)).trans (ite_eq_right c).symm
  rw [split,card_union_of_disjoint sep,counted,equal]
  by_cases same : reserved=i <;> simp [same,Z]

/-- The projections used in the two-family palette calculation count exactly
the vertices carrying the corresponding labels of the disjoint sum. -/
theorem first_label_iff {J : Type*} (q : I ⊕ J) (i : I) : firstLabel q=some i ↔ q=Sum.inl i := by
  cases q <;> simp [firstLabel]

theorem second_label_iff {J : Type*} (q : I ⊕ J) (j : J) : secondLabel q=some j ↔ q=Sum.inr j := by
  cases q <;> simp [secondLabel]

end Conformability.BipartiteAuxiliary
