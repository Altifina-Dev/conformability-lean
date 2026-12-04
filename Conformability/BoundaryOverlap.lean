import Conformability.TightBoundaryEdge

namespace Conformability

open Finset
open scoped Classical

variable {E L R : Type*} [Fintype E]

/-- Two distinct edges on one shore have at most one common end. The
boundary edges meeting both therefore lie in one fiber. -/
theorem boundary_overlap_same_side (l : E → L) (a b : Finset L) (sa : a.card = 2)
    (sb : b.card = 2) (ne : a ≠ b) (d : ℕ) (degree : ∀ x, Fintype.card {e // l e = x} ≤ d) :
    ((univ.filter (fun e => l e ∈ a)) ∩ (univ.filter (fun e => l e ∈ b))).card ≤ d := by
  classical
  have few : (a ∩ b).card ≤ 1 := by
    by_contra! h
    have eq := eq_of_subset_of_card_le (inter_subset_left (s₁ := a) (s₂ := b)) (by omega)
    have eb := eq_of_subset_of_card_le (inter_subset_right (s₁ := a) (s₂ := b)) (by omega)
    exact ne (eq.symm.trans eb)
  rcases (a ∩ b).eq_empty_or_nonempty with empty | ⟨x,hx⟩
  · have eq : (univ.filter (fun e => l e ∈ a)) ∩ (univ.filter (fun e => l e ∈ b)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro e he
      have hh := mem_inter.mp he
      have bad : l e ∈ a ∩ b := mem_inter.mpr ⟨(mem_filter.mp hh.1).2,(mem_filter.mp hh.2).2⟩
      simp only [empty,notMem_empty] at bad
    simp [eq]
  · have sub : (univ.filter (fun e => l e ∈ a)) ∩ (univ.filter (fun e => l e ∈ b)) ⊆
        univ.filter (fun e => l e = x) := by
      intro e he
      obtain ⟨ha,hb⟩ := mem_inter.mp he
      exact mem_filter.mpr ⟨mem_univ _,card_le_one.mp few _ (mem_inter.mpr
        ⟨(mem_filter.mp ha).2,(mem_filter.mp hb).2⟩) _ hx⟩
    exact (card_le_card sub).trans (by simpa only [Fintype.card_subtype] using degree x)

/-- Edges on opposite shores can meet in at most four boundary edges
when the boundary has no parallel edges between their ends. -/
theorem boundary_overlap_opposite (l : E → L) (r : E → R)
    (inject : Function.Injective (fun e => (l e,r e))) (a : Finset L) (b : Finset R)
    (sa : a.card = 2) (sb : b.card = 2) :
    ((univ.filter (fun e => l e ∈ a)) ∩ (univ.filter (fun e => r e ∈ b))).card ≤ 4 := by
  classical
  let T := (univ.filter (fun e => l e ∈ a)) ∩ (univ.filter (fun e => r e ∈ b))
  let f (e : T) : a × b :=
    (⟨l e.val,(mem_filter.mp (mem_inter.mp e.property).1).2⟩,
      ⟨r e.val,(mem_filter.mp (mem_inter.mp e.property).2).2⟩)
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (inject (Prod.ext (congrArg (fun z : a × b => z.1.val) h)
      (congrArg (fun z : a × b => z.2.val) h)))
  simpa only [Fintype.card_coe,Fintype.card_prod,sa,sb] using Fintype.card_le_of_injective f inj

end Conformability
