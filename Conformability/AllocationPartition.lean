import Conformability.MeasuredAllocation

/-! Exact decomposition by fixed exceptional edges, free stars, and ordinary edges. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

theorem sum_allocation_partition (C : Finset V) (F : Finset (Sym2 V)) (sub : F ⊆ J.edgeFinset)
    (w : Sym2 V → ℤ) :
    (∑ e ∈ F,w e) = (∑ e ∈ F ∩ inner J C,w e) + (∑ e ∈ F ∩ ordinary J C,w e) +
      ∑ u : C, ∑ e ∈ F ∩ free J C u.val,w e := by
  have eq (e : Sym2 V) (he : e ∈ F) : w e =
      (if e ∈ inner J C then w e else 0) + (if e ∈ ordinary J C then w e else 0) +
      ∑ u : C, if e ∈ free J C u.val then w e else 0 := by
    by_cases hI : e ∈ inner J C
    · have hO : e ∉ ordinary J C := by
        obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
        have ha : a ∈ s(a,b).toFinset := Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))
        exact fun h => Finset.disjoint_left.mp (mem_filter.mp h).2 ha ((mem_filter.mp hI).2 ha)
      have no (u : C) : e ∉ free J C u.val := fun h => (mem_sdiff.mp h).2 hI
      simp [hI,hO,no]
    by_cases hO : e ∈ ordinary J C
    · have no (u : C) : e ∉ free J C u.val := by
        intro h
        have inc := (J.mem_incidenceFinset.mp (mem_sdiff.mp h).1).2
        exact Finset.disjoint_left.mp (mem_filter.mp hO).2 (Sym2.mem_toFinset.mpr inc) u.property
      simp [hI,hO,no]
    have present : ∃ u ∈ C, u ∈ e := by
      by_contra! h
      apply hO (mem_filter.mpr ⟨sub he,?_⟩)
      exact Finset.disjoint_left.mpr fun u hu hi => h u hi (Sym2.mem_toFinset.mp hu)
    obtain ⟨u,hu,inc⟩ := present
    let c : C := ⟨u,hu⟩
    have selected : e ∈ free J C c.val :=
      mem_sdiff.mpr ⟨J.mem_incidenceFinset.mpr ⟨J.mem_edgeFinset.mp (sub he),inc⟩,hI⟩
    have unique (v : C) (different : v ≠ c) : e ∉ free J C v.val := fun h =>
      Finset.disjoint_left.mp (free_disjoint J v.property c.property (fun e => different (Subtype.ext e))) h selected
    rw [sum_eq_single c,ite_eq_left selected,ite_eq_right hI,ite_eq_right hO,zero_add,zero_add]
    · intro v _ different
      simp [unique v different]
    · simp
  rw [sum_congr rfl eq,sum_add_distrib,sum_add_distrib,sum_comm (s := F)]
  simp only [← sum_filter,filter_mem_eq_inter]

end Conformability.ExceptionalEdges
