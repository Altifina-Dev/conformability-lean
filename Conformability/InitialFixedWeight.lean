import Conformability.TransferredRowWeight

/-! Initial exceptional-edge assignments preserve the original-end count, including crossing orientations. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem fixed_weight (A U : Finset V) (D : ℕ) (z : Option V) :
    let J := graph G A U D
    let C := exceptional G U D
    let w := signedEdge (sign G A ∅ D)
    (∑ e ∈ fixedFirst G A U D z,w e) = ∑ e ∈ upperBase G A U D ∩ inner J C,w e := by
  intro J C w
  have posBase (e) (innerE : e ∈ inner J C) (nz : w e ≠ 0) : e ∈ upperBase G A U D ↔ 0 < w e := by
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
    have inside := (mem_filter.mp innerE).2
    have la := inside (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl)))
    have lb := inside (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))
    obtain ⟨x,_,rfl⟩ := mem_map.mp la
    obtain ⟨y,_,rfl⟩ := mem_map.mp lb
    have adj := J.mem_edgeFinset.mp (mem_filter.mp innerE).1
    change keep G A U x y at adj
    have noZ : s(Sum.inl x,Sum.inl y) ∉ (U \ A).image (zEdge G D) := by
      rintro h
      obtain ⟨v,_,eq⟩ := mem_image.mp h
      simp [zEdge] at eq
    rw [upperBase,mem_union,ownEdges,mem_filter,mem_edgeFinset]
    change (keep G A ∅ x y ∧ _) ∨ _ ↔ _
    by_cases ax : x ∈ A <;> by_cases by' : y ∈ A <;> simp_all [keep,w,signedEdge,sign]
  have right : upperBase G A U D ∩ inner J C = (inner J C).filter (fun e => e ∈ upperBase G A U D) := by
    ext e
    simp [and_comm]
  rw [right,fixedFirst,sum_filter,sum_filter]
  apply sum_congr rfl
  intro e he
  change (if 0 < w e ∨ (w e=0 ∧ _) then w e else 0) = (if _ then w e else 0)
  by_cases zero : w e=0
  · simp [zero]
  · simp [zero,posBase e he zero]

end Conformability.BipartiteAuxiliary
