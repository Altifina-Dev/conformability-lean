import Conformability.MaximumCutDeficits
import Conformability.AllocationUpperCounts

/-! The missing crossing-edge graph and its counts on both shores in §6, Step 1. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def missingGraph (A : Finset V) : SimpleGraph V where
  Adj x y := ¬G.Adj x y ∧ ¬(x ∈ A ↔ y ∈ A)
  symm := ⟨fun _ _ h => ⟨fun rev => h.1 rev.symm,fun eq => h.2 eq.symm⟩⟩
  loopless := ⟨fun _ h => h.2 Iff.rfl⟩

theorem missing_degree (A : Finset V) (x : V) :
    (missingGraph G A).degree x+(crossNeighbors G A x).card = if x ∈ A then Aᶜ.card else A.card := by
  let S := if x ∈ A then Aᶜ else A
  have split : (missingGraph G A).neighborFinset x = S \ G.neighborFinset x := by
    ext y
    simp only [mem_sdiff,mem_neighborFinset]
    change (¬G.Adj x y ∧ ¬(x ∈ A ↔ y ∈ A)) ↔ _
    by_cases h : x ∈ A <;> simp [S,h,and_comm]
  have present : crossNeighbors G A x = S ∩ G.neighborFinset x := by
    ext y
    by_cases h : x ∈ A <;> simp [crossNeighbors,S,h,and_comm]
  rw [← card_neighborFinset_eq_degree,split,present,card_sdiff_add_card_inter]
  by_cases h : x ∈ A <;> simp [S,h]

/-- Every missing edge has exactly one endpoint on each shore, so its total
number equals the side product minus the actual edge cut. -/
theorem missing_edge_count (A : Finset V) :
    (missingGraph G A).edgeFinset.card+edgeCutSize G A = A.card*Aᶜ.card := by
  let M := missingGraph G A
  let pair (p : V × V) := s(p.1,p.2)
  let N := (A ×ˢ Aᶜ).filter (fun p => ¬G.Adj p.1 p.2)
  have eq : N.image pair = M.edgeFinset := by
    ext e
    constructor
    · intro he
      obtain ⟨⟨x,y⟩,hp,rfl⟩ := mem_image.mp he
      obtain ⟨a,no⟩ := mem_filter.mp hp
      obtain ⟨hx,hy⟩ := mem_product.mp a
      exact M.mem_edgeFinset.mpr ⟨no,fun iff => (mem_compl.mp hy) (iff.mp hx)⟩
    · intro he
      obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
      have adj := M.mem_edgeFinset.mp he
      change ¬G.Adj x y ∧ ¬(x∈A ↔ y∈A) at adj
      by_cases hx : x∈A
      · have hy : y∉A := fun h => adj.2 ⟨fun _ => h,fun _ => hx⟩
        exact mem_image.mpr ⟨(x,y),mem_filter.mpr ⟨mem_product.mpr ⟨hx,mem_compl.mpr hy⟩,adj.1⟩,rfl⟩
      · have hy : y∈A := by by_contra no; exact adj.2 ⟨fun h => (hx h).elim,fun h => (no h).elim⟩
        exact mem_image.mpr ⟨(y,x),mem_filter.mpr ⟨mem_product.mpr ⟨hy,mem_compl.mpr hx⟩,
          fun h => adj.1 h.symm⟩,Sym2.eq_swap⟩
  have inj : Set.InjOn pair N := by
    rintro ⟨x,y⟩ hp ⟨a,b⟩ hq same
    have left := (mem_product.mp (mem_filter.mp hp).1).1
    have right := mem_compl.mp (mem_product.mp (mem_filter.mp hq).1).2
    rcases Sym2.eq_iff.mp same with h|h
    · exact Prod.ext h.1 h.2
    · exact (right (h.1 ▸ left)).elim
  have num : N.card = M.edgeFinset.card := by
    rw [← eq,card_image_of_injOn inj]
  have missingRows : N.card = ∑ x ∈ A, (Aᶜ.filter fun y => ¬G.Adj x y).card := by
    simp only [N,card_filter,sum_product]
  have actualRows (x : V) : G.neighborFinset x \ A = Aᶜ.filter (fun y => G.Adj x y) := by
    ext y
    simp [and_comm]
  rw [← num,missingRows,edgeCutSize]
  simp_rw [actualRows]
  rw [← sum_add_distrib]
  calc
    _ = ∑ _x ∈ A,Aᶜ.card := sum_congr rfl fun x _ => by
      rw [add_comm]
      exact card_filter_add_card_filter_not _
    _ = _ := by simp

end Conformability.BipartiteAuxiliary
