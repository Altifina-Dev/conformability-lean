import Conformability.PrescribedShorePairs
import Conformability.ReducedComplementPairs

/-! Load estimates for groups with at most two vertices and at most one high vertex. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- A two-vertex group with at most one high vertex forbids at most the
large row bound plus the small row bound. -/
theorem shore_group_union_bound {V C : Type*} (group Z : Finset V) (row : V → Finset C)
    (a M : ℕ) (sm : a≤M) (two : group.card≤2) (one : (group ∩ Z).card≤1)
    (high : ∀ v, (row v).card≤M) (low : ∀ v ∉ Z, (row v).card≤a) : (group.biUnion row).card ≤ M+a := by
  classical
  by_cases marked : (group∩Z).Nonempty
  · obtain ⟨v,hv⟩ := marked
    obtain ⟨vg,vz⟩ := mem_inter.mp hv
    have remain : (group.erase v).card≤1 := by rw [card_erase_of_mem vg];omega
    have light (w) (hw : w∈group.erase v) : w ∉ Z := by
      intro wz
      exact (mem_erase.mp hw).1 (card_le_one.mp one _ (mem_inter.mpr ⟨(mem_erase.mp hw).2,wz⟩) _ hv)
    have cost := sum_le_sum (s := group.erase v) (g := fun _ => a) (fun w hw => low w (light w hw))
    simp only [sum_const,nsmul_eq_mul] at cost
    have extra : ∑ w ∈ group.erase v, (row w).card ≤ a := cost.trans (by simpa using Nat.mul_le_mul_right a remain)
    have split := sum_erase_add (s := group) (fun w => (row w).card) vg
    have bound := high v
    exact (card_biUnion_le).trans (by omega)
  · have light (w) (hw : w∈group) : w ∉ Z := fun wz => marked ⟨w,mem_inter.mpr ⟨hw,wz⟩⟩
    have cost := sum_le_sum (s := group) (g := fun _ => a) (fun w hw => low w (light w hw))
    simp only [sum_const,nsmul_eq_mul] at cost
    have e := Nat.mul_le_mul_right a two
    exact card_biUnion_le.trans (cost.trans (e.trans (by omega)))

theorem shore_group_crossing_bound {V W I : Type*} [Fintype V] [Fintype W] (R : V → W → Prop)
    (g : W → I) (Z : Finset W) (i : I) (a M : ℕ) (sm : a≤M)
    (two : (univ.filter (fun w => g w=i)).card≤2)
    (one : ((univ.filter (fun w => g w=i))∩Z).card≤1)
    (high : ∀ w, (univ.filter (fun v => R v w)).card≤M)
    (low : ∀ w ∉ Z, (univ.filter (fun v => R v w)).card≤a) :
    (univ.filter (fun v => ∃ w, g w=i ∧ R v w)).card ≤ M+a := by
  classical
  let G := univ.filter (fun w => g w=i)
  let row (w : W) := univ.filter (fun v => R v w)
  have cut : univ.filter (fun v => ∃ w, g w=i ∧ R v w) = G.biUnion row := by
    ext v; simp [G,row]
  rw [cut]
  exact shore_group_union_bound G Z row a M sm two one high low

theorem shore_pair_high_count {V C : Type*} [Fintype V] (f : V → C) (P : Finset C) (Z : Finset V)
    (ends : ↥P × Bool ↪ V)
    (only : ∀ i : P, ∀ v, f v=i.val → v=ends (i,false) ∨ v=ends (i,true))
    (mixed : ∀ i, ends (i,false)∉Z ∨ ends (i,true)∉Z)
    (other : ∀ i ∉ P, (univ.filter (fun v => f v=i)).card≤1) :
    ∀ i, ((univ.filter (fun v => f v=i)) ∩ Z).card ≤ 1 := by
  classical
  intro i
  by_cases ip : i ∈ P
  · let j : P := ⟨i,ip⟩
    apply card_le_one.mpr
    intro v hv w hw
    obtain ⟨fV,vZ⟩ := mem_inter.mp hv
    obtain ⟨fW,wZ⟩ := mem_inter.mp hw
    have vpair := only j v (mem_filter.mp fV).2
    have wpair := only j w (mem_filter.mp fW).2
    rcases mixed j with lh|rh
    · exact (vpair.resolve_left (fun h => lh (h ▸ vZ))).trans (wpair.resolve_left (fun h => lh (h ▸ wZ))).symm
    · exact (vpair.resolve_right (fun h => rh (h ▸ vZ))).trans (wpair.resolve_right (fun h => rh (h ▸ wZ))).symm
  · exact (card_le_card inter_subset_left).trans (other i ip)

end Conformability
