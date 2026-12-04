import Conformability.Statements
import Overfull.PaletteBounds

/-! The contribution of a total coloring to the conformability condition in Theorem 1.1. -/

namespace Conformability

open Finset Overfull

theorem TotalColoring.conformable {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {D : ℕ} (C : TotalColoring G (D + 1)) : Conformable G D := by
  classical
  let c : V → Fin (D + 1) := fun v => C.vertex v
  let missing (v : V) := (missingColors G C.edge v).erase (c v)
  have vertex_missing (v : V) : c v ∈ missingColors G C.edge v := by
    rw [mem_missingColors]
    rintro ⟨e, he⟩
    exact C.compatible ⟨e.val, e.property.1⟩ v e.property.2 he.symm
  have row (v : V) : (missing v).card = D - G.degree v := by
    dsimp only [missing]
    rw [card_erase_of_mem (vertex_missing v), card_missingColors]
    omega
  have column (i : Fin (D + 1)) :
      (if colorClassSize c i % 2 ≠ Fintype.card V % 2 then 1 else 0) ≤
        (univ.filter fun v => i ∈ missing v).card := by
    split_ifs with h
    · by_contra! hzero
      have no_missing (v : V) : i ∉ missing v := by
        intro hv
        have hpos := Finset.card_pos.mpr
          (show (univ.filter fun w => i ∈ missing w).Nonempty from ⟨v, by simpa using hv⟩)
        omega
      have eq : (univ.filter fun v => c v = i) = (PaletteBounds.endpoints C.edge i)ᶜ := by
        ext v
        simp only [mem_filter, mem_univ, true_and, mem_compl, PaletteBounds.mem_endpoints, not_not]
        constructor
        · rintro rfl
          exact vertex_missing v
        · intro hv
          by_contra hne
          exact no_missing v (Finset.mem_erase.mpr ⟨Ne.symm hne, hv⟩)
      have hsum : colorClassSize c i + 2 * (PaletteBounds.colorClass C.edge i).card =
          Fintype.card V := by
        unfold colorClassSize
        rw [eq, ← PaletteBounds.card_endpoints, Finset.card_compl]
        have bound := Finset.card_le_univ (PaletteBounds.endpoints C.edge i)
        omega
      omega
    · exact Nat.zero_le _
  refine ⟨C.vertex, ?_⟩
  change oppositeParityCount c ≤ deficiency G D
  unfold oppositeParityCount
  rw [Finset.card_filter]
  calc
    _ ≤ ∑ i, (univ.filter fun v => i ∈ missing v).card := Finset.sum_le_sum fun i _ => column i
    _ = ∑ v, (missing v).card := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      simp
    _ = deficiency G D := Finset.sum_congr rfl fun v _ => row v

theorem subgraphs_conformable_of_totalColoring {V : Type*} {G : SimpleGraph V} {D : ℕ}
    (C : TotalColoring G (D + 1)) {W : Type*} [Fintype W] {H : SimpleGraph W}
    [DecidableRel H.Adj] (h : Occurs H G) : Conformable H D :=
  (C.of_occurs h).elim fun T => T.conformable

end Conformability
