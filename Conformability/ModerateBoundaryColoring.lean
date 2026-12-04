import Conformability.ReserveBoundaryColors
import Conformability.ColorSparseAuxiliary

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E L R T : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype T]

/-- At moderate boundary size a single globally unused even label
suffices. The unique same-shore edge that could see almost every label
takes that label, and the other edges have enough choices. -/
theorem moderate_boundary_coloring (l : E → L) (r : E → R) (D : ℕ) (large : 4 ≤ D)
    (H : SimpleGraph T) (atEnds : T → Finset E) (k : ℕ)
    (overlap : ∀ i j, i ≠ j → ((atEnds i) ∩ (atEnds j)).card ≤ D/2)
    (degrees : ∀ x, H.degree x ≤ k) (room : Fintype.card E+D/2+2*k+4 ≤ 2*(D+1))
    (O : Finset (Fin (D+1))) (even : O.card ≤ D) (edges : D/2 ≤ Fintype.card E)
    (rows : ∀ a, 2*Fintype.card {e // l e = a} ≤ min D (Fintype.card E+O.card))
    (cols : ∀ b, 2*Fintype.card {e // r e = b} ≤ min D (Fintype.card E+O.card))
    (bound : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2)
    (start : D ≤ Fintype.card E+O.card) :
    ∃ (c : E → Fin (D+1)) (f : H.Coloring (Fin (D+1))), RequestMatching l r c ∧
      (∀ i, (requestClass c i).card%2 = 1 ↔ i ∈ O) ∧
      (∀ i, (D/2)*(requestClass c i).card ≤ Fintype.card E+D/2) ∧
      ∀ t, f t ∉ (atEnds t).image c := by
  classical
  have nonempty : Oᶜ.Nonempty := card_pos.mp (by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨j,hj⟩ := nonempty
  have disj : Disjoint O {j} := disjoint_singleton_right.mpr (mem_compl.mp hj)
  obtain ⟨c,_,proper,odd,sizes,spare,_,_,_⟩ := reserve_boundary_colors (U := Empty) l r (D/2) (by omega)
    O {j} disj (by simp) (fun a => by have h := (rows a).trans (min_le_left ..); omega)
    (fun b => by have h := (cols b).trans (min_le_left ..); omega) edges bound parity (by omega)
    (by rw [card_singleton,Fintype.card_fin]; omega) (.inr (by rw [card_singleton,Fintype.card_fin]; omega))
  obtain ⟨f,free⟩ := color_near_sparse_boundary H c atEnds (D/2) k overlap degrees
    (by simpa only [Fintype.card_fin] using room) ⟨j,fun e eq => spare e (mem_singleton.mpr eq)⟩
  refine ⟨c,f,proper,odd,sizes,fun t => ?_⟩
  intro hit
  apply free t
  simpa only [mem_image] using hit

end Conformability
