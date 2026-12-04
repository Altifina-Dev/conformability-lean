import Conformability.PrescribedRequestParity

namespace Conformability

open Finset
open scoped Classical

/-- All feasible prescribed parities on the bipartite part of the auxiliary
graph, with the manuscript's bound on class sizes. Parallel edges and
unused labels are allowed, for both parities of the degree bound. -/
theorem bipartite_boundary_parity {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    (l : E → L) (r : E → R) (D : ℕ) (hD : 2 ≤ D) (O : Finset (Fin (D+1)))
    (rows : ∀ a, 2*Fintype.card {e // l e = a} ≤ min D (Fintype.card E+O.card))
    (cols : ∀ b, 2*Fintype.card {e // r e = b} ≤ min D (Fintype.card E+O.card))
    (pmax : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2) :
    ∃ c : E → Fin (D+1), RequestMatching l r c ∧
      (∀ j, (requestClass c j).card%2 = 1 ↔ j ∈ O) ∧
      ∀ j, D*(requestClass c j).card ≤ 4*D+4*Fintype.card E := by
  classical
  by_cases zero : Fintype.card E = 0
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp zero
    have empty : O = ∅ := card_eq_zero.mp (by omega)
    exact ⟨isEmptyElim,fun e => isEmptyElim e,by simp [requestClass,empty],by simp [requestClass]⟩
  let s := min (D/2) ((Fintype.card E+O.card)/2)
  have size := O.card_le_univ
  rw [Fintype.card_fin] at size
  have pos : 0 < s := by dsimp [s]; omega
  have row a : Fintype.card {e // l e = a} ≤ s := by have := rows a; dsimp [s]; omega
  have col b : Fintype.card {e // r e = b} ≤ s := by have := cols b; dsimp [s]; omega
  obtain ⟨c,hp,ho,bound⟩ := prescribed_request_parity l r s pos O row col
    (by dsimp [s]; omega) pmax parity (by dsimp [s]; omega)
    (by rw [Fintype.card_fin]; dsimp [s]; omega)
    (.inr (by rw [Fintype.card_fin]; dsimp [s]; omega))
  refine ⟨c,hp,ho,?_⟩
  intro i
  have hi := bound i
  by_cases small : (Fintype.card E+O.card)/2 ≤ D/2
  · have lower : Fintype.card E ≤ 2*s := by dsimp [s]; omega
    have three : (requestClass c i).card ≤ 3 := by
      by_contra! h
      have hh := Nat.mul_le_mul_left s (show 4 ≤ (requestClass c i).card by omega)
      omega
    have := Nat.mul_le_mul_left D three
    omega
  · have lower : D ≤ 3*s := by dsimp [s]; omega
    have upper : s ≤ D := by dsimp [s]; omega
    have hh := Nat.mul_le_mul_right (requestClass c i).card lower
    rw [Nat.mul_assoc] at hh
    omega

end Conformability
