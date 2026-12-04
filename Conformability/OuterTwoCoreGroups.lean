import Conformability.NearShoreGroups

/-! Pairing the vertices on the shore carrying the private surplus. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Without prescribed names the exterior needs only its positive order
surplus in independent pairs, each with a low endpoint. -/
theorem outer_two_core_groups {W : Type*} [Fintype W] [Nonempty W] (J : SimpleGraph W)
    [DecidableRel J.Adj] (D : ℕ) (Z : Finset W) (order : Fintype.card W≤2*(D+1))
    (cap : ∀ w, J.degree w≤D) (high : ∀ w ∈ Z, J.degree w+Z.card≤D) :
    ∃ P E : Finset (Fin (D+1)), Nonempty (PrescribedShoreGroups J Z P E (fun _ => ∅)) := by
  classical
  let n := Fintype.card W
  let q := D+1
  let b := n-q
  have bq : b≤(univ : Finset (Fin (D+1))).card := by simp [b,n,q];omega
  have eq : q-n≤(univ : Finset (Fin (D+1))).card := by simp [q]
  obtain ⟨P,_,pcount⟩ := exists_subset_card_eq bq
  obtain ⟨E,_,ecount⟩ := exists_subset_card_eq eq
  have dis : Disjoint P E := by
    rcases le_total n q with small|large
    · have h : P=∅ := card_eq_zero.mp (pcount.trans (Nat.sub_eq_zero_of_le small))
      simp [h]
    · have h : E=∅ := card_eq_zero.mp (ecount.trans (Nat.sub_eq_zero_of_le large))
      simp [h]
  have matching : HasMatchingOfSize (reducedComplement J Z) b := by
    by_cases large : q≤n
    · apply reduced_nonedge_matching J Z D b (by dsimp [n,q,b] at *;omega) _ cap high
      dsimp [b,n,q];omega
    · have zero : b=0 := Nat.sub_eq_zero_of_le (by omega)
      rw [zero]
      exact hasMatchingOfSize_of_degree 0 (fun _ => Nat.zero_le _) (by omega)
  refine ⟨P,E,prescribed_shore_groups J Z P E (fun _ => ∅) dis b matching (by simp [pcount]) ?_⟩
  rw [Fintype.card_fin,pcount,ecount]
  dsimp [n,q,b];omega

end Conformability
