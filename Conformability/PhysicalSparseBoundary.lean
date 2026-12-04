import Conformability.ShoreEdgeConflicts
import Conformability.PhysicalBoundaryData

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {S X : Type*} [Fintype S] [Fintype X]

private theorem compare_fintypes {T : Type*} (a b : Fintype T) : @Fintype.card T a = @Fintype.card T b := by
  rw [Subsingleton.elim a b]

set_option maxHeartbeats 600000 in
/-- Supply the entire boundary-edge coloring required by the small-deficiency
two-core proof, including both kinds of high-to-high edges. -/
theorem physical_sparse_boundary (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj]
    (D : ℕ) (A : Finset S) (B : Finset X) (O : Finset (Fin (D+1)))
    (cap : ∀ v, G.degree v ≤ D) (large : 8 ≤ D)
    (sparse : deficiency (shoreGraph G) D < D) (vertices : 8*(A.card+B.card)+8 ≤ D)
    (bound : O.card ≤ deficiency (shoreGraph G) D)
    (parity : O.card%2 = deficiency (shoreGraph G) D%2)
    (left : ∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (deficiency (shoreGraph G) D+O.card))
    (right : ∀ x, 2*(crossingAtOuter G x).card ≤ min D (deficiency (shoreGraph G) D+O.card)) :
    Nonempty (PhysicalBoundaryData G D A B O 2) := by
  classical
  let E := CoreBoundaryEdge G D
  let H := insideCenters (shoreGraph G) A
  let K := insideCenters (exteriorGraph G) B
  let l : E → S := coreBoundaryInner
  let r : E → X ⊕ CorePrivateLeaf G D := coreBoundaryRight
  let j : X ↪ X ⊕ CorePrivateLeaf G D := ⟨Sum.inl,Sum.inl_injective⟩
  obtain ⟨cnt,er,pr⟩ := core_boundary_sizes G D cap
  have lc (s : S) : Fintype.card {e // l e = s} = D-(shoreGraph G).degree s := by
    rw [Fintype.card_subtype]
    exact coreBoundary_fiber_card G cap s
  have ldeg (s) : H.degree s ≤ A.card+B.card := by
    apply le_trans _ (Nat.le_add_right A.card B.card)
    exact card_le_card (fun w hw => ((H.mem_neighborFinset s w).mp hw).2.2)
  have rdeg (x) : K.degree x ≤ A.card+B.card := by
    apply le_trans _ (Nat.le_add_left B.card A.card)
    exact card_le_card (fun w hw => ((K.mem_neighborFinset x w).mp hw).2.2)
  have dl (s) : 2*Fintype.card {e // l e = s} ≤ min D (Fintype.card E+O.card) := by
    rw [lc,cnt]; exact left s
  have dr (x) : 2*Fintype.card {e // r e = x} ≤ min D (Fintype.card E+O.card) := by
    rcases x with x|p
    · change 2*Fintype.card {e : E // coreBoundaryRight e = Sum.inl x} ≤ _
      rw [er,cnt]; exact right x
    · change 2*Fintype.card {e : E // coreBoundaryRight e = Sum.inr p} ≤ _
      have ep : 0 < Fintype.card (CoreBoundaryEdge G D) := Fintype.card_pos_iff.mpr ⟨Sum.inr p⟩
      rw [pr,cnt]
      omega
  obtain ⟨c,u,v,proper,odd,small,ha,hb⟩ := sparse_boundary_and_shore_edges l r (core_boundary_simple G D)
    H K j (D+1) (D/2) (A.card+B.card) O (by rw [cnt]; omega) (by omega) ldeg rdeg
    (by rw [cnt]; omega) (fun s => by have := (dl s).trans (min_le_left ..); omega)
    (fun x => by
      have h := (dr x).trans (min_le_left ..)
      have h' : Fintype.card {e // r e = x} ≤ D/2 := by omega
      exact (compare_fintypes (T := {e // r e = x}) _ _).le.trans h')
    (by rw [cnt]; exact bound) (by rw [cnt]; exact parity)
    (fun s => (dl s).trans (min_le_right ..)) (fun x =>
      (Nat.mul_le_mul_left 2 (compare_fintypes (T := {e // r e = x}) _ _).le).trans ((dr x).trans (min_le_right ..)))
  exact ⟨⟨c,proper,odd,small,u,v,ha,hb⟩⟩

end Conformability
