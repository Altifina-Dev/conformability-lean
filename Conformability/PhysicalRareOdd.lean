import Conformability.PhysicalGeneralBoundary
import Conformability.RareInnerSupport
import Conformability.RareOddLabels

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private sum_degree_bound from Conformability.ShoreEdgeConflicts
open private bounded_request_classes from Conformability.PhysicalReservedBoundary
open private compare_fintypes from Conformability.PhysicalSparseBoundary

set_option maxHeartbeats 1000000 in
/-- Each prescribed odd color occurs once and avoids every additional
edge. It therefore forbids at most one candidate pair in the core. -/
theorem physical_rare_odd {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D : ℕ) (A : Finset S) (B : Finset X) (O : Finset (Fin (D+1)))
    (cap : ∀ v, G.degree v ≤ D) (enough : 2 ≤ deficiency (shoreGraph G) D + O.card)
    (left : ∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (deficiency (shoreGraph G) D+O.card))
    (right : ∀ x, 2*(crossingAtOuter G x).card ≤ min D (deficiency (shoreGraph G) D+O.card))
    (pmax : O.card ≤ deficiency (shoreGraph G) D) (parity : O.card%2 = deficiency (shoreGraph G) D%2)
    (tiny : 100*(O.card+A.card+B.card+1) ≤ D) :
    ∃ p : PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D),
      ∀ i∈O, (p.innerSupport i).card ≤ 1 := by
  classical
  let E := CoreBoundaryEdge G D
  let l : E → S := coreBoundaryInner
  let r : E → X ⊕ CorePrivateLeaf G D := coreBoundaryRight
  let d := D/2
  let z := A.card+B.card
  let e := Fintype.card E
  obtain ⟨cnt,er,pr⟩ := core_boundary_sizes G D cap
  change e = deficiency (shoreGraph G) D at cnt
  have lm (v : S) : Fintype.card {b // l b=v} ≤ d := by
    have eq : Fintype.card {b // l b=v} = D-(shoreGraph G).degree v := by
      rw [Fintype.card_subtype]; exact coreBoundary_fiber_card G cap v
    have h := (left v).trans (min_le_left ..)
    rw [eq]; dsimp [d]; omega
  have rm (v : X ⊕ CorePrivateLeaf G D) (F : Fintype {b // r b=v}) : @Fintype.card {b // r b=v} F ≤ d := by
    rcases v with x|p
    · have h := (right x).trans (min_le_left ..)
      apply (compare_fintypes _ _).le.trans ((er x).le.trans _)
      dsimp [d]; omega
    · apply (compare_fintypes _ _).le.trans ((pr p).le.trans _)
      dsimp [d]; omega
  let H := insideCenters (shoreGraph G) A
  let K := insideCenters (exteriorGraph G) B
  let T := H.lineGraph ⊕g K.lineGraph
  have lh (s : S) : H.degree s ≤ z := (card_le_card (fun w hw => ((H.mem_neighborFinset s w).mp hw).2.2)).trans
    (Nat.le_add_right A.card B.card)
  have rh (x : X) : K.degree x ≤ z := (card_le_card (fun w hw => ((K.mem_neighborFinset x w).mp hw).2.2)).trans
    (Nat.le_add_left B.card A.card)
  have deg (t) (F : Fintype (T.neighborSet t)) : @SimpleGraph.degree _ T t F ≤ 2*z :=
    sum_degree_bound H.lineGraph K.lineGraph (2*z) (shore_conflict_degree H z lh) (shore_conflict_degree K z rh) t F
  let s := min d ((e+O.card)/2)
  have lm' (a) : Fintype.card {b // l b=a} ≤ s := by
    apply le_min (lm a)
    have eq : Fintype.card {b // l b=a} = D-(shoreGraph G).degree a := by
      rw [Fintype.card_subtype]; exact coreBoundary_fiber_card G cap a
    have h := (left a).trans (min_le_right ..)
    rw [eq,cnt]; omega
  have rm' (a) : Fintype.card {b // r b=a} ≤ s := by
    apply le_min (rm a _)
    rcases a with x|p
    · have h := (right x).trans (min_le_right ..)
      apply (compare_fintypes _ _).le.trans ((er x).le.trans _)
      rw [cnt]; omega
    · apply (compare_fintypes _ _).le.trans ((pr p).le.trans _)
      rw [cnt]; omega
  obtain ⟨c,f,proper,odd,one,small,no⟩ := rare_odd_labels l r D T (2*z) (fun t => deg t _) O
    (by dsimp [z]; omega) s (by dsimp [s,d]; omega) (by dsimp [s,d]; omega)
    lm' (fun x => (compare_fintypes _ _).le.trans (rm' x)) (by dsimp [s]; omega) (by omega)
    (by rwa [←cnt] at parity) (by dsimp [s]; omega)
  let u := Coloring.mk (G := H.lineGraph) (fun a => f (.inl a)) (fun {_ _} xy => f.valid (sum_adj_inl.mpr xy))
  let v := Coloring.mk (G := K.lineGraph) (fun a => f (.inr a)) (fun {_ _} xy => f.valid (sum_adj_inr.mpr xy))
  let p : PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D) := {
    boundary := c
    inside := u
    outside := v
    matching := proper
    parity := odd
    uses := fun i => bounded_request_classes (p := O.card) (by omega) enough (by rw [←cnt]; exact small i)
    innerAvoid := fun a b _ => (no (.inl a)).2 b
    outerAvoid := fun a b _ _ _ => (no (.inr a)).2 b }
  refine ⟨p,fun i hi => (p.support_off_inside i (fun a h => (no (.inl a)).1 (h ▸ hi))).trans (one i hi).le⟩

end Conformability
