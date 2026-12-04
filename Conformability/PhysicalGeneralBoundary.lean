import Conformability.DenseBoundaryColoring
import Conformability.PhysicalSparseBoundary
import Conformability.PhysicalReservedBoundary

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private sum_degree_bound from Conformability.ShoreEdgeConflicts
open private bounded_request_classes from Conformability.PhysicalReservedBoundary
open private compare_fintypes from Conformability.PhysicalSparseBoundary

private theorem overlap_at_shores {E L R T : Type*} [Fintype E] (l : E → L) (r : E → R)
    (inject : Function.Injective (fun e => (l e,r e))) (ends : T ↪ (Finset L ⊕ Finset R))
    (two : ∀ t, Sum.elim Finset.card Finset.card (ends t)=2)
    (d : ℕ) (large : 4 ≤ d) (lm : ∀ a, Fintype.card {e // l e=a} ≤ d)
    (rm : ∀ a, Fintype.card {e // r e=a} ≤ d) (x y : T) (ne : x ≠ y) :
    (boundaryHits l r (ends x) ∩ boundaryHits l r (ends y)).card ≤ d := by
  classical
  have sx := two x
  have sy := two y
  have xy : ends x ≠ ends y := fun eq => ne (ends.injective eq)
  cases hx : ends x with
  | inl a =>
    cases hy : ends y with
    | inl b =>
      rw [hx,hy] at xy
      exact boundary_overlap_same_side l a b (by simpa [hx] using sx) (by simpa [hy] using sy)
        (fun eq => xy (congrArg Sum.inl eq)) d lm
    | inr b => exact (boundary_overlap_opposite l r inject a b (by simpa [hx] using sx) (by simpa [hy] using sy)).trans large
  | inr a =>
    cases hy : ends y with
    | inl b =>
      rw [inter_comm]
      exact (boundary_overlap_opposite l r inject b a (by simpa [hy] using sy) (by simpa [hx] using sx)).trans large
    | inr b =>
      rw [hx,hy] at xy
      exact boundary_overlap_same_side r a b (by simpa [hx] using sx) (by simpa [hy] using sy)
        (fun eq => xy (congrArg Sum.inr eq)) d rm

set_option maxHeartbeats 1000000 in
/-- The physical boundary coloring used in both one-core cases. When few
even labels remain, use the tight-edge argument or split the equitable
matchings until all extra edges have enough choices. -/
theorem physical_general_boundary {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D : ℕ) (A : Finset S) (B : Finset X) (O : Finset (Fin (D+1)))
    (cap : ∀ v, G.degree v ≤ D) (enough : 2 ≤ deficiency (shoreGraph G) D + O.card)
    (left : ∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (deficiency (shoreGraph G) D+O.card))
    (right : ∀ x, 2*(crossingAtOuter G x).card ≤ min D (deficiency (shoreGraph G) D+O.card))
    (pmax : O.card ≤ deficiency (shoreGraph G) D) (parity : O.card%2 = deficiency (shoreGraph G) D%2)
    (even : O.card ≤ D) (tiny : 100*(A.card+B.card+1) ≤ D)
    (budget : 100*deficiency (shoreGraph G) D ≤ (D/2)*D) :
    Nonempty (PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D)) := by
  classical
  by_cases reserve : O.card+2*(A.card+B.card+1) ≤ D+1
  · exact physical_reserved_boundary G D A B O cap (by omega) enough left right pmax parity (by omega) reserve
  by_cases sparse : deficiency (shoreGraph G) D < D
  · obtain ⟨p⟩ := physical_sparse_boundary G D A B O cap (by omega) sparse (by omega) pmax parity left right
    have size : 2 ≤ 4+4*deficiency (shoreGraph G) D/D := (by decide : 2 ≤ 4).trans (Nat.le_add_right 4 _)
    exact ⟨{p with uses := fun i => (p.uses i).trans size}⟩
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
  let j : X ↪ X ⊕ CorePrivateLeaf G D := ⟨Sum.inl,Sum.inl_injective⟩
  let T := H.lineGraph ⊕g K.lineGraph
  let rightEnds (a : K.edgeSet) := (shoreEdgeEnds K a).map j
  let ends : H.edgeSet ⊕ K.edgeSet ↪ Finset S ⊕ Finset (X ⊕ CorePrivateLeaf G D) := Function.Embedding.sumMap
    (shoreEdgeEnds H) ⟨rightEnds,fun a b eq => (shoreEdgeEnds K).injective (map_injective _ eq)⟩
  have two (t) : Sum.elim Finset.card Finset.card (ends t) = 2 := by
    cases t with
    | inl a => exact shore_edge_two H a
    | inr a => exact (card_map ..).trans (shore_edge_two K a)
  have lh (s : S) : H.degree s ≤ z := (card_le_card (fun w hw => ((H.mem_neighborFinset s w).mp hw).2.2)).trans
    (Nat.le_add_right A.card B.card)
  have rh (x : X) : K.degree x ≤ z := (card_le_card (fun w hw => ((K.mem_neighborFinset x w).mp hw).2.2)).trans
    (Nat.le_add_left B.card A.card)
  have deg (t) (F : Fintype (T.neighborSet t)) : @SimpleGraph.degree _ T t F ≤ 2*z :=
    sum_degree_bound H.lineGraph K.lineGraph (2*z) (shore_conflict_degree H z lh) (shore_conflict_degree K z rh) t F
  have dpos : 4 ≤ d := by dsimp [d]; omega
  have ec : D ≤ e := by omega
  have classes : ∃ (c : E → Fin (D+1)) (f : T.Coloring (Fin (D+1))), RequestMatching l r c ∧
      (∀ i, (requestClass c i).card%2=1 ↔ i∈O) ∧ (∀ i, d*(requestClass c i).card ≤ e+d) ∧
      ∀ t, f t ∉ (boundaryHits l r (ends t)).image c := by
    by_cases mid : 4*e ≤ 5*D
    · apply moderate_boundary_coloring l r D (by omega) T (fun t => boundaryHits l r (ends t)) (2*z)
        (overlap_at_shores l r (core_boundary_simple G D) ends two d dpos lm (fun x => rm x _)) (fun t => deg t _)
        (by change e+D/2+2*(2*z)+4 ≤ 2*(D+1); dsimp [z]; omega) O even
        (by change D/2 ≤ e; omega) (fun a => (Nat.mul_le_mul_left 2 (lm a)).trans (by dsimp [d]; omega))
        (fun a => (Nat.mul_le_mul_left 2 (rm a _)).trans (by dsimp [d]; omega)) (by omega) (by rwa [←cnt] at parity)
        (by omega)
    · let h := e/d+1
      have pos : 0 < d := by omega
      have prod := Nat.div_mul_le_self e d
      have budget' : 100*e ≤ d*D := by rw [cnt]; exact budget
      have scale : 100*(e/d) ≤ D := Nat.le_of_mul_le_mul_right
        (show 100*(e/d)*d ≤ D*d by nlinarith [Nat.mul_le_mul_left 100 prod]) pos
      apply dense_boundary_coloring l r D T ends two (2*z) h (fun t => deg t _) O (by omega)
        (by dsimp [d] at *; omega) (Nat.lt_mul_div_succ e pos).le
        (by dsimp [h,d]; dsimp [d] at scale; omega)
        (by dsimp [h,z,d]; dsimp [d] at scale; omega)
        lm (fun x => rm x _) (by omega) (by rwa [←cnt] at parity)
  obtain ⟨c,f,proper,odd,small,no⟩ := classes
  let u := Coloring.mk (G := H.lineGraph) (fun a => f (.inl a)) (fun {_ _} xy => f.valid (sum_adj_inl.mpr xy))
  let v := Coloring.mk (G := K.lineGraph) (fun a => f (.inr a)) (fun {_ _} xy => f.valid (sum_adj_inr.mpr xy))
  refine ⟨⟨c,proper,odd,fun i => ?_,u,v,?_,?_⟩⟩
  · apply bounded_request_classes (p := O.card) (by omega) enough
    rw [min_eq_left (by omega : D/2 ≤ (deficiency (shoreGraph G) D+O.card)/2),←cnt]
    exact small i
  · intro a b hit eq
    exact no (.inl a) (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,Sym2.mem_toFinset.mpr hit⟩,eq.symm⟩)
  · intro a b x h hit eq
    apply no (.inr a)
    simp only [mem_image]
    refine ⟨b,?_,eq.symm⟩
    change b ∈ boundaryHits l r (.inr (rightEnds a))
    simp only [boundaryHits,Sum.elim_inr,mem_filter,mem_univ,true_and]
    exact mem_map.mpr ⟨x,Sym2.mem_toFinset.mpr hit,h.symm⟩

end Conformability
