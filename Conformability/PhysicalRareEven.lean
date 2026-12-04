import Conformability.PhysicalGeneralBoundary
import Conformability.RareInnerSupport
import Conformability.ModerateOddBoundaryColoring
import Conformability.DenseOddBoundaryColoring
import Conformability.TwoEndBoundaryCount

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private sum_degree_bound from Conformability.ShoreEdgeConflicts
open private overlap_at_shores from Conformability.PhysicalGeneralBoundary
open private bounded_request_classes from Conformability.PhysicalReservedBoundary
open private compare_fintypes from Conformability.PhysicalSparseBoundary

set_option maxHeartbeats 1600000 in
/-- In even order the prescribed pair labels are the few even colors.
Each such color meets at most two inner vertices, and the sole even
color misses the core boundary entirely when the two-end bound holds. -/
theorem physical_rare_even {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D : ℕ) (A : Finset S) (B : Finset X) (O : Finset (Fin (D+1)))
    (cap : ∀ v, G.degree v ≤ D) (enough : 2 ≤ deficiency (shoreGraph G) D + O.card)
    (left : ∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (deficiency (shoreGraph G) D+O.card))
    (right : ∀ x, 2*(crossingAtOuter G x).card ≤ min D (deficiency (shoreGraph G) D+O.card))
    (pmax : O.card ≤ deficiency (shoreGraph G) D) (parity : O.card%2 = deficiency (shoreGraph G) D%2)
    (tiny : 100*(D+1-O.card+A.card+B.card+1) ≤ D)
    (budget : 100*deficiency (shoreGraph G) D ≤ (D/2)*D)
    (limit : ∀ u∈A, ∀ v∈A, (shoreGraph G).Adj u v → (D-(shoreGraph G).degree u)+(D-(shoreGraph G).degree v)<D) :
    ∃ p : PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D),
      (∀ i∉O, (p.innerSupport i).card ≤ 2) ∧ (O.card=D → ∀ i∉O, (p.innerSupport i).card=0) ∧
      (O.card=deficiency (shoreGraph G) D → O.card+2 ≤ D+1 → ∃ i∉O, (p.innerSupport i).card=0) := by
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
  have op := O.card_le_univ
  rw [Fintype.card_fin] at op
  have eqpar : O.card%2 = e%2 := by rwa [cnt]
  have present : O.card ≤ e := by rwa [cnt]
  let hit (t) := boundaryHits l r (ends t)
  have size (t) : (hit t).card ≤ D :=
    (two_end_boundary_count l r _ (two t) d lm (fun x => rm x _)).trans (by dsimp [d]; omega)
  have classes : ∃ (c : E → Fin (D+1)) (f : T.Coloring (Fin (D+1))), RequestMatching l r c ∧
      (∀ j, (requestClass c j).card%2=1 ↔ j∈O) ∧ (∀ j, d*(requestClass c j).card ≤ e+d) ∧
      (∀ j∉O, (requestClass c j).card ≤ 2) ∧ (O.card=D → ∀ j∉O, requestClass c j=∅) ∧
      (∀ t, f t∉(hit t).image c) ∧
      (∀ t, f t∉O → (∀ b, c b≠f t) ∧ O⊆(hit t).image c) ∧ ∀ t u, f t∉O → f u∉O → t=u := by
    by_cases mid : 4*e ≤ 5*D
    · exact moderate_odd_boundary_coloring l r D (by omega) T hit (2*z) O
        (overlap_at_shores l r (core_boundary_simple G D) ends two d dpos lm (fun x => rm x _))
        (fun t => deg t _) size (by change e+d+2*(2*z)+4 ≤ 2*O.card; dsimp [d,z]; omega) mid
        lm (fun x => rm x _) (by change D/2 ≤ e; omega) present eqpar (by change D ≤ e+O.card; omega)
    · let h := e/d+1
      have pos : 0 < d := by omega
      have prod := Nat.div_mul_le_self e d
      have budget' : 100*e ≤ d*D := by rw [cnt]; exact budget
      have scale : 100*(e/d) ≤ D := Nat.le_of_mul_le_mul_right
        (show 100*(e/d)*d ≤ D*d by nlinarith [Nat.mul_le_mul_left 100 prod]) pos
      obtain ⟨c,f,proper,odd,small,blank,no⟩ := dense_odd_boundary_coloring l r D T ends two (2*z) h
        (fun t => deg t _) O (by omega) (by change 5*d ≤ 2*e; dsimp [d]; omega) (Nat.lt_mul_div_succ e pos).le
        (by dsimp [h,d]; dsimp [d] at scale; omega) (by dsimp [h,z,d]; dsimp [d] at scale; omega)
        lm (fun x => rm x _) present eqpar
      exact ⟨c,f,proper,odd,small,fun j hj => by simp [blank j hj],fun _ => blank,
        fun t => by simpa only [hit,mem_image] using (no t).2,
        fun t ht => (ht (no t).1).elim,fun t _ ht _ => (ht (no t).1).elim⟩
  obtain ⟨c,f,proper,odd,small,few,sole,no,special,unique⟩ := classes
  let u := Coloring.mk (G := H.lineGraph) (fun a => f (.inl a)) (fun {_ _} xy => f.valid (sum_adj_inl.mpr xy))
  let v := Coloring.mk (G := K.lineGraph) (fun a => f (.inr a)) (fun {_ _} xy => f.valid (sum_adj_inr.mpr xy))
  have uses (i) : (requestClass c i).card ≤ 4+4*deficiency (shoreGraph G) D/D := by
    apply bounded_request_classes (p := O.card) (by omega) enough
    rw [min_eq_left (by omega : D/2 ≤ (deficiency (shoreGraph G) D+O.card)/2),←cnt]
    exact small i
  let p : PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D) := {
    boundary := c
    inside := u
    outside := v
    matching := proper
    parity := odd
    uses := uses
    innerAvoid := by
      intro a b hb eq
      exact no (.inl a) (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,Sym2.mem_toFinset.mpr hb⟩,eq.symm⟩)
    outerAvoid := by
      intro a b x h hb eq
      apply no (.inr a)
      simp only [mem_image]
      refine ⟨b,?_,eq.symm⟩
      change b ∈ boundaryHits l r (.inr (rightEnds a))
      simp only [boundaryHits,Sum.elim_inr,mem_filter,mem_univ,true_and]
      exact mem_map.mpr ⟨x,Sym2.mem_toFinset.mpr hb,h.symm⟩ }
  have inside (a) : p.inside a = f (.inl a) := rfl
  refine ⟨p,fun i hi => ?_,fun eq i hi => ?_,fun atCap twoEven => ?_⟩
  · by_cases occurs : ∃ a, p.inside a=i
    · obtain ⟨a,ha⟩ := occurs
      have exc : f (.inl a)∉O := by rwa [←inside,ha]
      apply p.support_one_inside i (fun b => by rw [←ha,inside]; exact (special _ exc).1 b) a
      intro t ht
      have bad : f (.inl t)∉O := by rwa [←inside,ht]
      exact Sum.inl.inj (unique _ _ bad exc)
    · exact (p.support_off_inside i (fun a h => occurs ⟨a,h⟩)).trans (few i hi)
  · apply Nat.eq_zero_of_le_zero
    apply (p.support_off_inside i ?_).trans
    · change (requestClass c i).card ≤ 0
      simp [sole eq i hi]
    · intro a ha
      have exc : f (.inl a)∉O := by rwa [←inside,ha]
      have many := (card_le_card (special _ exc).2).trans card_image_le
      have max := inner_two_end_boundary_count G D A cap limit a
      have same : (hit (.inl a)).card < D := max
      omega
  · have two : 2 ≤ Oᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨j,hj⟩ := card_pos.mp (by omega : 0<Oᶜ.card)
    have chooseLabel : ∃ i∉O, ∀ a, p.inside a≠i := by
      by_cases occurs : ∃ a, p.inside a=j
      · obtain ⟨a,ha⟩ := occurs
        obtain ⟨i,hi⟩ := card_pos.mp (by rw [card_erase_of_mem hj]; omega : 0<(Oᶜ.erase j).card)
        obtain ⟨neq,out⟩ := mem_erase.mp hi
        refine ⟨i,mem_compl.mp out,fun t ht => ?_⟩
        have bad : f (.inl t)∉O := by rw [←inside,ht]; exact mem_compl.mp out
        have first : f (.inl a)∉O := by rw [←inside,ha]; exact mem_compl.mp hj
        have same : t=a := Sum.inl.inj (unique _ _ bad first)
        exact neq (ht.symm.trans (same ▸ ha))
      · exact ⟨j,mem_compl.mp hj,fun a h => occurs ⟨a,h⟩⟩
    obtain ⟨i,hi,unused⟩ := chooseLabel
    refine ⟨i,hi,Nat.eq_zero_of_le_zero ((p.support_off_inside i unused).trans ?_)⟩
    change (requestClass c i).card ≤ 0
    rw [PhysicalBoundaryData.blank_at_capacity c O (fun j hj => (odd j).mpr hj) (by rwa [←cnt] at atCap) i hi]
    simp

end Conformability
