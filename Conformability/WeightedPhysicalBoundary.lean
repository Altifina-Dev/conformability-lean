import Conformability.GroupedBoundaryColoring
import Conformability.WeightedBoundaryIdentification

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private sum_degree_bound from Conformability.ShoreEdgeConflicts
open private bounded_request_classes from Conformability.PhysicalReservedBoundary
open private compare_fintypes from Conformability.PhysicalSparseBoundary

/-- The weighted boundary coloring in the large-deficiency two-core case.
The estimate counts the actual inner vertices incident with the label
on a cut or private edge. The edges between high vertices on each shore
are colored at the same time. -/
theorem weighted_physical_boundary {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D : ℕ) (A : Finset S) (B : Finset X) (O : Finset (Fin (D+1)))
    (cap : ∀ v, G.degree v ≤ D) (left : ∀ v, 2*(D-(shoreGraph G).degree v) ≤ D)
    (right : ∀ x, 2*(crossingAtOuter G x).card ≤ D)
    (base : D ≤ deficiency (shoreGraph G) D + O.card) (edges : D/2 ≤ deficiency (shoreGraph G) D)
    (pmax : O.card ≤ deficiency (shoreGraph G) D) (parity : O.card%2 = deficiency (shoreGraph G) D%2)
    (even : O.card ≤ D) (tiny : 100*(A.card+B.card+1) ≤ D)
    (budget : 100*deficiency (shoreGraph G) D ≤ (D/2)*D)
    (w : S → ℝ) (b : ℝ) (bp : 0 ≤ b) (nonneg : ∀ x, 0 ≤ w x) (weight : ∀ x, w x ≤ b)
    (zero : ∀ x ∈ A, w x = 0) :
    ∃ p : PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D),
      ∀ i, ((D/2 : ℕ):ℝ)*(∑ v ∈ (requestClass p.boundary i).image coreBoundaryInner, w v) ≤
        2*((D/2 : ℕ):ℝ)*b+2*(∑ v, ((D-(shoreGraph G).degree v:ℕ):ℝ)*w v) := by
  classical
  let E := CoreBoundaryEdge G D
  let l : E → S := coreBoundaryInner
  let r : E → X ⊕ CorePrivateLeaf G D := coreBoundaryRight
  let d := D/2
  let z := A.card+B.card
  obtain ⟨cnt,er,pr⟩ := core_boundary_sizes G D cap
  have count : Fintype.card E = deficiency (shoreGraph G) D := cnt
  have size (v : S) : (requestClass l v).card = D-(shoreGraph G).degree v := by
    have eq : requestClass l v = univ.filter (fun e => coreBoundaryInner e = v) := by ext e; simp [l]
    rw [eq]; exact coreBoundary_fiber_card G cap v
  have bound (v : S) : (requestClass l v).card ≤ d := by rw [size]; dsimp [d]; have := left v; omega
  have lm (v : S) : Fintype.card {e // l e=v} ≤ d := by
    rw [Fintype.card_subtype]
    apply le_trans _ (bound v)
    apply Eq.le; apply congrArg Finset.card; ext e; simp
  have rm (v) (F : Fintype {e // r e=v}) : @Fintype.card {e // r e=v} F ≤ d := by
    rcases v with x|p
    · apply (compare_fintypes _ _).le.trans ((er x).le.trans _)
      dsimp [d]; have := right x; omega
    · apply (compare_fintypes _ _).le.trans ((pr p).le.trans _)
      dsimp [d]; omega
  obtain ⟨m,a,grouped,fixed,weights⟩ := BoundaryGroups.weighted_boundary_identification l w d (by dsimp [d]; omega)
    nonneg b bp weight bound
  let H := insideCenters (shoreGraph G) A
  let K := insideCenters (exteriorGraph G) B
  let j : X ↪ X ⊕ CorePrivateLeaf G D := ⟨Sum.inl,Sum.inl_injective⟩
  let T := H.lineGraph ⊕g K.lineGraph
  let rightEnds (e : K.edgeSet) := (shoreEdgeEnds K e).map j
  let ends : H.edgeSet ⊕ K.edgeSet ↪ Finset S ⊕ Finset (X ⊕ CorePrivateLeaf G D) := Function.Embedding.sumMap
    (shoreEdgeEnds H) ⟨rightEnds,fun u v eq => (shoreEdgeEnds K).injective (map_injective _ eq)⟩
  have two (t) : Sum.elim Finset.card Finset.card (ends t) = 2 := by
    rcases t with e|e
    · exact shore_edge_two H e
    · exact (card_map ..).trans (shore_edge_two K e)
  have unmerged (t s) (h : ends t = Sum.inl s) (x) (hx : x∈s) (v) (eq : a v=a x) : v=x := by
    rcases t with e|e
    · have he := Sum.inl.inj h
      change shoreEdgeEnds H e = s at he
      have inc := Sym2.mem_toFinset.mp (he ▸ hx : x∈(shoreEdgeEnds H e))
      obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp inc
      have ed := e.property
      rw [ey] at ed
      exact fixed _ _ (zero x ed.2.1) eq
    · cases h
  have lh (v : S) : H.degree v ≤ z := (card_le_card (fun y hy => ((H.mem_neighborFinset v y).mp hy).2.2)).trans
    (Nat.le_add_right A.card B.card)
  have rh (v : X) : K.degree v ≤ z := (card_le_card (fun y hy => ((K.mem_neighborFinset v y).mp hy).2.2)).trans
    (Nat.le_add_left B.card A.card)
  obtain ⟨c,f,proper,odd,small,no⟩ := grouped_boundary_coloring l r a (core_boundary_simple G D) T ends two unmerged
    D (2*z) O (by dsimp [z]; omega) (fun t => sum_degree_bound H.lineGraph K.lineGraph (2*z)
      (shore_conflict_degree H z lh) (shore_conflict_degree K z rh) t _)
    (by rw [count]; exact base) (by rwa [count]) (by rwa [count]) even lm (fun x => rm x _)
    (fun v => (compare_fintypes _ _).le.trans (grouped v)) (by rwa [count]) (by rwa [count])
  let u := Coloring.mk (G := H.lineGraph) (fun e => f (.inl e)) (fun {_ _} xy => f.valid (sum_adj_inl.mpr xy))
  let v := Coloring.mk (G := K.lineGraph) (fun e => f (.inr e)) (fun {_ _} xy => f.valid (sum_adj_inr.mpr xy))
  have physical : RequestMatching l r c := fun x y hue h => proper x y hue (h.imp (congrArg a) id)
  have use (i) : (requestClass c i).card ≤ 4+4*deficiency (shoreGraph G) D/D := by
    apply bounded_request_classes (p := O.card) (by omega) (by omega)
    rw [min_eq_left (by omega : D/2 ≤ (deficiency (shoreGraph G) D+O.card)/2),←count]
    exact small i
  have inner (e : H.edgeSet) (b : E) (hit : l b∈e.val) : u e ≠ c b := fun eq =>
    no (.inl e) (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,Sym2.mem_toFinset.mpr hit⟩,eq.symm⟩)
  have outer (e : K.edgeSet) (b : E) (x) (hh : r b = j x) (hit : x∈e.val) : v e ≠ c b := by
    intro eq
    apply no (.inr e)
    simp only [mem_image]; refine ⟨b,?_,eq.symm⟩
    change b ∈ boundaryHits l r (.inr (rightEnds e))
    simp only [boundaryHits,Sum.elim_inr,mem_filter,mem_univ,true_and]
    exact mem_map.mpr ⟨x,Sym2.mem_toFinset.mpr hit,hh.symm⟩
  refine ⟨⟨c,physical,odd,use,u,v,inner,outer⟩,fun i => ?_⟩
  have inj : Set.InjOn (a ∘ l) (requestClass c i : Set E) := fun x hx y hy eq =>
    proper x y ((mem_requestClass.mp hx).trans (mem_requestClass.mp hy).symm) (.inl eq)
  simpa only [size] using weights (requestClass c i) inj

end Conformability
