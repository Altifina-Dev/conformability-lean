import Conformability.TerminalExtraMark
import Conformability.SingleLargeTwoComponents

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- An unmarked clique of threshold order exhausts the degree at each of
its vertices. Consequently it is a whole residual connected component. -/
theorem terminal_unmarked_component_bound (c : G.Coloring (Fin (D+1))) (i : Fin (D+1))
    (cap : ∀ v, G.degree v ≤ D)
    (C : (requestGraph G (cls c i) ∅).ConnectedComponent) (U : Finset V)
    (sub : U ⊆ residualComponentVertices (cls c i) ∅ C)
    (dense : ∀ v ∈ U, sz c i ≤ (classNeighbors c v i).card+1)
    (clique : D-sz c i+2 ≤ U.card → ∀ u ∈ U, ∀ v ∈ U, u≠v → G.Adj u v) :
    U.card ≤ D-sz c i+2 ∧
      (U.card=D-sz c i+2 → U=residualComponentVertices (cls c i) ∅ C) := by
  classical
  let I := cls c i
  let K := requestGraph G I ∅
  let A := residualComponentVertices I ∅ C
  have far : Disjoint U I := Finset.disjoint_left.mpr fun w wu =>
    mem_compl.mp (((component_cells_partition (G := G) I ∅).1 C).2 (sub wu))
  by_cases small : U.card<D-sz c i+2
  · exact ⟨small.le,fun h => False.elim (by omega)⟩
  have adj := clique (by omega)
  let N (u : V) := U.erase u ∪ classNeighbors c u i
  have neighbors (u : V) (hu : u∈U) : N u ⊆ G.neighborFinset u := by
    intro w hw
    rcases mem_union.mp hw with a|b
    · obtain ⟨ne,uw⟩ := mem_erase.mp a
      exact (G.mem_neighborFinset u w).mpr (adj u hu w uw ne.symm)
    · exact (mem_filter.mp b).1
  have count (u : V) (hu : u∈U) : (N u).card+1 = U.card+(classNeighbors c u i).card := by
    have d : Disjoint (U.erase u) (classNeighbors c u i) := far.mono (erase_subset _ _)
      (fun w h => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2⟩)
    have m := card_union_of_disjoint d
    have t := card_erase_add_one hu
    change (N u).card = _ at m
    omega
  have per (u : V) (hu : u∈U) : (N u).card≤D := by
    have t := card_le_card (neighbors u hu)
    rw [card_neighborFinset_eq_degree] at t
    exact t.trans (cap u)
  obtain ⟨u,hu⟩ := card_pos.mp (show 0<U.card by omega)
  have size := count u hu
  have deg := per u hu
  have see := dense u hu
  refine ⟨by omega,?_⟩
  intro eq
  have closed {x y : {v : V // v ∉ I}} (reach : K.Adj x y) (xu : x.val ∈ U) : y.val ∈ U := by
    have lower := count x.val xu
    have high := dense x.val xu
    have ge : D ≤ (N x.val).card := by omega
    have equal : N x.val = G.neighborFinset x.val :=
      eq_of_subset_of_card_le (neighbors _ xu) (by rw [card_neighborFinset_eq_degree];exact (cap _).trans ge)
    have edge : G.Adj x.val y.val := (deleteEdges_adj.mp reach).1
    have yy := (G.mem_neighborFinset _ _).mpr edge
    rw [←equal] at yy
    rcases mem_union.mp yy with left|right
    · exact (mem_erase.mp left).2
    · exact False.elim (y.property (mem_filter.mpr ⟨mem_univ _,(mem_filter.mp right).2⟩))
  have propagate {x y : {v : V // v ∉ I}} (p : K.Walk x y) (xu : x.val∈U) : y.val∈U := by
    induction p with
    | nil => exact xu
    | cons h _ ih => exact ih (closed h xu)
  apply subset_antisymm sub
  intro v hv
  obtain ⟨x,hx,xu⟩ := mem_image.mp (sub hu)
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hv
  have xx := (C.mem_supp_iff x).mp (Set.mem_toFinset.mp hx)
  have yy := (C.mem_supp_iff y).mp (Set.mem_toFinset.mp hy)
  obtain ⟨p⟩ := ConnectedComponent.exact (xx.trans yy.symm)
  exact propagate p (xu ▸ hu)

end Conformability
