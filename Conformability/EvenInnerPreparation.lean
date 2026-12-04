import Conformability.EvenCorePreparation
import Conformability.DegreeTwoPairs
import Conformability.DegreeTwoSubdivision

/-! The even-core preparation with the extra degree-two condition for its inner coloring. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

variable {S U : Type*} [Fintype S] [Fintype U]
variable {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ}

private theorem full_palette (p : EvenCorePreparation G D) (cap : ∀ v, G.degree v ≤ D)
    {s : S} (full : (shoreGraph G).degree s = D) {i : Fin (D+1)} (ne : i ≠ p.inner s) :
    i ∈ p.palette s := by
  have zero := coreBoundary_fiber_card G cap s
  rw [full,Nat.sub_self,card_eq_zero] at zero
  unfold EvenCorePreparation.palette coreOmissions
  rw [zero,image_empty]
  simpa using ne

/-- Every fixed degree-two obstruction of the local star criterion is removed
while constructing the boundary coloring. -/
theorem even_inner_preparation (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ)
    (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card S + Fintype.card U + 1 ≤ 2*D)
    (large : D+1 ≤ Fintype.card S) (even : Even (Fintype.card S)) (six : 6 ≤ D)
    (conf : Conformable (shoreGraph G) D) (room : Fintype.card S + deficiency (shoreGraph G) D ≤ 2*(D+1))
    (budget : deficiency (shoreGraph G) D + 2 ≤ D) (cut : Fintype.card (CrossingAt G)+2 ≤ D)
    (noStar : Fintype.card S + deficiency (shoreGraph G) D = 2*(D+1) →
      D+1 ≤ 2*deficiency (shoreGraph G) D → ∀ u,
      (univ.filter (fun e : CoreBoundaryEdge G D => boundaryOuter e = some u)).card ≠
        Fintype.card (CoreBoundaryEdge G D))
    (excluded : Even D → ∀ a b : Fin (D+1), a ≠ b → ¬ Occurs (subdividedClique a b) (shoreGraph G)) :
    ∃ p : EvenCorePreparation G D, ∀ x, (shoreGraph G).degree x = 2 → ∀ i ∈ p.palette x,
      ∃ y, (shoreGraph G).Adj x y ∧ i ∈ p.palette y := by
  classical
  let J := shoreGraph G
  by_cases existsTwo : ∃ x, J.degree x = 2
  · obtain ⟨x,dx⟩ := existsTwo
    have jcap (s : S) : J.degree s ≤ D := by
      have ds := splitDegree G s
      have := cap (.inl s)
      change (shoreGraph G).degree s ≤ D
      omega
    obtain ⟨card,mass,full⟩ := degree_two_core_order J x dx even large jcap budget room excluded
    obtain ⟨y,z,yz,neigh⟩ := card_eq_two.mp ((J.card_neighborFinset_eq_degree x).trans dx)
    obtain ⟨c,bound,single,pair,apart⟩ := degree_two_three_pairs J D jcap card six x y z yz neigh
    let E := CoreBoundaryEdge G D
    let center : E → S := coreBoundaryInner
    let I := singletonColors c
    have row (s : S) : (univ.filter (fun e => center e = s)).card = D-J.degree s := coreBoundary_fiber_card G cap s
    have total : Fintype.card E = deficiency J D := by
      have h := sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset S) center
      simp at h
      rw [← h]
      exact sum_congr rfl fun s _ => row s
    have scount : I.card = D-2 := (classesOfSize_eq_card c 1).symm.trans single
    have allows (i : Fin (D+1)) (hi : i ∈ I) : ∃ e : E, c (center e) ≠ i := by
      have atX := row x
      rw [dx] at atX
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < (univ.filter (fun e => center e = x)).card by omega)
      refine ⟨e,fun eq => ?_⟩
      have same : c x = i := ((mem_filter.mp he).2 ▸ eq)
      have one : colorClassSize (fun v => c v) i = 1 := (mem_filter.mp hi).2
      rw [same] at pair
      omega
    obtain ⟨col,label,agrees,vinj,a,bproper⟩ := (graph_boundary_extension_iff G
      (Sigma.fst : CorePrivateLeaf G D → S) c I (scount.trans (total.trans mass).symm)
      (by simp only [Fintype.card_fin]; omega) (by simp only [Fintype.card_fin]; omega) allows).mpr (by
        intro u hit
        have eq : Fintype.card S + deficiency (shoreGraph G) D = 2*(D+1) := by change _+deficiency J D = _; omega
        have high : D+1 ≤ 2*deficiency (shoreGraph G) D := by change _ ≤ 2*deficiency J D; omega
        exact False.elim (noStar eq high u hit))
    let p : EvenCorePreparation G D := ⟨c,bound,col,agrees,vinj,label,a,bproper⟩
    refine ⟨p,?_⟩
    intro w dw i _
    have wx : w = x := by
      by_contra ne
      have eq := full w ne
      change J.degree w = 2 at dw
      omega
    subst w
    have xy : J.Adj x y := (J.mem_neighborFinset x y).mp (neigh ▸ mem_insert_self _ _)
    have xz : J.Adj x z := (J.mem_neighborFinset x z).mp (neigh ▸ mem_insert_of_mem (mem_singleton_self _))
    by_cases iy : i = c y
    · exact ⟨z,xz,full_palette p cap (full z xz.ne.symm) (by change i ≠ c z; exact iy ▸ apart)⟩
    · exact ⟨y,xy,full_palette p cap (full y xy.ne.symm) iy⟩
  · obtain ⟨p⟩ := even_core_preparation G D cap order large even conf room (by omega) cut noStar
    exact ⟨p,fun x dx => False.elim (existsTwo ⟨x,dx⟩)⟩

end Conformability
