import Conformability.LoadedCoreGeometry
import Conformability.MarkedStarRequests
import Conformability.AdmissibleOddCore

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

set_option maxHeartbeats 900000 in
/-- Starting with the admissible ambient graph, choose a single exterior
preparation, star coloring and physical label tree. All prescribed
exterior omissions survive whenever an exterior vertex exists. -/
theorem admissible_marked_crossings (k : ℕ) (large : 10000≤k) :
    ∃ α : ℝ, 0<α ∧ ∃ N : ℕ, ∀ {V X : Type*} [Fintype V] [Fintype X]
      (G : SimpleGraph (V⊕X)) [DecidableRel G.Adj] {D : ℕ}, N≤D → Admissible G D →
      (∀ v, G.degree v≤D) → Fintype.card V+Fintype.card X+1≤2*D → Odd (Fintype.card V) →
      D+1+deficiency (shoreGraph G) D≤Fintype.card V →
      ∀ (A B U : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U →
      A∪B∪U=univ → (a:ℝ)≤α*D → U.card≤a →
      D≤A.card+a → A.card≤D+a → D≤B.card+a → B.card≤D+a →
      (∀ v∈A, D≤((shoreGraph G).neighborFinset v∩A).card+a) →
      (∀ v∈B, D≤((shoreGraph G).neighborFinset v∩B).card+a) →
      ∃ (prep : OddCorePreparation G D) (Z A' B' T : Finset V)
        (O' : V → Finset (Fin (D+1)))
        (p : ListEdgeColoring (touchingCenters (shoreGraph G) Z) (omissionPalette prep.inner O')),
        Z⊆U ∧ Z.card≤k ∧ A⊆A' ∧ B⊆B' ∧ T⊆U ∧ Disjoint A' B' ∧
        Disjoint A' (Z∪T) ∧ Disjoint B' (Z∪T) ∧ A'∪B'∪(Z∪T)=univ ∧ LegalOmissions prep.inner O' ∧
        (Nonempty X → O'=coreOmissions prep.boundary) ∧
        (∀ x : ↥Zᶜ, (p.free x.val).card=(afterStars (shoreGraph G) Z).degree x) ∧
        (∀ l, Even ((univ.filter (fun x : ↥Zᶜ => l∈p.free x.val)).card)) ∧
        (∃ R : PhysicalCrossingTree (shoreGraph G) A' B' Z D p.free, R.LoadAtMost (a+D/(k*k)+1)) := by
  obtain ⟨α,pos,N,paths⟩ := loaded_original_marked_paths k large
  refine ⟨α,pos,N,?_⟩
  intro V X ftV ftX G dec D big admissible cap order odd room A B U a ab au bu cover ascale us
    lowerA upperA lowerB upperB left right
  have standard : dec=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dec
  obtain ⟨prep,_,_,_⟩ := odd_core_preparation_of_admissible G D admissible cap odd room order
  let J := shoreGraph G
  have capJ (v : V) : J.degree v≤D := by have := splitDegree G v;have := cap (.inl v);change (shoreGraph G).degree v≤D;omega
  obtain ⟨Z,A',B',T,O',p,zu,zs,_,aa,bb,tu,dis,az,bz,part,legal,keep,tree⟩ :=
    paths prep.inner (coreOmissions prep.boundary) prep.extremal prep.omissions
      (fun _ hv => (mem_filter.mp hv).2) (.inr (fun _ hv => mem_filter.mpr ⟨mem_univ _,hv⟩))
      big capJ (by omega) room A B U a ab au bu cover ascale us lowerA upperA lowerB upperB left right
  obtain ⟨rows,cols⟩ := marked_star_exact_even prep.inner legal odd capJ Z p
  refine ⟨prep,Z,A',B',T,O',p,zu,zs,aa,bb,tu,dis,az,bz,part,legal,?_,rows,cols,tree⟩
  intro non
  have := Fintype.card_pos_iff.mpr non
  exact keep (by omega)
end Conformability.CrossingSelection
