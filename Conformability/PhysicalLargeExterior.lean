import Conformability.LargeExteriorVertexGroups
import Conformability.HighVertexLabels
import Conformability.PhysicalBoundaryLists

/-! Actual boundary and high–high labels in the large-exterior vertex assignment. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation
open private filter_size from Conformability.PhysicalBoundaryLists

namespace PhysicalBoundaryData

private theorem remaining_pool_sizes {C : Type*} [Fintype C] (P I Q : Finset C) :
    P.card ≤ (P \ (I ∪ Q)).card + (I.card+Q.card) ∧
      Fintype.card C ≤ (P ∪ (I ∪ Q))ᶜ.card + (P.card + (I.card+Q.card)) := by
  classical
  have total := card_union_le I Q
  have pcover : P ⊆ (P \ (I ∪ Q)) ∪ (I ∪ Q) := by
    intro i hi; by_cases h : i ∈ I ∪ Q
    · exact mem_union_right _ h
    · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,h⟩)
  have pbound := (card_le_card pcover).trans (card_union_le _ _)
  have singles := card_union_le P (I ∪ Q)
  rw [card_compl]
  omega

set_option maxHeartbeats 1300000 in
/-- Corollary 3.11(2), up to all vertex colors. The numerical estimates refer
only to the two high vertex sets, the boundary color-class bound, the size of
the prescribed pair pool, and the original graph degrees. -/
theorem color_large_exterior {S X : Type*} [Fintype S] [Fintype X] [Nonempty S]
    {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj] {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}
    (p : PhysicalBoundaryData G D A B O k) (P : Finset (Fin (D+1))) (t : ℕ)
    (cap : ∀ v, G.degree v ≤ D) (size : Fintype.card S = D+1+P.card)
    (inner : ∀ v, 2*(D-(shoreGraph G).degree v) ≤ D) (outer : ∀ v, 2*(crossingAtOuter G v).card ≤ D)
    (lowIn : ∀ v ∉ A, D-(shoreGraph G).degree v ≤ t) (lowOut : ∀ v ∉ B, (crossingAtOuter G v).card ≤ t)
    (few : 4*(A.card+B.card) ≤ D) (ext : Fintype.card X+B.card+2*t ≤ D+1)
    (ratio : 2*(P.card+t+1)*(max P.card (D/2)+k+2*(A.card+B.card)) <
      (Fintype.card S-A.card)*(P.card-A.card))
    (partners : 2*(A.card+B.card)+k ≤ P.card)
    (pairRoom : 2*t+k+A.card+B.card < P.card) (singleRoom : 2*t+k+A.card+B.card+P.card < D+1) :
    ∃ c : G.Coloring (Fin (D+1)), (∀ v, c v ∉ p.ban v) ∧ Function.Injective (fun x : X => c (.inr x)) ∧
      ∀ i, (univ.filter (fun v : S => c (.inl v)=i)).card = if i ∈ P then 2 else 1 := by
  classical
  obtain ⟨I,Q,dis,f,g,goodI,goodQ,iSize,qSize⟩ := distinct_high_labels A B p.ban (by
    intro a _
    have := (p.ban_inner a cap).1
    have := inner a
    rw [Fintype.card_fin]; omega) (by
    intro x _
    have := p.ban_outer x cap
    have := outer x
    rw [Fintype.card_fin]; omega)
  let centers : I ↪ S := f.toEmbedding.trans (Function.Embedding.subtype (fun s => s ∈ A))
  have allCenters : univ.map centers = A := by
    ext v
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_map.mp h
      exact (f i).property
    · intro h
      obtain ⟨i,hi⟩ := f.surjective ⟨v,h⟩
      exact mem_map.mpr ⟨i,mem_univ _,congrArg Subtype.val hi⟩
  have jcap (s : S) : (shoreGraph G).degree s ≤ D := by have := splitDegree G s; have := cap (.inl s); omega
  have adjCount (x : X) : (univ.filter (fun s : S => G.Adj (.inr x) (.inl s))).card = (crossingAtOuter G x).card := by
    apply card_bij (fun s h => (⟨(s,x),(mem_filter.mp h).2.symm⟩ : CrossingAt G))
    · intro s hs; exact mem_filter.mpr ⟨mem_univ _,rfl⟩
    · intro s _ v _ h; exact congrArg (fun e : CrossingAt G => e.val.1) h
    · rintro ⟨⟨s,y⟩,ad⟩ hy
      have eq : y=x := (mem_filter.mp hy).2
      subst y; exact ⟨s,mem_filter.mpr ⟨mem_univ _,ad.symm⟩,rfl⟩
  have col (i : Fin (D+1)) : (univ.filter (fun s : S => s ∉ A ∧ i ∈ p.ban (.inl s))).card ≤ k := by
    let L := univ.filter (fun v => i ∈ boundaryIncidences coreBoundaryInner p.boundary v)
    have bd : L.card ≤ k := (filter_size _ _ _ _).le.trans
      ((boundary_label_vertices coreBoundaryInner p.boundary i).trans (p.uses i))
    apply (card_le_card ?_).trans bd
    intro v hv
    obtain ⟨low,hit⟩ := (mem_filter.mp hv).2
    refine mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (mem_union.mp hit).resolve_right (fun h => low (inside_incident_high _ _ p.inside v i h))
  obtain ⟨pbound,sbound⟩ := remaining_pool_sizes P I Q
  rw [Fintype.card_fin] at sbound
  obtain ⟨c,legal,_,_,inj,sz⟩ := large_exterior_vertex_groups G I Q P dis centers B g p.ban D t k (Fintype.card_fin _)
    (by simpa using size) jcap (by
      rw [allCenters]; exact fun v h => ⟨lowIn v h,((p.ban_inner v cap).2 h).trans (lowIn v h)⟩)
    (by simpa only [allCenters] using col) goodI goodQ (by intro i; rw [adjCount]; exact outer _) (by
      intro x hx; rw [Fintype.card_fin,adjCount]
      have := p.ban_outer x cap; have := lowOut x hx; omega) (by simpa only [iSize,qSize] using ratio)
    (by simpa only [iSize,qSize] using partners) (by omega) (by omega)
  refine ⟨c,legal,inj,fun i => ?_⟩
  have count := sz i
  rw [boundaryGroupSize_fin] at count
  change colorClassSize (fun s => c (.inl s)) i = _
  by_cases h : i ∈ P <;> simpa only [h,ite_true,ite_false] using count

end PhysicalBoundaryData
end Conformability
