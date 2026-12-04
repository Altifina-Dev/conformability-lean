import Conformability.PlaceAllowedHighGroups
import Conformability.FinishLargeExteriorVertices
import Conformability.LowComplementMatching

/-! The complete vertex grouping in the large-exterior case of Corollary 3.11(2). -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 1300000 in
/-- Starting with the already chosen high colors, the actual complement on
the low inner vertices supplies the partners and the ordinary pairs. All
vertices of both shores are colored, with the specified inner class sizes. -/
theorem large_exterior_vertex_groups {S U C : Type*} [Fintype S] [Fintype U] [Fintype C] [Nonempty S]
    (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (I O P : Finset C) (dis : Disjoint I O)
    (center : I ↪ S) (Z : Finset U) (E : ↥O ≃ ↥Z) (ban : S ⊕ U → Finset C)
    (D t k : ℕ) (sizeC : Fintype.card C=D+1) (sizeS : Fintype.card S=Fintype.card C+P.card)
    (cap : ∀ s, (shoreGraph G).degree s ≤ D)
    (cert : let H := univ.map center
      ∀ s ∉ H, D-(shoreGraph G).degree s ≤ t ∧ (ban (.inl s)).card ≤ t)
    (columns : ∀ i, (univ.filter (fun s => s ∉ univ.map center ∧ i ∈ ban (.inl s))).card ≤ k)
    (fixedInner : ∀ i, i.val ∉ ban (.inl (center i))) (fixedOuter : ∀ i, i.val ∉ ban (.inr (E i).val))
    (outerDegree : ∀ i, 2*(univ.filter (fun s : S => G.Adj (.inr (E i).val) (.inl s))).card ≤ D)
    (extRoom : ∀ u ∉ Z, Fintype.card U+(ban (.inr u)).card+
      (univ.filter (fun s : S => G.Adj (.inr u) (.inl s))).card ≤ Fintype.card C)
    (ratio : 2*(P.card+t+1)*(max P.card (D/2)+k+2*(I.card+O.card)) <
      (Fintype.card S-I.card)*(P.card-I.card))
    (partnerRoom : 2*(I.card+O.card)+k ≤ P.card)
    (pairRoom : 2*t+k < (P \ (I ∪ O)).card) (singleRoom : 2*t+k < (P ∪ (I ∪ O))ᶜ.card) :
    ∃ c : G.Coloring C, (∀ v, c v ∉ ban v) ∧ (∀ i, c (.inl (center i))=i.val) ∧
      (∀ i, c (.inr (E i).val)=i.val) ∧ Function.Injective (fun u => c (.inr u)) ∧
      ∀ i, boundaryGroupSize (fun s => c (.inl s)) i = if i ∈ P then 2 else 1 := by
  classical
  let H := univ.map center
  let J := shoreGraph G
  have sizeH : H.card=I.card := by simp [H]
  obtain ⟨K,big,ends,light,indep⟩ := low_complement_matching J H P.card D t
    (max P.card (D/2)+k+2*(I.card+O.card)) (sizeS.trans (congrArg (·+P.card) sizeC)) cap
    (fun s hs => (cert s hs).1) (by rwa [sizeH])
  let bad (i : C) := univ.filter (fun s : S => s ∉ H ∧ i ∈ ban (.inl s))
  let N (o : O) := univ.filter (fun s : S => G.Adj (.inr (E o).val) (.inl s))
  let outerBan (o : O) := (N o ∪ H) ∪ bad o.val
  let row (i : ↥(I ∩ P)) := Jᶜ.neighborFinset (center ⟨i.val,(mem_inter.mp i.property).1⟩) \ (H ∪ bad i.val)
  let safe (i : C) (s : S) := i ∉ ban (.inl s) ∧ ∀ o : O, o.val=i → ¬G.Adj (.inr (E o).val) (.inl s)
  have covered (i : I) : center i ∈ H := mem_map.mpr ⟨i,mem_univ _,rfl⟩
  have itotal : (I ∩ P).card ≤ I.card := card_le_card inter_subset_left
  have ptotal : (P \ (I ∪ O)).card ≤ P.card := card_le_card sdiff_subset
  have bc (i : C) : (bad i).card ≤ k := columns i
  have ii (i : C) (h : i ∈ I) (o : O) (eq : o.val=i) : False := disjoint_left.mp dis h (eq ▸ o.property)
  have chosen := place_allowed_high_groups J I O P dis center ends indep
    (fun j d i eq => light (j,d) (eq ▸ covered i)) row outerBan safe
    (fun i => ⟨fixedInner i,fun o eq => False.elim (ii _ i.property o eq)⟩)
    (fun i v hv z eq => (mem_sdiff.mp hv).2 (mem_union_left _ (eq ▸ covered z))) (by
      intro i v hv
      have noHigh : v ∉ H := fun h => (mem_sdiff.mp hv).2 (mem_union_left _ h)
      have no : i.val ∉ ban (.inl v) := fun h => (mem_sdiff.mp hv).2 (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,noHigh,h⟩))
      exact ⟨⟨no,fun o eq => False.elim (ii _ (mem_inter.mp i.property).1 o eq)⟩,
        ((Jᶜ.mem_neighborFinset _ _).mp (mem_sdiff.mp hv).1).2⟩) (by
      intro i v absent
      have noHigh : v ∉ H := fun h => absent (mem_union_left _ (mem_union_right _ h))
      have no : i.val ∉ ban (.inl v) := fun h => absent (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,noHigh,h⟩))
      refine ⟨no,fun o eq h => ?_⟩
      have e : o=i := Subtype.ext eq
      subst o
      exact absent (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)))) (by
      intro i
      have a := card_union_le (N i) H
      have b := card_union_le (N i ∪ H) (bad i.val)
      have capN : 2*(N i).card ≤ D := outerDegree i
      have := bc i.val
      change ((N i ∪ H) ∪ bad i.val).card + O.card ≤ Fintype.card (Fin K)
      rw [Fintype.card_fin]; omega) (by
      intro i
      let x := center ⟨i.val,(mem_inter.mp i.property).1⟩
      let A := Jᶜ.neighborFinset x
      have full : P.card ≤ A.card := by
        have bound : J.degree x ≤ D := cap x
        rw [show A.card=Jᶜ.degree x from Jᶜ.card_neighborFinset_eq_degree x,J.degree_compl,sizeS,sizeC]
        omega
      have sub : A ⊆ row i ∪ (H ∪ bad i.val) := by
        intro v hv; by_cases h : v ∈ H ∪ bad i.val
        · exact mem_union_right _ h
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hv,h⟩)
      have cnt := (card_le_card sub).trans (card_union_le _ _)
      have cnt' := card_union_le H (bad i.val)
      have := bc i.val
      omega) (by rw [Fintype.card_fin]; omega) sizeS
  obtain ⟨base,high,allowed,counts⟩ := chosen
  let given : Z ↪ C := E.symm.toEmbedding.trans (Function.Embedding.subtype (fun i => i ∈ O))
  obtain ⟨f,valid,inner,marked,inject,sizes⟩ := finish_large_exterior_vertices G P (I ∪ O) base ban Z given t k counts
    (fun v hv => (allowed v hv).1) (by
      intro v hv
      have out : v ∉ H := by rintro h; obtain ⟨i,_,rfl⟩ := mem_map.mp h; exact hv (high i ▸ mem_union_left _ i.property)
      exact (cert v out).2) (fun i => (card_le_card (fun s hs => by
      obtain ⟨lo,used⟩ := (mem_filter.mp hs).2
      refine mem_filter.mpr ⟨mem_univ _,?_,used⟩
      rintro h
      obtain ⟨j,_,rfl⟩ := mem_map.mp h
      exact lo (high j ▸ mem_union_left _ j.property))).trans (columns i)) pairRoom singleRoom (by
      intro z; obtain ⟨i,rfl⟩ := E.surjective z
      simpa [given] using And.intro (mem_union_right I i.property) (fixedOuter i)) (by
      intro z s eq
      let i := E.symm z
      have label : given z=i.val := rfl
      have highS : base s ∈ I ∪ O := eq ▸ mem_union_right _ i.property
      simpa [i] using (allowed s highS).2 i (eq.trans label).symm) extRoom
  exact ⟨f,valid,fun i => (inner _ (high i ▸ mem_union_left _ i.property)).trans (high i),
    fun i => by simpa [given] using marked (E i),inject,sizes⟩

end Conformability
