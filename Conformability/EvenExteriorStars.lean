import Conformability.EvenCorePreparation
import Conformability.MultiStarColoring

/-! Coloring the prescribed exterior stars of an even core, Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {S U : Type*} [Fintype S] [Fintype U]
variable {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ}

abbrev exteriorGraph (G : SimpleGraph (S ⊕ U)) := G.comap (Sum.inr : U → S ⊕ U)

noncomputable def crossingAtOuter (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (u : U) :=
  univ.filter (fun e : CrossingAt G => e.val.2 = u)

noncomputable def EvenCorePreparation.exteriorPalette (p : EvenCorePreparation G D) (u : U) :=
  (insert (p.col (.inr u)) ((crossingAtOuter G u).image (fun e => p.boundary (.inl e))))ᶜ

theorem sum_crossingAtOuter_card (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] :
    (∑ u, (crossingAtOuter G u).card) = Fintype.card (CrossingAt G) := by
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset (CrossingAt G)) (univ : Finset U)
    (fun e : CrossingAt G => e.val.2)
  simpa [crossingAtOuter] using count

theorem degree_outer_split (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (u : U) :
    G.degree (.inr u) = (crossingAtOuter G u).card + (exteriorGraph G).degree u := by
  classical
  let e : ↥(crossingAtOuter G u) ≃ {s : S // G.Adj (.inr u) (.inl s)} := {
    toFun := fun ⟨⟨⟨s,w⟩,h⟩,hw⟩ => ⟨s,(mem_filter.mp hw).2 ▸ h.symm⟩
    invFun := fun s => ⟨⟨(s.val,u),s.property.symm⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    left_inv := by
      rintro ⟨⟨⟨s,w⟩,adj⟩,hw⟩
      have wu : w = u := (mem_filter.mp hw).2
      subst w
      rfl
    right_inv := fun _ => rfl }
  have cut := Fintype.card_congr e
  rw [Fintype.card_coe] at cut
  have split := Fintype.card_congr (Equiv.subtypeSum (p := G.Adj (.inr u)))
  rw [Fintype.card_sum] at split
  rw [← G.card_neighborSet_eq_degree,← (exteriorGraph G).card_neighborSet_eq_degree,cut]
  exact split

theorem EvenCorePreparation.exteriorPalette_card (p : EvenCorePreparation G D) (u : U) :
    (p.exteriorPalette u).card = D - (crossingAtOuter G u).card := by
  classical
  have absent : p.col (.inr u) ∉ (crossingAtOuter G u).image (fun e => p.boundary (.inl e)) := by
    rintro h
    obtain ⟨e,he,eq⟩ := mem_image.mp h
    exact p.boundaryOuterProper e (eq.trans (congrArg (fun w : U => p.col (.inr w)) (mem_filter.mp he).2.symm))
  have inj : Function.Injective (fun e : CrossingAt G => p.boundary (.inl e)) := fun _ _ eq =>
    Sum.inl_injective (p.assignment.inj eq)
  rw [exteriorPalette,card_compl,card_insert_of_notMem absent,card_image_of_injective _ inj,Fintype.card_fin]
  omega

theorem EvenCorePreparation.exteriorPalette_columns (p : EvenCorePreparation G D) (c : Fin (D+1)) :
    (univ.filter (fun w => c ∉ p.exteriorPalette w)).card ≤ 2 := by
  classical
  let A := univ.filter (fun w : U => p.col (.inr w) = c)
  let B := univ.filter (fun w : U => c ∈ (crossingAtOuter G w).image (fun e => p.boundary (.inl e)))
  have smallA : A.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha z hz
    exact p.exteriorInjective ((mem_filter.mp ha).2.trans (mem_filter.mp hz).2.symm))
  have smallB : B.card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha z hz
    obtain ⟨e,he,ec⟩ := mem_image.mp (mem_filter.mp ha).2
    obtain ⟨f,hf,fc⟩ := mem_image.mp (mem_filter.mp hz).2
    have eq : e = f := Sum.inl_injective (p.assignment.inj (ec.trans fc.symm))
    exact (mem_filter.mp he).2.symm.trans (eq.symm ▸ (mem_filter.mp hf).2))
  have eq : univ.filter (fun w => c ∉ p.exteriorPalette w) = A ∪ B := by
    ext w
    simp [exteriorPalette,A,B,eq_comm]
    tauto
  exact (congrArg Finset.card eq).le.trans ((card_union_le A B).trans (by omega))

/-- Every fixed boundary preparation of the even core extends over the requested
exterior stars. In the tight degree-two case all cut edges end at the center,
so only the distinct vertex colors can obstruct its two neighbors. -/
theorem EvenCorePreparation.color_exterior_stars (p : EvenCorePreparation G D)
    (cap : ∀ v, G.degree v ≤ D) (cut : Fintype.card (CrossingAt G)+2 ≤ D) (Z : Finset U)
    (large : ∀ u, (D+1)/8 < (crossingAtOuter G u).card → u ∈ Z) (room : 12*Z.card+16 ≤ D+1) :
    Nonempty (ListEdgeColoring (touchingCenters (exteriorGraph G) Z) p.exteriorPalette) := by
  classical
  let b (u : U) := (crossingAtOuter G u).card
  have degree (u : U) : b u + (exteriorGraph G).degree u ≤ D := (degree_outer_split G u) ▸ cap (.inr u)
  apply color_edges_touching_centers (b := b)
  refine ⟨fun u => ?_,fun u => ?_,?_,fun c => ?_,?_,?_,?_⟩
  · rw [p.exteriorPalette_card]
    calc
      _ = (exteriorGraph G).degree u := by congr 1; exact Subsingleton.elim _ _
      _ ≤ _ := by have := degree u; dsimp [b] at this; omega
  · rw [Fintype.card_fin,p.exteriorPalette_card]; change D+1-(D-b u) ≤ _; omega
  · rw [Fintype.card_fin]; change (∑ u, (crossingAtOuter G u).card) + _ ≤ _; rw [sum_crossingAtOuter_card]; omega
  · rw [Fintype.card_fin]; have num : 2 ≤ (D+1)/8 := by omega
    convert (p.exteriorPalette_columns c).trans num using 1
    congr 1
    ext w
    simp
  · simpa only [Fintype.card_fin] using large
  · simpa only [Fintype.card_fin] using room
  intro x _ exactSize c _
  by_contra! failed
  let H := exteriorGraph G
  have few : H.degree x ≤ 2 := by
    apply (show H.degree x ≤ (univ.filter (fun w => c ∉ p.exteriorPalette w)).card from ?_).trans
      (p.exteriorPalette_columns c)
    apply card_le_card
    intro w hw
    exact mem_filter.mpr ⟨mem_univ _,failed w ((H.mem_neighborFinset x w).mp hw)⟩
  have bx : b x ≤ Fintype.card (CrossingAt G) := card_le_univ _
  rw [p.exteriorPalette_card] at exactSize
  have tight : D-b x = H.degree x := exactSize.trans (by congr 1; exact Subsingleton.elim _ _)
  have all : b x = Fintype.card (CrossingAt G) := by omega
  have dx : H.degree x = 2 := by omega
  have cover : crossingAtOuter G x = univ := eq_univ_of_card _ all
  have avoid (w : U) (xw : H.Adj x w) : p.col (.inr w) = c := by
    have h := failed w xw
    simp only [exteriorPalette,mem_compl,not_not,mem_insert] at h
    rcases h with eq | used
    · exact eq.symm
    · obtain ⟨e,he,_⟩ := mem_image.mp used
      have ex : e ∈ crossingAtOuter G x := cover ▸ mem_univ e
      exact False.elim (xw.ne ((mem_filter.mp ex).2.symm.trans (mem_filter.mp he).2))
  have one : (H.neighborFinset x).card ≤ 1 := Finset.card_le_one.mpr (by
    intro a ha z hz
    exact p.exteriorInjective ((avoid _ ((H.mem_neighborFinset _ _).mp ha)).trans
      (avoid _ ((H.mem_neighborFinset _ _).mp hz)).symm))
  rw [H.card_neighborFinset_eq_degree] at one
  omega

end Conformability
