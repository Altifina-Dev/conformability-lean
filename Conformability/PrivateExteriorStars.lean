import Conformability.FinishLargeExteriorStars
import Conformability.DensePrivateShore

/-! The two-core exterior stars preserve exactly the original private surplus at every surviving vertex. -/

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical
open private outer_precolor_allowed outer_palette_slack from Conformability.FinishLargeExteriorStars
open private afterStars_degree from Conformability.ResidualStarPalettes
open private filter_size card_instance from Conformability.PhysicalBoundaryLists

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}

private theorem matched_incidence_count {E W C : Type*} [Fintype E] (l : E → W) (col : E → C) (w : W)
    (proper : ∀ e f, l e=l f → col e=col f → e=f) :
    (boundaryIncidences l col w).card = Fintype.card {e // l e=w} := by
  classical
  rw [Fintype.card_subtype]
  unfold boundaryIncidences
  exact (card_image_of_injOn (fun e he f hf eq => proper e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq)).trans
    (filter_size _ _ _ _)

private theorem physical_outer_rows (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (permitted : ∀ v, c v ∉ p.ban v) (cap : ∀ v, G.degree v≤D) (x : X) :
    (p.outerPalette c x).card+(crossingAtOuter G x).card=D := by
  classical
  let T := boundaryIncidences coreBoundaryRight p.boundary (Sum.inl x)
  have size : T.card=(crossingAtOuter G x).card := by
    exact (matched_incidence_count coreBoundaryRight p.boundary (.inl x) (fun e f eq h => p.matching e f h (.inr eq))).trans
      ((card_instance _ _).trans ((core_boundary_sizes G D cap).2.1 x))
  have avoid : c (.inr x) ∉ T := fun hit => permitted _ (mem_union_left _ hit)
  change (insert (c (.inr x)) T)ᶜ.card+_=_
  rw [card_compl,card_insert_of_notMem avoid,Fintype.card_fin,size]
  have deg := degree_outer_split G x
  have bound := cap (.inr x)
  omega

set_option maxHeartbeats 600000 in
/-- After coloring the exceptional stars, the exterior row at x exceeds
the remaining graph degree by precisely its original host deficiency.
Every color is absent at at most two vertex colors, k cut edges, and
one additional leaf per exceptional center. -/
theorem finish_private_outer_stars (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (permitted : ∀ v, c v ∉ p.ban v) (cap : ∀ v, G.degree v≤D)
    (classes : ∀ i, (univ.filter (fun x : X => c (.inr x)=i)).card≤2)
    (t d : ℕ) (upper : ∀ x, (crossingAtOuter G x).card≤d) (low : ∀ x ∉ B, (crossingAtOuter G x).card≤t)
    (room : (1+t)+(2+k)+3*B.card+d < D) :
    ∃ f : ListEdgeColoring (touchingCenters (exteriorGraph G) B) (p.outerPalette c),
      (∀ x : ↥Bᶜ, (f.free x.val).card=(afterStars (exteriorGraph G) B).degree x+(D-G.degree (.inr x.val))) ∧
      ∀ i, (univ.filter (fun x : ↥Bᶜ => i ∉ f.free x.val)).card ≤ 2+k+B.card := by
  classical
  let P := p.outerPalette c
  let K := exteriorGraph G
  let pre : ListEdgeColoring (insideCenters K B) P := ListEdgeColoring.ofLineGraph p.outside
    (outer_precolor_allowed p c permitted)
  have exactP (x : X) : (P x).card+(crossingAtOuter G x).card=D := physical_outer_rows p c permitted cap x
  obtain ⟨f,_,_,cols⟩ := finish_boundary_stars K P B pre (1+t) (2+k) (by
    intro x _
    have deg := degree_outer_split G x
    have row := exactP x
    have b := cap (.inr x)
    exact (core_degree_instance_eq K x).le.trans (by change (exteriorGraph G).degree x ≤ _;omega)) (by
    intro x _
    have := exactP x
    have := upper x
    omega) (by
    intro x hx
    rw [Fintype.card_fin]
    have := low x hx
    have := exactP x
    omega) (by
    intro i
    let V := univ.filter (fun x : X => c (.inr x)=i)
    let T := univ.filter (fun x : X => i ∈ boundaryIncidences coreBoundaryRight p.boundary (.inl x))
    have cover : univ.filter (fun x => x ∉ B ∧ i ∉ P x) ⊆ V ∪ T := by
      intro x hx
      have h := (mem_filter.mp hx).2.2
      simp only [P,outerPalette,mem_compl,mem_insert,not_not] at h
      exact h.elim (fun eq => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
        (fun g => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
    let all := univ.filter (fun v => i ∈ boundaryIncidences coreBoundaryRight p.boundary v)
    have incl : T.card ≤ all.card := card_le_card_of_injOn Sum.inl
      (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Sum.inl_injective.injOn
    have many := incl.trans ((filter_size _ _ _ _).le.trans
      ((boundary_label_vertices coreBoundaryRight p.boundary i).trans (p.uses i)))
    exact (filter_size _ _ _ _).le.trans ((card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add (classes i) many))))
  refine ⟨f,fun x => ?_,fun i => (filter_size _ _ _ _).le.trans (cols i)⟩
  have deg := degree_outer_split G x.val
  have bound := cap (.inr x.val)
  have decomp : K.degree x.val=(touchingCenters K B).degree x.val+(afterStars K B).degree x :=
    (core_degree_instance_eq K x.val).trans ((afterStars_degree K B x).trans
      (congrArg₂ (·+·) (core_degree_instance_eq _ _) (core_degree_instance_eq _ _)))
  have row := exactP x.val
  change G.degree (.inr x.val)=(crossingAtOuter G x.val).card+K.degree x.val at deg
  have localEq : (P x.val).card-(touchingCenters K B).degree x.val=(afterStars K B).degree x+(D-G.degree (.inr x.val)) := by omega
  exact (f.free_card x.val).trans ((congrArg ((P x.val).card-·) (core_degree_instance_eq (touchingCenters K B) x.val)).trans
    (localEq.trans (congrArg (·+(D-G.degree (.inr x.val))) (core_degree_instance_eq (afterStars K B) x))))

end Conformability.PhysicalBoundaryData
