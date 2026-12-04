import Conformability.PhysicalTwoCoreNames
import Conformability.PrivateExteriorStars
import Conformability.DenseEvenShore
import Conformability.CommonInnerStars

/-! Completing the two original shores after their prescribed rare-color groups. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private filter_size from Conformability.PhysicalBoundaryLists

set_option maxHeartbeats 1300000 in
/-- The selected boundary and prescribed groups give a total coloring of
the original host, with private surplus used only on the unmarked exterior. -/
theorem finish_two_core_private (τ : ℝ) (positive : 0<τ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {S X : Type*} [Fintype S] [Fintype X] [Nonempty X]
      (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj] (D k t h u : ℕ)
      (A : Finset S) (B : Finset X) (O P E : Finset (Fin (D+1)))
      (p : PhysicalBoundaryData G D A B O k) (Z : Finset S) (Y : Finset X)
      (_f : PrescribedShoreGroups (shoreGraph G) Z P E (fun s => p.ban (.inl s))),
      N≤D → ((u+1:ℕ):ℝ)≤η*D → (∀ v, G.degree v≤D) → Fintype.card X ≤ 2*(D+1) →
      A.card+B.card≤h → Z.card+Y.card≤h → 2*t≤D →
      (∀ s, 2*(D-(shoreGraph G).degree s)≤D) → (∀ x, 2*(crossingAtOuter G x).card≤D) →
      (∀ s ∉ Z, D-(shoreGraph G).degree s≤t) → (∀ x ∉ Y, (crossingAtOuter G x).card≤t) →
      (∀ s ∉ A, D-(shoreGraph G).degree s≤t) → (∀ x ∉ B, (crossingAtOuter G x).card≤t) →
      (∀ x ∈ Y, Y.card≤(crossingAtOuter G x).card) →
      4*(t+h)+(2*k+h)+(D/2+h+(t+h))+P.card+E.card+h<D+1 →
      (1+t)+(2+k)+3*h+D/2<D → 1+t+h≤u → 2+k+h≤u →
      D≤Fintype.card ↥Aᶜ+u → Fintype.card ↥Aᶜ≤D+u → D≤Fintype.card ↥Bᶜ+u → Fintype.card ↥Bᶜ≤D+u →
      (∀ x, D+1-(afterStars (exteriorGraph G) B).degree x≤u) →
      D+1≤∑ x : ↥Bᶜ, (D-G.degree (.inr x.val)) →
      τ*D≤((univ.filter (fun x : ↥Bᶜ => 0<D-G.degree (.inr x.val))).card:ℝ) →
      (∀ i, ((if i ∈ P then 2 else if i ∈ E then 0 else 1)+(requestClass p.boundary i).card)%2=Fintype.card S%2) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨ε,ep,N₁,ordinary⟩ := dense_even_shore
  obtain ⟨δ,dp,N₂,withPrivate⟩ := dense_private_shore τ positive
  refine ⟨min ε δ,lt_min ep dp,max N₁ N₂,?_⟩
  intro S X _ _ _ G _ D k t h u A B O P E p Z Y f big tol cap sizeX few marked small inner outer
    lowIn lowOut unmarkedIn unmarkedOut high room hall rowsBudget colsBudget loS upS loX upX dense surplus support parity
  classical
  have tε := tol.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (Nat.cast_nonneg D))
  have tδ := tol.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (Nat.cast_nonneg D))
  obtain ⟨c,legal,sizes,outerSz⟩ := p.physical_two_core_names P E Z Y f t h cap sizeX few marked small inner outer
    lowIn lowOut high room
  have sizeIn (i) : (univ.filter (fun s : S => c (.inl s)=i)).card=boundaryGroupSize (fun s => c (.inl s)) i :=
    filter_size _ _ _ _
  have par (i) : ((univ.filter (fun s : S => c (.inl s)=i)).card+(requestClass p.boundary i).card)%2=Fintype.card S%2 := by
    rw [sizeIn,sizes]; exact parity i
  have two (i) : (univ.filter (fun s : S => c (.inl s)=i)).card≤2 := by
    rw [sizeIn,sizes]; split
    · omega
    · split <;> omega
  obtain ⟨fS,sz,ev,rm,cm⟩ := p.finish_common_inner c legal cap par two t (D/2)
    (fun s => by have := inner s;omega) unmarkedIn (by omega)
  obtain ⟨gS⟩ := ordinary (afterStars (shoreGraph G) A) D u (fun s => fS.free s.val) (by omega) tε loS upS
    (fun s => (sz s).trans (core_degree_instance_eq _ _)) (fun s => (rm s.val (mem_compl.mp s.property)).trans (by omega))
    (fun i => ⟨(congrArg Even (filter_size _ _ _ _)).mpr (ev i),(filter_size _ _ _ _).le.trans ((cm i).trans (by omega))⟩)
  obtain ⟨innerCol,_⟩ := fS.glue_stars gS
  have twoOut (i) : (univ.filter (fun x : X => c (.inr x)=i)).card≤2 := (filter_size _ _ _ _).le.trans (outerSz i)
  obtain ⟨fX,szX,cmX⟩ := p.finish_private_outer_stars c legal cap twoOut t (D/2) (fun x => by have := outer x;omega)
    unmarkedOut (by omega)
  obtain ⟨gX⟩ := withPrivate (afterStars (exteriorGraph G) B) D u (fun x => fX.free x.val)
    (fun x => D-G.degree (.inr x.val)) (by omega) tδ loX upX dense szX
    (fun i => (filter_size _ _ _ _).le.trans ((cmX i).trans (by omega))) surplus support
  obtain ⟨outerCol,_⟩ := fX.glue_stars gX
  exact p.complete c legal innerCol outerCol

end Conformability
