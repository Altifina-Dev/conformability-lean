import Conformability.FinalCoreOmissions
import Conformability.CrossingReservationBounds

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] [dc : DecidableEq C] {G : SimpleGraph V}
  {T : SimpleGraph C} [DecidableRel T.Adj] {A B : Finset V}

/-- Count absences after the paths have been switched. Each missing color
comes from an initial exclusion, one of the light direct edges, an incidence
at an exceptional center, or one of its at most six path endpoints. -/
theorem switched_core_omission_bound (Q : PartialTotalColoring G C) (P : V → Finset C)
    (W Y : Finset V) (incl : W⊆A∪B) (apart : Disjoint W Y)
    (L : PathLabels T) (cross : T.edgeSet → MarkedCrossing G A B)
    (degrees : ∀ i, T.degree i≤3) (S : Finset G.edgeSet) (f : S → C) (b : ℕ)
    (small : 0<b) (centers : Y.card≤b) (i : C)
    (old : (W.filter (fun v => i∉P v)).card≤b) (count : (univ.filter (fun e => f e=i)).card≤4*b)
    (avoid : ∀ v∈W, ∀ j∈P v, Q.vertex v≠j)
    (located : ∀ v∈W, ∀ e : G.edgeSet, v∈e.val → Q.edge e=some i →
      (∃ h : e∈S, f ⟨e,h⟩=i) ∨ (∃ u∈Y, u∈e.val) ∨
        ∃ j, (cross j).path.Uses e ∧ i∈j.val) :
    (W.filter (fun v => i∉afterBoundary P Q v)).card≤16*b := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  let I := W.filter (fun v => i∉P v)
  let F := univ.filter (fun v => ∃ e : S, v∈e.val.val ∧ f e=i)
  let H := W.filter (fun v => ∃ (e : G.edgeSet), ∃ u∈Y, v∈e.val ∧ u∈e.val ∧ Q.edge e=some i)
  let K := (A∪B).filter (fun v => i∈reservations cross v)
  have sub : W.filter (fun v => i∉afterBoundary P Q v)⊆I∪F∪H∪K := by
    intro v hv
    obtain ⟨vw,no⟩ := mem_filter.mp hv
    by_cases vi : i∈P v
    · have failed : ¬Q.Free v i := fun free => no (mem_filter.mpr ⟨vi,free⟩)
      have existsE : ∃ e : G.edgeSet, v∈e.val ∧ Q.edge e=some i := by
        by_contra miss
        exact failed ⟨avoid v vw i vi,fun e ve eq => miss ⟨e,ve,eq⟩⟩
      obtain ⟨e,ve,eq⟩ := existsE
      rcases located v vw e ve eq with ⟨he,h⟩|⟨u,uy,ue⟩|⟨j,hj,ij⟩
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _
          (mem_filter.mpr ⟨mem_univ _,⟨e,he⟩,ve,h⟩)))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨vw,e,u,uy,ve,ue,eq⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨incl vw,mem_filter.mpr ⟨mem_univ _,j,
          (cross j).path.touches_of_use hj ve,ij⟩⟩)
    · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨vw,vi⟩)))
  have countF : F.card≤2*(4*b) := vertices_using_color S f i _ count
  have countH : H.card≤Y.card := core_star_loss Q W Y apart i
  have countK : K.card≤6 := (crossing_reservation_bounds L cross (Fintype.card T.edgeSet)
    (fun _ => (card_le_card (filter_subset ..)).trans (by rw [card_univ])) degrees).2 i
  change I.card≤b at old
  have := card_union_le I F
  have := card_union_le (I∪F) H
  have := card_union_le (I∪F∪H) K
  have := card_le_card sub
  omega
end Conformability.CrossingSelection
