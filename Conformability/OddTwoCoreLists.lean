import Conformability.MarkedStarRequests
import Conformability.ExpandedCoreGeometry
import Conformability.OddEmptyExterior
import Conformability.GlueStarPalettes

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private request_iff from Conformability.MarkedStarPalettes

variable {V X : Type*} [Fintype V] [Fintype X] {G : SimpleGraph (V⊕X)} [DecidableRel G.Adj] {D : ℕ}

set_option maxHeartbeats 650000 in
/-- The odd exterior preparation and its precolored high stars supply
the surviving vertex coloring, both omission bounds, and a way to glue
any actual list coloring back to the original graph. -/
theorem odd_two_core_lists (prep : OddCorePreparation G D) (Z : Finset V) {O : V → Finset (Fin (D+1))}
    (legal : LegalOmissions prep.inner O) (p : ListEdgeColoring (touchingCenters (shoreGraph G) Z) (omissionPalette prep.inner O))
    (same : Fintype.card V+1<2*D → O=coreOmissions prep.boundary)
    (ord : Fintype.card V+Fintype.card X+1≤2*D) (odd : Odd (Fintype.card V)) (cap : ∀ v, (shoreGraph G).degree v≤D)
    (a h : ℕ) (low : ∀ v∉Z, D-(shoreGraph G).degree v≤h) (small : ∀ i, sz prep.inner i≤5*a) :
    ∃ c : (afterStars (shoreGraph G) Z).Coloring (Fin (D+1)), (∀ v i, i∈p.free v.val → c v≠i) ∧
      (∀ v : ↥Zᶜ, (p.free v.val).card=(afterStars (shoreGraph G) Z).degree v) ∧
      (∀ i, Even ((univ.filter (fun v : ↥Zᶜ => i∈p.free v.val)).card)) ∧
      (∀ v∉Z, (p.free v)ᶜ.card≤1+h+Z.card) ∧
      (∀ i, (univ.filter (fun v : ↥Zᶜ => i∉p.free v.val)).card≤5*a+1+Z.card) ∧
      (ListEdgeColoring (afterStars (shoreGraph G) Z) (fun v => p.free v.val) → Nonempty (TotalColoring G (D+1))) := by
  classical
  let c : (afterStars (shoreGraph G) Z).Coloring (Fin (D+1)) := Coloring.mk (fun v => prep.inner v.val)
    (fun {_ _} h => prep.inner.valid h)
  obtain ⟨rows,cols⟩ := marked_star_exact_even prep.inner legal odd cap Z p
  obtain ⟨M,extra,cover,miss⟩ := marked_star_exclusions prep.inner legal Z p h low
  refine ⟨c,fun v i hi eq => ?_,rows,cols,miss,?_,?_⟩
  · simp only [ListEdgeColoring.free,mem_sdiff,omissionPalette,mem_compl,mem_insert] at hi
    exact hi.1 (.inl eq.symm)
  · intro i
    let W := univ.filter (fun v : ↥Zᶜ => i∉p.free v.val)
    have sub : W.map (Function.Embedding.subtype (·∈Zᶜ))⊆cls prep.inner i∪M i := by
      intro v hv
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hv
      rcases cover _ (mem_compl.mp x.property) i (mem_filter.mp hx).2 with eq|hit
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq⟩)
      · exact mem_union_right _ hit
    have d := (card_le_card sub).trans (card_union_le ..)
    rw [card_map] at d
    have sz : (cls prep.inner i).card≤5*a := small i
    have := extra i
    change W.card≤_;omega
  · intro q
    obtain ⟨whole,_⟩ := ListEdgeColoring.glue_stars p q
    have size (v : V) : (omissionPalette prep.inner O v).card=(shoreGraph G).degree v := by
      simp only [omissionPalette,card_compl,Fintype.card_fin,card_insert_of_notMem (legal.avoids v),legal.row]
      have := cap v;omega
    obtain ⟨edge,real⟩ := whole.realizes (fun v => (size v).trans (by congr 1;exact Subsingleton.elim _ _))
    apply prep.complete_with_changed_omissions ord O same edge
    intro v i
    exact (request_iff prep.inner O v i).symm.trans (real v i)
end Conformability.CrossingSelection
