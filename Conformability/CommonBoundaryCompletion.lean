import Conformability.PhysicalBoundaryLists
import Conformability.EvenTotalCompletion

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private total_of_incident_labels from Conformability.OddCoreCompletion

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}

namespace PhysicalBoundaryData

set_option maxHeartbeats 800000

private theorem incident_mem {E W C : Type*} [Fintype E] (l : E → W) (f : E → C) (e : E) :
    f e ∈ boundaryIncidences l f (l e) := by
  simp only [boundaryIncidences,mem_image,mem_filter,mem_univ,true_and]
  exact ⟨e,rfl,rfl⟩

noncomputable def innerPalette (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1))) :=
  boundaryPalette coreBoundaryInner p.boundary (fun s => c (.inl s))

noncomputable def outerPalette (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1))) (x : X) :=
  (insert (c (.inr x)) (boundaryIncidences coreBoundaryRight p.boundary (Sum.inl x)))ᶜ

theorem inner_used (p : PhysicalBoundaryData G D A B O k) (e : CoreBoundaryEdge G D) :
    p.boundary e ∈ boundaryIncidences coreBoundaryInner p.boundary (coreBoundaryInner e) :=
  incident_mem _ _ e

theorem outer_used (p : PhysicalBoundaryData G D A B O k) (e : CrossingAt G) :
    p.boundary (.inl e) ∈ boundaryIncidences coreBoundaryRight p.boundary (Sum.inl e.val.2) :=
  incident_mem (coreBoundaryRight (G := G) (D := D)) p.boundary (Sum.inl e)

/-- Assemble the total coloring on both shores with the already assigned
boundary edges. The right endpoint of every private edge is discarded. -/
theorem complete (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (allowed : ∀ v, c v ∉ p.ban v)
    (inner : ListEdgeColoring (shoreGraph G) (p.innerPalette c))
    (outer : ListEdgeColoring (exteriorGraph G) (p.outerPalette c)) :
    Nonempty (TotalColoring G (D+1)) := by
  classical
  let cut (s : S) (x : X) (h : G.Adj (.inl s) (.inr x)) := p.boundary (.inl ⟨(s,x),h⟩)
  let paint (v w : S ⊕ X) (h : G.Adj v w) : Fin (D+1) := match v,w with
    | .inl s,.inl t => inner.label s t
    | .inl s,.inr x => cut s x h
    | .inr x,.inl s => cut s x h.symm
    | .inr x,.inr y => outer.label x y
  have left (s t x) (h : (shoreGraph G).Adj s t) (hx : G.Adj (.inl s) (.inr x)) :
      inner.label s t ≠ cut s x hx := by
    intro eq
    have permitted := inner.permitted s t h
    simp only [innerPalette,boundaryPalette,mem_compl,mem_insert,not_or] at permitted
    rw [eq] at permitted
    exact permitted.2 (p.inner_used (.inl ⟨(s,x),hx⟩))
  have right (x y s) (h : (exteriorGraph G).Adj x y) (hs : G.Adj (.inl s) (.inr x)) :
      outer.label x y ≠ cut s x hs := by
    intro eq
    have permitted := outer.permitted x y h
    simp only [outerPalette,mem_compl,mem_insert,not_or] at permitted
    rw [eq] at permitted
    exact permitted.2 (p.outer_used ⟨(s,x),hs⟩)
  have distinct (s t : S) (x y : X) (h : G.Adj (.inl s) (.inr x)) (h' : G.Adj (.inl t) (.inr y))
      (equal : cut s x h = cut t y h') (same : s=t ∨ x=y) : (s,x) = (t,y) := by
    have eq := p.matching (.inl ⟨(s,x),h⟩) (.inl ⟨(t,y),h'⟩) equal (same.imp id (congrArg Sum.inl))
    exact congrArg Subtype.val (Sum.inl.inj eq)
  apply total_of_incident_labels c paint
  · intro v w h
    rcases v with v|v <;> rcases w with w|w
    · exact inner.symm _ _
    · rfl
    · rfl
    · exact outer.symm _ _
  · intro u v w h h' eq
    rcases u with u|u <;> rcases v with v|v <;> rcases w with w|w
    · exact congrArg Sum.inl (inner.proper _ _ _ h h' eq)
    · exact False.elim (left _ _ _ h h' eq)
    · exact False.elim (left _ _ _ h' h eq.symm)
    · exact congrArg Sum.inr (congrArg Prod.snd (distinct _ _ _ _ h h' eq (.inl rfl)))
    · exact congrArg Sum.inl (congrArg Prod.fst (distinct _ _ _ _ h.symm h'.symm eq (.inr rfl)))
    · exact False.elim (right _ _ _ h' h.symm eq.symm)
    · exact False.elim (right _ _ _ h h'.symm eq)
    · exact congrArg Sum.inr (outer.proper _ _ _ h h' eq)
  · intro v w h
    rcases v with v|v <;> rcases w with w|w
    · have safe := inner.permitted v w h
      simp only [innerPalette,boundaryPalette,mem_compl,mem_insert,not_or] at safe
      exact fun he => safe.1 he.symm
    · change c (.inl v) ≠ p.boundary (.inl ⟨(v,w),h⟩)
      intro eq
      apply allowed (.inl v)
      simp only [ban,Sum.elim_inl,mem_union]
      rw [eq]; exact .inl (p.inner_used (.inl ⟨(v,w),h⟩))
    · change c (.inr v) ≠ p.boundary (.inl ⟨(w,v),h.symm⟩)
      intro eq
      apply allowed (.inr v)
      simp only [ban,Sum.elim_inr,mem_union]
      rw [eq]; exact .inl (p.outer_used ⟨(w,v),h.symm⟩)
    · have safe := outer.permitted v w h
      simp only [outerPalette,mem_compl,mem_insert,not_or] at safe
      exact fun he => safe.1 he.symm

end PhysicalBoundaryData

end Conformability
