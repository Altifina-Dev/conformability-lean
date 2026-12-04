import Conformability.EvenCoreCompletion

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {S U : Type*} [Fintype S] [Fintype U]
variable {G : SimpleGraph (S⊕U)} [DecidableRel G.Adj] {D : ℕ}

noncomputable def outerCenters (Z : Finset (S⊕U)) : Finset U := univ.filter (fun u => Sum.inr u ∈ Z)

/-- Retain all edges with at least one endpoint outside the original
deficient shore. This releases the edges returning to that shore when a
single vertex has moved into the even core. -/
theorem EvenCorePreparation.retain_stars (p : EvenCorePreparation G D) (Z : Finset (S⊕U))
    (inside : ListEdgeColoring (shoreGraph G) p.palette)
    (stars : ListEdgeColoring (touchingCenters (exteriorGraph G) (outerCenters Z)) p.exteriorPalette) :
    ∃ f : ListEdgeColoring (touchingCenters G Z) (fun v => ({p.col v} : Finset (Fin (D+1)))ᶜ),
      ∀ s u (h : (touchingCenters G Z).Adj (.inl s) (.inr u)), f.label (.inl s) (.inr u)=p.boundary (.inl ⟨(s,u),h.1⟩) := by
  classical
  let K := touchingCenters G Z
  let cut (s : S) (u : U) := if h : G.Adj (.inl s) (.inr u) then p.boundary (.inl ⟨(s,u),h⟩) else 0
  have hc (s u) (h : G.Adj (.inl s) (.inr u)) : cut s u = p.boundary (.inl ⟨(s,u),h⟩) := dite_eq_left h
  let paint (x y : S⊕U) := match x,y with
    | .inl s,.inl t => inside.label s t
    | .inl s,.inr u => cut s u
    | .inr u,.inl s => cut s u
    | .inr u,.inr v => stars.label u v
  have outer {u v : U} (h : K.Adj (.inr u) (.inr v)) :
      (touchingCenters (exteriorGraph G) (outerCenters Z)).Adj u v := by
    refine ⟨h.1,?_⟩
    simpa [outerCenters] using h.2
  have innerOther (s t u) (st : (shoreGraph G).Adj s t) (su : G.Adj (.inl s) (.inr u)) :
      inside.label s t ≠ cut s u := by
    rw [hc _ _ su]
    intro eq
    have omitted : p.boundary (.inl ⟨(s,u),su⟩) ∈ coreOmissions p.boundary s :=
      mem_image.mpr ⟨.inl ⟨(s,u),su⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    exact mem_compl.mp (inside.permitted _ _ st) (mem_insert_of_mem (eq.symm ▸ omitted))
  have outerOther (u v s) (uv : K.Adj (.inr u) (.inr v)) (su : G.Adj (.inl s) (.inr u)) :
      stars.label u v ≠ cut s u := by
    rw [hc _ _ su]
    intro eq
    have omitted : p.boundary (.inl ⟨(s,u),su⟩) ∈ (crossingAtOuter G u).image (fun e => p.boundary (.inl e)) :=
      mem_image.mpr ⟨⟨(s,u),su⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    exact mem_compl.mp (stars.permitted _ _ (outer uv)) (mem_insert_of_mem (eq.symm ▸ omitted))
  have cutInj (s t : S) (u v : U) (h : G.Adj (.inl s) (.inr u)) (h' : G.Adj (.inl t) (.inr v))
      (eq : cut s u = cut t v) : (s,u)=(t,v) := by
    rw [hc _ _ h,hc _ _ h'] at eq
    exact congrArg Subtype.val (Sum.inl_injective (p.assignment.inj eq))
  refine ⟨⟨paint,?_,?_,?_⟩,fun s u h => hc s u h.1⟩
  · intro x y
    cases x with
    | inl s => cases y with
      | inl t => exact inside.symm s t
      | inr _ => rfl
    | inr u => cases y with
      | inl _ => rfl
      | inr v => exact stars.symm u v
  · intro x y z h h' eq
    cases x with
    | inl s => cases y with
      | inl t => cases z with
        | inl w => exact congrArg Sum.inl (inside.proper s t w h.1 h'.1 eq)
        | inr u => exact (innerOther s t u h.1 h'.1 eq).elim
      | inr u => cases z with
        | inl w => exact (innerOther s w u h'.1 h.1 eq.symm).elim
        | inr v => exact congrArg Sum.inr (congrArg Prod.snd (cutInj _ _ _ _ h.1 h'.1 eq))
    | inr u => cases y with
      | inl s => cases z with
        | inl t => exact congrArg Sum.inl (congrArg Prod.fst (cutInj _ _ _ _ h.1.symm h'.1.symm eq))
        | inr v => exact (outerOther u v s h' h.1.symm eq.symm).elim
      | inr v => cases z with
        | inl t => exact (outerOther u v t h h'.1.symm eq).elim
        | inr w => exact congrArg Sum.inr (stars.proper u v w (outer h) (outer h') eq)
  · intro x y h
    simp only [mem_compl,mem_singleton]
    cases x with
    | inl s => cases y with
      | inl t =>
        rw [p.agrees]
        exact fun eq => mem_compl.mp (inside.permitted _ _ h.1) (eq.symm ▸ mem_insert_self _ _)
      | inr u =>
        rw [p.agrees]
        change cut s u ≠ _
        rw [hc _ _ h.1]
        exact p.assignment.proper (.inl ⟨(s,u),h.1⟩)
    | inr u => cases y with
      | inl s =>
        change cut s u ≠ _
        rw [hc _ _ h.1.symm]
        exact p.boundaryOuterProper ⟨(s,u),h.1.symm⟩
      | inr v =>
        exact fun eq => mem_compl.mp (stars.permitted _ _ (outer h)) (eq.symm ▸ mem_insert_self _ _)

end Conformability
