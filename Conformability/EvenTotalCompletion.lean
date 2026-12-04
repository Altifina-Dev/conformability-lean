import Conformability.EvenExteriorStars
import Conformability.OddCoreCompletion

/-! Combining the even core, cut and exterior colorings in Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private total_of_incident_labels from Conformability.OddCoreCompletion

variable {S U : Type*} [Fintype S] [Fintype U]
variable {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ}

/-- Every coloring from the inner and exterior palettes is compatible with the
fixed vertex colors and the fixed cut-edge colors. -/
theorem EvenCorePreparation.complete (p : EvenCorePreparation G D)
    (inside : ListEdgeColoring (shoreGraph G) p.palette)
    (outside : ListEdgeColoring (exteriorGraph G) p.exteriorPalette) :
    Nonempty (TotalColoring G (D+1)) := by
  classical
  let cut (s : S) (u : U) (h : G.Adj (.inl s) (.inr u)) := p.boundary (.inl ⟨(s,u),h⟩)
  let paint (x y : S ⊕ U) (h : G.Adj x y) : Fin (D+1) := match x,y with
    | .inl s,.inl t => inside.label s t
    | .inl s,.inr u => cut s u h
    | .inr u,.inl s => cut s u h.symm
    | .inr u,.inr v => outside.label u v
  have innerOther (s t u) (st : (shoreGraph G).Adj s t) (su : G.Adj (.inl s) (.inr u)) :
      inside.label s t ≠ cut s u su := by
    intro eq
    have omitted : cut s u su ∈ coreOmissions p.boundary s :=
      mem_image.mpr ⟨.inl ⟨(s,u),su⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    exact mem_compl.mp (inside.permitted _ _ st) (mem_insert_of_mem (eq.symm ▸ omitted))
  have outerOther (u v s) (uv : (exteriorGraph G).Adj u v) (su : G.Adj (.inl s) (.inr u)) :
      outside.label u v ≠ cut s u su := by
    intro eq
    have omitted : cut s u su ∈ (crossingAtOuter G u).image (fun e => p.boundary (.inl e)) :=
      mem_image.mpr ⟨⟨(s,u),su⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
    exact mem_compl.mp (outside.permitted _ _ uv) (mem_insert_of_mem (eq.symm ▸ omitted))
  have cutInj (s t : S) (u v : U) (h : G.Adj (.inl s) (.inr u)) (h' : G.Adj (.inl t) (.inr v))
      (eq : cut s u h = cut t v h') : (s,u) = (t,v) :=
    congrArg Subtype.val (Sum.inl_injective (p.assignment.inj eq))
  apply total_of_incident_labels p.col paint
  · intro x y h
    cases x with
    | inl s => cases y with
      | inl t => exact inside.symm s t
      | inr _ => rfl
    | inr u => cases y with
      | inl _ => rfl
      | inr v => exact outside.symm u v
  · intro x y z h h' eq
    cases x with
    | inl s => cases y with
      | inl t => cases z with
        | inl w => exact congrArg Sum.inl (inside.proper s t w h h' eq)
        | inr u => exact False.elim (innerOther s t u h h' eq)
      | inr u => cases z with
        | inl w => exact False.elim (innerOther s w u h' h eq.symm)
        | inr v => exact congrArg Sum.inr (congrArg Prod.snd (cutInj _ _ _ _ h h' eq))
    | inr u => cases y with
      | inl s => cases z with
        | inl t => exact congrArg Sum.inl (congrArg Prod.fst (cutInj _ _ _ _ h.symm h'.symm eq))
        | inr v => exact False.elim (outerOther u v s h' h.symm eq.symm)
      | inr v => cases z with
        | inl t => exact False.elim (outerOther u v t h h'.symm eq)
        | inr w => exact congrArg Sum.inr (outside.proper u v w h h' eq)
  · intro x y h
    cases x with
    | inl s => cases y with
      | inl t =>
        rw [p.agrees]
        exact fun eq => mem_compl.mp (inside.permitted _ _ h) (eq ▸ mem_insert_self _ _)
      | inr u =>
        rw [p.agrees]
        exact (p.assignment.proper (.inl ⟨(s,u),h⟩)).symm
    | inr u => cases y with
      | inl s => exact (p.boundaryOuterProper ⟨(s,u),h.symm⟩).symm
      | inr v => exact fun eq => mem_compl.mp (outside.permitted _ _ h) (eq ▸ mem_insert_self _ _)

end Conformability
