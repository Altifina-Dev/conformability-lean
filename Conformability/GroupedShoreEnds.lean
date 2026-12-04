import Conformability.PhysicalSparseBoundary

namespace Conformability

open Finset
open scoped Classical

variable {E L R W : Type*} [Fintype E]

noncomputable def mapShoreEnds (parent : L → W) :
    Finset L ⊕ Finset R → Finset W ⊕ Finset R := Sum.map (fun s => s.image parent) id

/-- At each endpoint of an additional edge on the left, its group is a
singleton. Identifying the other vertices therefore preserves both the
number of ends and the actual set of edges that meet these ends. -/
theorem mapped_shore_ends (l : E → L) (r : E → R) (parent : L → W) (ends : Finset L ⊕ Finset R)
    (protect : ∀ s, ends = .inl s → ∀ x ∈ s, ∀ v, parent v=parent x → v=x) :
    Sum.elim Finset.card Finset.card (mapShoreEnds parent ends) = Sum.elim Finset.card Finset.card ends ∧
      boundaryHits (parent ∘ l) r (mapShoreEnds parent ends) = boundaryHits l r ends := by
  classical
  rcases ends with s|s
  · have inj : Set.InjOn parent (s : Set L) := fun v _ x hx eq => protect s rfl x hx v eq
    refine ⟨card_image_of_injOn inj,?_⟩
    ext e
    simp only [mapShoreEnds,Sum.map_inl,boundaryHits,Sum.elim_inl,mem_filter,mem_univ,true_and,mem_image,Function.comp_apply]
    constructor
    · rintro ⟨x,hx,eq⟩
      exact (protect s rfl x hx (l e) eq.symm) ▸ hx
    · intro he; exact ⟨l e,he,rfl⟩
  · exact ⟨rfl,rfl⟩

end Conformability
