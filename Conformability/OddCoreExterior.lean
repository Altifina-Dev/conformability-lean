import Conformability.BoundaryExtension
import Mathlib.Data.ZMod.Basic

/-! Coloring the exterior edges from the odd-class colors in Lemma 5.2. -/

namespace Conformability

open Finset
open scoped Classical

/-- Every edge of the complete exterior can use a color from `A`, preserving already
chosen distinct exterior vertex colors. The symmetric labels at a vertex are distinct
and avoid that vertex's color. Restricting to any exterior subgraph preserves these facts. -/
theorem exterior_edges_from_palette {U C : Type*} [Fintype U] [Fintype C]
    (vertex : U ↪ C) (A : Finset C) (room : Fintype.card U < A.card) :
    ∃ label : U → U → C, (∀ u v, label u v ∈ A) ∧
      (∀ u v, label u v = label v u) ∧ (∀ u, Function.Injective (label u)) ∧
      ∀ u v, label u v ≠ vertex u := by
  classical
  let T := univ.filter (fun u => vertex u ∈ A)
  let B := T.image vertex
  let R := A \ B
  have sub : B ⊆ A := by
    rintro c hc
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hc
    exact (mem_filter.mp hu).2
  have hb : B.card = T.card := card_image_of_injective T vertex.injective
  have room' : Fintype.card (Tᶜ : Finset U) ≤ Fintype.card R := by
    simp only [Fintype.card_coe,card_compl,R,card_sdiff_of_subset sub,hb]
    omega
  obtain ⟨extra⟩ := Function.Embedding.nonempty_of_card_le room'
  let repr (u : U) : A := if h : u ∈ T then ⟨vertex u,(mem_filter.mp h).2⟩
    else ⟨extra ⟨u,mem_compl.mpr h⟩,(mem_sdiff.mp (extra ⟨u,mem_compl.mpr h⟩).property).1⟩
  have orig (u : U) (hu : u ∈ T) : (repr u).val = vertex u := by simp [repr,hu]
  have fresh (u : U) (hu : u ∉ T) : (repr u).val ∉ B := by
    simpa [repr,hu] using (mem_sdiff.mp (extra ⟨u,mem_compl.mpr hu⟩).property).2
  have belong (u : U) (hu : u ∈ T) : (repr u).val ∈ B := by
    rw [orig _ hu]
    exact mem_image.mpr ⟨u,hu,rfl⟩
  have inj : Function.Injective repr := by
    intro u v eq
    have vals := congrArg Subtype.val eq
    by_cases hu : u ∈ T <;> by_cases hv : v ∈ T
    · exact vertex.injective (by simpa only [orig u hu,orig v hv] using vals)
    · exact False.elim (fresh v hv (vals ▸ belong u hu))
    · exact False.elim (fresh u hu (vals.symm ▸ belong v hv))
    · have h : extra ⟨u,mem_compl.mpr hu⟩ = extra ⟨v,mem_compl.mpr hv⟩ :=
        Subtype.ext (by simpa [repr,hu,hv] using vals)
      exact congrArg Subtype.val (extra.injective h)
  have miss : ∃ t : A, ∀ u, repr u ≠ t := by
    have h : (univ.image repr).card < (univ : Finset A).card := by
      simpa [card_image_of_injective _ inj] using room
    obtain ⟨t,_,ht⟩ := exists_mem_notMem_of_card_lt_card h
    exact ⟨t,fun u eq => ht (mem_image.mpr ⟨u,mem_univ _,eq⟩)⟩
  obtain ⟨t,missing⟩ := miss
  let _ : NeZero A.card := ⟨by omega⟩
  let code : A ≃ ZMod A.card := Fintype.equivOfCardEq (by simp)
  let label (u v : U) := (code.symm (code (repr u) + code (repr v) - code t)).val
  refine ⟨label,fun _ _ => Subtype.property _,?_,?_,?_⟩
  · intro u v
    exact congrArg (fun z => (code.symm (z - code t)).val)
      (add_comm (code (repr u)) (code (repr v)))
  · intro u v w eq
    apply inj
    apply code.injective
    have h := code.symm.injective (Subtype.ext eq)
    exact add_left_cancel (sub_left_inj.mp h)
  · intro u v eq
    have hA : vertex u ∈ A := eq ▸ (code.symm (code (repr u) + code (repr v) - code t)).property
    have hu : u ∈ T := mem_filter.mpr ⟨mem_univ _,hA⟩
    have subEq : code.symm (code (repr u) + code (repr v) - code t) = repr u :=
      Subtype.ext (eq.trans (orig u hu).symm)
    have h := congrArg code subEq
    rw [code.apply_symm_apply,sub_eq_iff_eq_add] at h
    exact missing v (code.injective (add_left_cancel h))

end Conformability
