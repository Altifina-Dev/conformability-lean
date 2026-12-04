import Conformability.AugmentedPalettes

/-! Transport of the regular-supergraph argument to its constructed vertex type. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

theorem walk_count_copy_le {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (f : G.Copy H) (L : ℕ) (u v : V) :
    (G.finsetWalkLength L u v).card ≤ (H.finsetWalkLength L (f u) (f v)).card := by
  rw [← SimpleGraph.card_set_walk_length_eq, ← SimpleGraph.card_set_walk_length_eq]
  apply Fintype.card_le_of_injective (fun p => ⟨p.val.map f.toHom, by
    change (p.val.map f.toHom).length = L
    exact (Walk.length_map _ _).trans p.property⟩)
  intro p q eq
  exact Subtype.ext (Walk.map_injective_of_injective f.injective _ _ (congrArg Subtype.val eq))

/-- In the large-cut construction the regular host naturally has vertex type V ⊕ Y. -/
theorem regular_host_colors (b : ℝ) (hb : 0 < b) (L : ℕ) (odd : Odd L) (length : 3 ≤ L) :
    ∃ N : ℕ, ∀ {V W : Type} [Fintype V] [Fintype W] [DecidableEq W]
      (G : SimpleGraph V) [DecidableRel G.Adj] (H : SimpleGraph W) [DecidableRel H.Adj]
      {D : ℕ}, N ≤ Fintype.card W → Fintype.card W = 4*(D+1) → Fintype.card V ≤ 2*(D+1) →
      (∀ v, G.degree v ≤ D) → G.Copy H →
      (∀ w, H.degree w = D) →
      (∀ u v, b*(Fintype.card W : ℝ)^(L-1) ≤ ((H.finsetWalkLength L u v).card : ℝ)) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨N, complete⟩ := regular_augmentation_colors b hb L odd length
  refine ⟨N, ?_⟩
  intro V W _ _ _ G _ H _ D hn order size cap j reg walks
  let e := Fintype.equivFin W
  let K := H.comap e.symm
  let i : H ≃g K := ⟨e, by simp [K]⟩
  let f : H.Copy K := ⟨i.toHom, i.injective⟩
  let k : G.Copy K := ⟨i.toHom.comp j.toHom, i.injective.comp j.injective⟩
  apply complete G hn order size cap K k
  · intro w
    obtain ⟨z, rfl⟩ := i.surjective w
    exact (i.degree_eq z).trans (reg z)
  · intro u v
    obtain ⟨x, rfl⟩ := i.surjective u
    obtain ⟨y, rfl⟩ := i.surjective v
    exact (walks x y).trans (by exact_mod_cast walk_count_copy_le f L x y)

end Conformability
