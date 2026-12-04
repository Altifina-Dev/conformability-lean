import Conformability.TypedPaletteCompletion
import Conformability.GlueStarPalettes

/-! The ordinary prescribed-palette theorem on arbitrary finite vertex and color types. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

/-- Relabel the vertices for Theorem 3.1, preserving walk counts and degree-sized
palettes. The tolerance and threshold are uniform in both finite types. -/
theorem ordinary_palette_on_fintypes (b : ℝ) (positive : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V]
      [DecidableEq C] (H : SimpleGraph V) [DecidableRel H.Adj] (P : V → Finset C),
      0 < Fintype.card C → N ≤ Fintype.card V → (∀ v, (P v).card = H.degree v) →
      (∀ v, (Fintype.card C-(P v).card:ℕ) ≤ η*Fintype.card V) →
      (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card) ∧
        (((univ.filter (fun v => i ∉ P v)).card:ℝ) ≤ η*Fintype.card V)) →
      (∀ u v, b*(Fintype.card V:ℝ)^(ℓ-1) ≤ ((H.finsetWalkLength ℓ u v).card:ℝ)) →
      ∃ f : H.lineGraph.Coloring C, Overfull.Realizes H (fun v => (P v : Set C)) f := by
  classical
  obtain ⟨η,hη,N,finish⟩ := ordinary_palette_on_labels b positive ℓ odd len
  refine ⟨η,hη,N,?_⟩
  intro V C _ _ _ _ H _ P colors many sizes rows columns walks
  have : Nonempty C := Fintype.card_pos_iff.mp colors
  let e := Fintype.equivFin V
  let G := H.comap e.symm
  let j : H ≃g G := { toEquiv := e, map_rel_iff' := by intro x y; simp [G] }
  let pp (x : Fin (Fintype.card V)) := P (e.symm x)
  have deg (x : V) : H.degree x = G.degree (e x) := by
    rw [← H.card_neighborSet_eq_degree,← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr (j.mapNeighborSet x)
  have requests (c : C) : (univ.filter (fun x => c ∈ pp x)).card = (univ.filter (fun v => c ∈ P v)).card := by
    apply card_bij (fun i _ => e.symm i)
    · intro i hi; exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    · intro i _ k _ eq; exact e.symm.injective eq
    · intro v hv; exact ⟨e v,mem_filter.mpr ⟨mem_univ _,by simpa [pp] using (mem_filter.mp hv).2⟩,e.symm_apply_apply _⟩
  have mapped (x y : V) :
      (H.finsetWalkLength ℓ x y).card ≤ (G.finsetWalkLength ℓ (e x) (e y)).card := by
    rw [← card_set_walk_length_eq,← card_set_walk_length_eq]
    apply Fintype.card_le_of_injective (fun a => ⟨a.val.map j.toHom, by
      change (a.val.map j.toHom).length = ℓ
      exact (Walk.length_map _ _).trans a.property⟩)
    intro a d eq
    exact Subtype.ext (Walk.map_injective_of_injective j.injective _ _ (congrArg Subtype.val eq))
  obtain ⟨f,hf⟩ := finish G pp colors many (by
    intro a; obtain ⟨x,rfl⟩ := e.surjective a
    simpa [pp] using (sizes x).trans (deg x)) (fun a => rows (e.symm a)) (by
      intro c
      rw [requests]
      have complement : univ.filter (fun v => c ∉ P v) = (univ.filter (fun v => c ∈ P v))ᶜ := by
        ext v; simp
      have col := columns c
      rw [complement,card_compl] at col
      exact col) (by
        intro a d
        obtain ⟨x,rfl⟩ := e.surjective a
        obtain ⟨y,rfl⟩ := e.surjective d
        exact (walks x y).trans (by exact_mod_cast mapped x y))
  let col := f.comap j.lineGraph.toHom
  have allowed (x y : V) (xy : H.Adj x y) : col ⟨s(x,y),xy⟩ ∈ P x := by
    have a := (hf (e x) (col ⟨s(x,y),xy⟩)).mpr
      ⟨j.lineGraph ⟨s(x,y),xy⟩,Sym2.mem_mk_left _ _,rfl⟩
    simpa [pp] using a
  exact (ListEdgeColoring.ofLineGraph col allowed).realizes (fun x =>
    (sizes x).trans (by congr 1; exact Subsingleton.elim _ _))

end Conformability
