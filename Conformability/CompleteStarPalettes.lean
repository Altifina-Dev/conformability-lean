import Conformability.FinitePaletteCompletion

namespace Conformability

open SimpleGraph Finset Overfull
open scoped Classical

/-- Complete the low-degree stars and then the edge set on their complement,
with a single coloring that realizes the original palettes. The row and
column bounds account for all colors used at the removed stars. -/
theorem complete_palettes_after_stars (b : ℝ) (hb : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V C : Type*} [Fintype V] [Fintype C]
      [DecidableEq V] [DecidableEq C] (G : SimpleGraph V) [DecidableRel G.Adj]
      (P : V → Finset C) (extra : V → ℕ) (U : Finset V), StarPaletteHypotheses G P extra U →
      (∀ v, (P v).card = G.degree v) → (∀ i, Even ((univ.filter fun v => i ∈ P v).card)) →
      N ≤ Fintype.card (↥Uᶜ) →
      (∀ v ∉ U, ((Fintype.card C-(P v).card + U.card : ℕ) : ℝ) ≤ η*Fintype.card (↥Uᶜ)) →
      (∀ i, (((univ.filter fun v => i ∉ P v).card + U.card : ℕ) : ℝ) ≤ η*Fintype.card (↥Uᶜ)) →
      (∀ u v, b*(Fintype.card (↥Uᶜ) : ℝ)^(ℓ-1) ≤ (((afterStars G U).finsetWalkLength ℓ u v).card : ℝ)) →
      ∃ f : G.lineGraph.Coloring C, Realizes G (fun v => (P v : Set C)) f := by
  classical
  obtain ⟨η,hη,N,finish⟩ := ordinary_palette_on_fintypes b hb ℓ odd len
  refine ⟨η,hη,N,?_⟩
  intro V C _ _ decV decC G decG P extra U star exactRows even size rowMiss colMiss walks
  have eqV : decV = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  have eqC : decC = (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  have eqG : decG = (fun x y => Classical.propDecidable (G.Adj x y)) := Subsingleton.elim _ _
  subst decV decC decG
  obtain ⟨p⟩ := color_edges_touching_centers star
  obtain ⟨rows,cols⟩ := residual_star_palettes p exactRows even
  obtain ⟨rowBound,colBound⟩ := residual_star_omissions p
  have pos : 0 < Fintype.card C := by have := star.room; omega
  have : Nonempty C := Fintype.card_pos_iff.mp pos
  obtain ⟨f,hf⟩ := finish (afterStars G U) (fun x => p.free x.val) pos size rows
    (fun x => (Nat.cast_le.mpr (rowBound x)).trans (rowMiss x.val (mem_compl.mp x.property)))
    (fun i => ⟨cols i,(Nat.cast_le.mpr (colBound i)).trans (colMiss i)⟩) walks
  let q := ListEdgeColoring.ofLineGraph f (fun x y h => (hf x _).mpr
    ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,rfl⟩)
  obtain ⟨g,_⟩ := ListEdgeColoring.glue_stars p q
  exact g.realizes exactRows

end Conformability
