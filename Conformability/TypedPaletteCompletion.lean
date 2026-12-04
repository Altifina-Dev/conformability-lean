import Conformability.Palettes

namespace Conformability

open SimpleGraph Finset Overfull
open scoped Classical

/-- The ordinary prescribed-palette theorem with an arbitrary finite type
of colors, such as the labels left after completing some colors. -/
theorem ordinary_palette_on_labels (b : ℝ) (hb : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
      (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (P : Fin n → Finset C),
      0 < Fintype.card C → N ≤ n → (∀ v, (P v).card = H.degree v) →
      (∀ v, (Fintype.card C - (P v).card : ℕ) ≤ η*n) →
      (∀ i, Even ((univ.filter fun v => i ∈ P v).card) ∧
        (n-(univ.filter fun v => i ∈ P v).card : ℕ) ≤ η*n) →
      (∀ u v, b*(n : ℝ)^(ℓ-1) ≤ ((H.finsetWalkLength ℓ u v).card : ℝ)) →
      ∃ f : H.lineGraph.Coloring C, Realizes H (fun v => (P v : Set C)) f := by
  classical
  obtain ⟨η,hη,N,_,ordinary,_⟩ := theorem_3_1 b hb ℓ odd len
  refine ⟨η,hη,N,?_⟩
  intro n C _ _ H _ P pos size rows rowMiss cols walks
  let e := Fintype.equivFin C
  let P' (v : Fin n) := (P v).map e.toEmbedding
  have req (i : Fin (Fintype.card C)) :
      CoreShape.requests P' univ i = (univ.filter fun v => e.symm i ∈ P v).card := by
    unfold CoreShape.requests
    apply congrArg Finset.card
    ext v
    simp [P']
  obtain ⟨f,hf⟩ := ordinary n _ H P' pos size
    (by simpa [P'] using rows) (by simpa [P'] using rowMiss)
    (fun i => req i ▸ cols (e.symm i)) walks
  let c : H.lineGraph.Coloring C := SimpleGraph.Coloring.mk (fun z => e.symm (f z))
    (fun h eq => f.valid h (e.symm.injective eq))
  refine ⟨c,?_⟩
  intro v i
  have h := hf v (e i)
  constructor
  · intro hi
    obtain ⟨a,va,fa⟩ := h.mp (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    exact ⟨a,va,by change e.symm (f a) = i; rw [fa,e.symm_apply_apply]⟩
  · rintro ⟨a,va,ca⟩
    have mem := h.mpr ⟨a,va,e.symm_apply_eq.mp ca⟩
    obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp mem
    exact e.injective hji ▸ hj

end Conformability
