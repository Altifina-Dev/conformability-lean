import Conformability.Palettes

/-! The bipartite palette theorem over the disjoint sum of the two §6 color families. -/

namespace Conformability

open Finset SimpleGraph Overfull
open scoped Classical

/-- The bipartite prescribed-palette theorem with an arbitrary finite color type,
including a disjoint sum of two families. -/
theorem bipartite_palette_on_labels (b : ℝ) (hb : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
      (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (A B : Finset (Fin n)) (P : Fin n → Finset C),
      Disjoint A B → A ∪ B = univ →
      (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      0 < Fintype.card C → N ≤ max A.card B.card → (∀ v, (P v).card = H.degree v) →
      (∀ v, (Fintype.card C - (P v).card : ℕ) ≤ η*(max A.card B.card : ℕ)) →
      (∀ i, (A.filter fun v => i ∈ P v).card = (B.filter fun v => i ∈ P v).card ∧
        (A.card-(A.filter fun v => i ∈ P v).card : ℕ) ≤ η*(max A.card B.card : ℕ) ∧
        (B.card-(B.filter fun v => i ∈ P v).card : ℕ) ≤ η*(max A.card B.card : ℕ)) →
      (∀ u ∈ A, ∀ v ∈ B, b*((max A.card B.card : ℕ):ℝ)^(ℓ-1) ≤ ((H.finsetWalkLength ℓ u v).card:ℝ)) →
      ∃ f : H.lineGraph.Coloring C, Realizes H (fun v => (P v : Set C)) f := by
  obtain ⟨η,hη,N,_,_,finish⟩ := theorem_3_1 b hb ℓ odd len
  refine ⟨η,hη,N,?_⟩
  intro n C _ _ H _ A B P dis cover cross pos size rows rowMiss cols walks
  let e := Fintype.equivFin C
  let P' (v : Fin n) := (P v).map e.toEmbedding
  have req (S : Finset (Fin n)) (i : Fin (Fintype.card C)) :
      CoreShape.requests P' S i = (S.filter fun v => e.symm i ∈ P v).card := by
    apply congrArg Finset.card
    ext v
    simp [P']
  obtain ⟨f,real⟩ := finish n (Fintype.card C) H A B P' dis cover cross pos size
    (by simpa [P'] using rows) (by simpa [P'] using rowMiss)
    (fun i => by simpa only [req] using cols (e.symm i)) walks
  let c : H.lineGraph.Coloring C := Coloring.mk (fun z => e.symm (f z))
    (fun h eq => f.valid h (e.symm.injective eq))
  refine ⟨c,?_⟩
  intro v i
  have h := real v (e i)
  constructor
  · intro hi
    obtain ⟨a,va,fa⟩ := h.mp (Finset.mem_map.mpr ⟨i,hi,rfl⟩)
    exact ⟨a,va,by change e.symm (f a) = i; rw [fa,e.symm_apply_apply]⟩
  · rintro ⟨a,va,ca⟩
    obtain ⟨j,hj,hji⟩ := Finset.mem_map.mp (h.mpr ⟨a,va,e.symm_apply_eq.mp ca⟩)
    exact e.injective hji ▸ hj

end Conformability
