import Overfull.PaletteTheorem

namespace Conformability

open Overfull

/-- Theorem 3.1 of the 3 December manuscript. The same constants work for
arbitrary simple graphs and for bipartite graphs with possibly unequal shores.
`CoreShape.requests P S i` counts the vertices of `S` whose palette contains
`i`. A coloring of the line graph is a proper coloring of the original edges,
and `Realizes` specifies the colors used at each vertex. -/
theorem theorem_3_1 (b : ℝ) (hb : 0 < b) (L : ℕ) (hodd : Odd L) (hL : 3 ≤ L) :
    ∃ η : ℝ, 0 < η ∧ ∃ m₀ : ℕ, 0 < m₀ ∧
      (∀ (n r : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
          (P : Fin n → Finset (Fin r)),
        0 < r → m₀ ≤ n →
        (∀ v, (P v).card = H.degree v) →
        (∀ v, (r - (P v).card : ℕ) ≤ η * n) →
        (∀ i, Even (CoreShape.requests P Finset.univ i) ∧
          (n - CoreShape.requests P Finset.univ i : ℕ) ≤ η * n) →
        (∀ u v, b * (n : ℝ) ^ (L - 1) ≤ ((H.finsetWalkLength L u v).card : ℝ)) →
        ∃ f : H.lineGraph.Coloring (Fin r), Realizes H (fun v => (P v : Set (Fin r))) f) ∧
      (∀ (n r : ℕ) (H : SimpleGraph (Fin n)) [DecidableRel H.Adj]
          (A B : Finset (Fin n)) (P : Fin n → Finset (Fin r)),
        Disjoint A B → A ∪ B = Finset.univ →
        (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
        0 < r → m₀ ≤ max A.card B.card →
        (∀ v, (P v).card = H.degree v) →
        (∀ v, (r - (P v).card : ℕ) ≤ η * (max A.card B.card : ℕ)) →
        (∀ i, CoreShape.requests P A i = CoreShape.requests P B i ∧
          (A.card - CoreShape.requests P A i : ℕ) ≤ η * (max A.card B.card : ℕ) ∧
          (B.card - CoreShape.requests P B i : ℕ) ≤ η * (max A.card B.card : ℕ)) →
        (∀ u ∈ A, ∀ v ∈ B, b * ((max A.card B.card : ℕ) : ℝ) ^ (L - 1) ≤
          ((H.finsetWalkLength L u v).card : ℝ)) →
        ∃ f : H.lineGraph.Coloring (Fin r), Realizes H (fun v => (P v : Set (Fin r))) f) := by
  obtain ⟨η, hη, m₀, hm₀, finish⟩ := prescribed_palette_theorem b hb L hodd hL
  refine ⟨η, hη, m₀, hm₀, ?_, ?_⟩
  · intro n r H _ P hr hlarge hsizes hrows hcolumns hwalks
    apply finish n r H .ordinary P
    refine ⟨hr, trivial, ?_, ?_, hsizes, ?_, ?_⟩
    · simpa only [CoreShape.size, Fintype.card_fin] using hlarge
    · intro u v _
      simpa only [CoreShape.size, Fintype.card_fin] using hwalks u v
    · simpa only [CoreShape.size, Fintype.card_fin] using hrows
    · simpa only [CoreShape.columnConditions, CoreShape.size, Fintype.card_fin] using hcolumns
  · intro n r H _ A B P hdisjoint hcover hcross hr hlarge hsizes hrows hcolumns hwalks
    apply finish n r H (.bipartite A B) P
    refine ⟨hr, ⟨hdisjoint, hcover, hcross⟩, hlarge, ?_, hsizes, hrows, hcolumns⟩
    intro u v huv
    exact hwalks u huv.1 v huv.2

end Conformability
