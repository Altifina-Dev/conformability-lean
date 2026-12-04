import Conformability.Statements
import Conformability.Palettes

/-! The palette application at the end of Step 3 of the proof of Theorem 1.1. -/

namespace Conformability

open SimpleGraph Finset Overfull

/-- In the regular supergraph only the original graph needs proper vertex colors. -/
theorem totalColoring_of_palette_extension {V W : Type*} {G : SimpleGraph V}
    {H : SimpleGraph W} {q : ℕ} (j : G.Copy H) (c : G.Coloring (Fin q))
    (P : W → Set (Fin q)) (edge : H.lineGraph.Coloring (Fin q))
    (realizes : Realizes H P edge) (omits : ∀ v, c v ∉ P (j v)) :
    Nonempty (TotalColoring G q) := by
  refine ⟨⟨c, edge.comap j.toLineGraphEmbedding.toHom, ?_⟩⟩
  intro e v hv h
  apply omits v
  apply (realizes (j v) (c v)).mpr
  exact ⟨j.toLineGraphEmbedding e, Sym2.mem_map.mpr ⟨v, hv, rfl⟩, h.symm⟩

/-- A regular supergraph in which each color is omitted four times.
The host vertices outside the given copy can have arbitrary omission labels. -/
theorem regular_four_omissions (b : ℝ) (hb : 0 < b) (L : ℕ)
    (hodd : Odd L) (hlen : 3 ≤ L) :
    ∃ N : ℕ, ∀ {V : Type} {G : SimpleGraph V} {n D : ℕ},
      N ≤ n → n = 4 * (D + 1) →
      ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (j : G.Copy H)
        (c : G.Coloring (Fin (D + 1))) (omission : Fin n → Fin (D + 1)),
      (∀ v, H.degree v = D) → (∀ v, omission (j v) = c v) →
      (∀ i, (univ.filter fun v => omission v = i).card = 4) →
      (∀ u v, b * (n : ℝ) ^ (L - 1) ≤ ((H.finsetWalkLength L u v).card : ℝ)) →
      Nonempty (TotalColoring G (D + 1)) := by
  classical
  obtain ⟨η, hη, m₀, _, ordinary, _⟩ := theorem_3_1 b hb L hodd hlen
  obtain ⟨k, hk⟩ := exists_nat_ge (4 / η)
  refine ⟨max m₀ k, ?_⟩
  intro V G n D hn hnD H _ j c omission hreg hcopy hfour hwalks
  have enough : (4 : ℝ) ≤ η * n := by
    rw [mul_comm, ← div_le_iff₀ hη]
    exact hk.trans (by exact_mod_cast (le_max_right m₀ k).trans hn)
  let P (v : Fin n) : Finset (Fin (D + 1)) := univ.erase (omission v)
  have cardP (v : Fin n) : (P v).card = D := by simp [P]
  have col (i : Fin (D + 1)) : CoreShape.requests P univ i = n - 4 := by
    have eq : (univ.filter fun v => i ∈ P v) =
        (univ.filter fun v => omission v = i)ᶜ := by
      ext v
      simp [P, ne_comm]
    unfold CoreShape.requests
    rw [eq, card_compl, hfour, Fintype.card_fin]
  obtain ⟨edge, he⟩ := ordinary n (D+1) H P (by omega) ((le_max_left m₀ k).trans hn)
    (fun v => (cardP v).trans (hreg v).symm)
    (fun v => by rw [cardP]; simp; linarith)
    (fun i => by
      rw [col]
      constructor
      · exact ⟨2 * D, by omega⟩
      · have : n - (n - 4) = 4 := by omega
        simpa [this] using enough)
    hwalks
  apply totalColoring_of_palette_extension j c _ edge he
  intro v
  simp [P, hcopy]

end Conformability
