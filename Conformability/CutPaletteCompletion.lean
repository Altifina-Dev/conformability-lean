import Conformability.CompleteAllocatedCut
import Conformability.BipartitePaletteLabels
import Conformability.RemainingCutWalks

/-! Completing the actual ordinary-crossing graph in §6, including unequal shore sizes. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical

/-- After the two initial families and ordinary vertex labels have been chosen, the
actual bipartite palette theorem completes every remaining edge of the original graph. -/
theorem complete_cut_palettes :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (A : Finset (Fin n)) (D k l t M E : ℕ)
      (F : Finset (Sym2 (Vertex G D)))
      (f : (part (graph G A ∅ D) F).lineGraph.Coloring (Fin k))
      (g : (part (graph G A ∅ D) ((graph G A ∅ D).edgeFinset \ F)).lineGraph.Coloring (Fin l))
      (left : (G.induce (Aᶜ : Finset (Fin n))).Coloring (Fin k))
      (right : (G.induce (A : Set (Fin n))).Coloring (Fin l)),
      let inc : Fin n ↪ Vertex G D := Function.Embedding.inl
      k+l = D+1 → (∀ v, G.degree v ≤ D) → (∀ v, D-(crossNeighbors G A v).card ≤ t) →
      N ≤ max A.card Aᶜ.card → 5*max A.card Aᶜ.card ≤ 6*(D-t) →
      ((t:ℝ)+1) ≤ η*(max A.card Aᶜ.card:ℕ) → ((2*E+M:ℕ):ℝ) ≤ η*(max A.card Aᶜ.card:ℕ) →
      (∀ v, left v ∈ missingColors _ f (inc v.val)) → (∀ v, right v ∈ missingColors _ g (inc v.val)) →
      (∀ i, ((univ.filter (fun v => left v = i)).card:ℤ) = -demand f (A.map inc) (Aᶜ.map inc) i) →
      (∀ i, ((univ.filter (fun v => right v = i)).card:ℤ) = demand g (A.map inc) (Aᶜ.map inc) i) →
      (∀ i, (colorClass f i).card ≤ E) → (∀ i, (colorClass g i).card ≤ E) →
      (∀ i, (univ.filter (fun v => left v = i)).card ≤ M) →
      (∀ i, (univ.filter (fun v => right v = i)).card ≤ M) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η,hη,N,finish⟩ := bipartite_palette_on_labels (1/2) (by norm_num) 3 (by decide) (by decide)
  refine ⟨η,hη,N,?_⟩
  intro n G _ A D k l t M E F f g left right inc size cap small large dense rowMiss columnMiss
    safe₁ safe₂ count₁ count₂ edges₁ edges₂ mult₁ mult₂
  let J := graph G A ∅ D
  let R := remaining G A ∅
  let P := residualPalette J F f g inc A left right
  have total (v : Fin n) : J.degree (inc v) + R.degree v = D :=
    ordinary_degree_add_remaining G A ∅ D cap v (notMem_empty _)
  have row (v : Fin n) : (P v).card = R.degree v := by
    have := residual_palette_card J F f g inc A left right safe₁ safe₂ v
    change (P v).card + J.degree (inc v) + 1 = k+l at this
    have := total v
    omega
  have cross (u v : Fin n) (h : R.Adj u v) : (u ∈ A ∧ v ∈ Aᶜ) ∨ (u ∈ Aᶜ ∧ v ∈ A) := by
    change G.Adj u v ∧ u ∉ (∅ : Finset (Fin n)) ∧ v ∉ (∅ : Finset (Fin n)) ∧ ¬(u ∈ A ↔ v ∈ A) at h
    simp only [mem_compl]
    tauto
  have exclude (v : Fin n) : (Fintype.card (Fin k ⊕ Fin l)-(P v).card : ℕ) ≤ t+1 := by
    have h := ordinary_degree_le G A ∅ D cap (u := v) (notMem_empty _)
    change J.degree (inc v) ≤ D-(crossNeighbors G A v).card+(∅ : Finset (Fin n)).card at h
    simp only [card_empty,add_zero] at h
    have := small v
    have := total v
    rw [row,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have omitted (S : Finset (Fin n)) (i) :
      ((S.card-(S.filter (fun v => i ∈ P v)).card:ℕ):ℝ) ≤ η*(max A.card Aᶜ.card:ℕ) := by
    apply le_trans _ columnMiss
    exact_mod_cast residual_palette_exclusion J F f g inc A left right E M edges₁ edges₂ mult₁ mult₂ S i
  obtain ⟨r,rr⟩ := finish R A Aᶜ P disjoint_compl_right (by simp) cross
    (by simp; omega) large row (fun v => le_trans (by exact_mod_cast exclude v) rowMiss)
    (fun i => ⟨residual_palette_columns J F f g inc A left right safe₁ safe₂ count₁ count₂ i,
      omitted A i,omitted Aᶜ i⟩)
    (fun u hu v hv => by simpa using remaining_half_walks G A D t cap small dense hu hv)
  exact finish_allocated_cut G A D k l size F f g left right safe₁ safe₂ r rr

end Conformability.BipartiteAuxiliary
