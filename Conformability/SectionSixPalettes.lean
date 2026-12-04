import Conformability.ShoreLabelColumns
import Conformability.AllocatedSubgraphs

/-! The two disjoint color families give exact row sizes and balanced columns on the remaining core. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds ExceptionalEdges
open scoped Classical
open private count_chosen from Conformability.ShoreLabelColumns

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
variable (J : SimpleGraph W) [DecidableRel J.Adj] (F : Finset (Sym2 W)) {k l : ℕ}
variable (f : (part J F).lineGraph.Coloring (Fin k))
variable (g : (part J (J.edgeFinset \ F)).lineGraph.Coloring (Fin l))
variable (inc : V ↪ W) (A : Finset V) (left : (Aᶜ : Finset V) → Fin k) (right : A → Fin l)

noncomputable def residualPalette (v : V) : Finset (Fin k ⊕ Fin l) :=
  (afterVertex _ f inc (onlyOn Aᶜ left) v).disjSum (afterVertex _ g inc (onlyOn A right) v)

omit [Fintype V] [DecidableEq W] in
private theorem legal_only {r : ℕ} (H : SimpleGraph W) [DecidableRel H.Adj] (h : H.lineGraph.Coloring (Fin r))
    (S : Finset V) (c : S → Fin r) (safe : ∀ v : S, c v ∈ missingColors H h (inc v))
    (v : V) (i : Fin r) (chosen : onlyOn S c v = some i) : i ∈ missingColors H h (inc v) := by
  by_cases hv : v ∈ S
  · have eq : c ⟨v,hv⟩ = i := by simpa [onlyOn,hv] using chosen
    exact eq ▸ safe ⟨v,hv⟩
  · simp [onlyOn,hv] at chosen

/-- After assigning the vertices, one color at each vertex belongs to its vertex and
the auxiliary degree counts its colored incident edges. All other colors remain requested. -/
theorem residual_palette_card (safe₁ : ∀ v : (Aᶜ : Finset V), left v ∈ missingColors _ f (inc v))
    (safe₂ : ∀ v : A, right v ∈ missingColors _ g (inc v)) (v : V) :
    (residualPalette J F f g inc A left right v).card + J.degree (inc v) + 1 = k+l := by
  have p := after_vertex_card _ f inc (onlyOn Aᶜ left) v (legal_only inc _ f Aᶜ left safe₁ v)
  have q := after_vertex_card _ g inc (onlyOn A right) v (legal_only inc _ g A right safe₂ v)
  have sum := complementary_degrees J F (inc v)
  rw [residualPalette,card_disjSum]
  by_cases hv : v ∈ A <;>
    simp [onlyOn,hv] at p q <;> omega

/-- The vertex classes from the two shores subtract precisely the positive and
negative demands of their respective families. Therefore the actual remaining
palettes have equal request counts on the two shores, for every color. -/
theorem residual_palette_columns (safe₁ : ∀ v : (Aᶜ : Finset V), left v ∈ missingColors _ f (inc v))
    (safe₂ : ∀ v : A, right v ∈ missingColors _ g (inc v))
    (count₁ : ∀ i, ((univ.filter (fun v => left v = i)).card:ℤ) =
      -demand f (A.map inc) (Aᶜ.map inc) i)
    (count₂ : ∀ i, ((univ.filter (fun v => right v = i)).card:ℤ) =
      demand g (A.map inc) (Aᶜ.map inc) i) (i : Fin k ⊕ Fin l) :
    (A.filter (fun v => i ∈ residualPalette J F f g inc A left right v)).card =
      (Aᶜ.filter (fun v => i ∈ residualPalette J F f g inc A left right v)).card := by
  rcases i with i|i
  · have bound := balanced_one_shore _ f inc Aᶜ A (disjoint_compl_left) left safe₁
      (fun i => (count₁ i).trans (demand_swap _ _ _ _ i).symm) i
    simpa [CoreShape.requests,residualPalette] using bound.symm
  · have bound := balanced_one_shore _ g inc A Aᶜ disjoint_compl_right right safe₂ count₂ i
    simpa [CoreShape.requests,residualPalette] using bound

/-- Quantitative column exclusions use twice the color-class size plus its prescribed
vertex multiplicity, for either side of the final bipartite graph. -/
theorem residual_palette_exclusion (e h : ℕ) (edges₁ : ∀ i, (colorClass f i).card ≤ e)
    (edges₂ : ∀ i, (colorClass g i).card ≤ e)
    (verts₁ : ∀ i, (univ.filter (fun v => left v = i)).card ≤ h)
    (verts₂ : ∀ i, (univ.filter (fun v => right v = i)).card ≤ h)
    (S : Finset V) (i : Fin k ⊕ Fin l) :
    S.card - (S.filter (fun v => i ∈ residualPalette J F f g inc A left right v)).card ≤ 2*e+h := by
  have chosen {r : ℕ} (T : Finset V) (c : T → Fin r) (i : Fin r) :
      (S.filter (fun v => onlyOn T c v = some i)).card ≤ (univ.filter (fun v => c v = i)).card := by
    rw [← count_chosen]
    apply card_le_card
    intro v hv
    have eq := (mem_filter.mp hv).2
    exact mem_filter.mpr ⟨by by_contra ht; simp [onlyOn,ht] at eq,eq⟩
  rcases i with i|i
  · have b := after_vertex_exclusion _ f inc (onlyOn Aᶜ left) S i
    have h := (chosen Aᶜ left i).trans (verts₁ i)
    have m := edges₁ i
    simpa [CoreShape.requests,residualPalette] using (b.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 m) h))
  · have b := after_vertex_exclusion _ g inc (onlyOn A right) S i
    have h := (chosen A right i).trans (verts₂ i)
    have m := edges₂ i
    simpa [CoreShape.requests,residualPalette] using (b.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 m) h))

end Conformability.SignedRequests
