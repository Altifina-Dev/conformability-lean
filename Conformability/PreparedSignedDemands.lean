import Conformability.ColorAllocatedEdges
import Conformability.SignedRequests
import Conformability.BipartiteDemand

/-! The two proper edge colorings and their signed ordinary-vertex demands in §6, Step 4. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph ExceptionalEdges Overfull.PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

omit [DecidableEq V] in
private theorem edges_part (F : Finset (Sym2 V)) (sub : F ⊆ J.edgeFinset) :
    (part J F).edgeFinset = F := by
  ext e
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
  change s(a,b) ∈ (part J F).edgeFinset ↔ s(a,b) ∈ F
  rw [mem_edgeFinset]
  exact ⟨And.right, fun h => ⟨J.mem_edgeFinset.mp (sub h),h⟩⟩

/-- All requirements from balancing hold for the same proper coloring of this part. -/
structure Balanced (r : ℕ) (A B : Finset V) where
  coloring : J.lineGraph.Coloring (Fin r)
  spread : ∀ i j, |demand coloring A B i - demand coloring A B j| ≤ 2
  classSize : ∀ i, r*(colorClass coloring i).card ≤ J.edgeFinset.card + 3*r

private noncomputable def balanced (r : ℕ) (hr : 0 < r) (A B : Finset V) (dis : Disjoint A B)
    (color : J.lineGraph.Colorable r) : Balanced J r A B := by
  apply Classical.choice
  obtain ⟨f⟩ := color
  obtain ⟨g, requests, sizes⟩ := Conformability.lemma_6_1 J r f hr A B dis
  exact ⟨⟨g, demand_spread g A B requests, color_class_cap g sizes⟩⟩

/-- Produce both balanced proper colorings from the physical signed allocation.
The first family has only nonpositive demands and the second only nonnegative
demands, with the exact totals required to assign all ordinary vertices. -/
theorem prepare (U A B : Finset V) (dis : Disjoint A B) (D k d κ : ℕ) (F : Finset (Sym2 V))
    (sub : F ⊆ J.edgeFinset) (degree : ∀ u ∈ U, J.degree u = D+1)
    (low : ∀ u ∉ U, J.degree u ≤ d) (quota : ∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k)
    (leQ : k ≤ D+1) (small₁ : d < k) (small₂ : d < D+1-k)
    (few₁ : U.card+d ≤ k) (few₂ : U.card+d ≤ D+1-k)
    (sizeA : D+1-k+κ < A.card) (sizeB : k+κ < B.card)
    (total : (∑ e ∈ J.edgeFinset, signedEdge (sideSign A B) e) = D*((A.card : ℤ)-B.card))
    (target : (∑ e ∈ F, signedEdge (sideSign A B) e) =
      B.card - (κ : ℤ) + k*((A.card : ℤ)-B.card)) :
    ∃ (c₁ : Balanced (part J F) k A B) (c₂ : Balanced (part J (J.edgeFinset \ F)) (D+1-k) A B),
      (∑ i, demand c₁.coloring A B i) = -((B.card : ℤ)-κ) ∧
      (∑ i, demand c₂.coloring A B i) = (A.card : ℤ)-κ ∧
      (∀ i, demand c₁.coloring A B i ≤ 0) ∧ ∀ i, 0 ≤ demand c₂.coloring A B i := by
  obtain ⟨h₁,h₂⟩ := both_parts_colorable J U _ k d F degree low quota small₁ small₂ few₁ few₂
  let c₁ := balanced (part J F) k (by omega) A B dis h₁
  let c₂ := balanced (part J (J.edgeFinset \ F)) (D+1-k) (by omega) A B dis h₂
  have s₁ := sum_demand c₁.coloring A B
  rw [edges_part J F sub, target] at s₁
  have s₂ := sum_demand c₂.coloring A B
  rw [edges_part J _ sdiff_subset, sum_sdiff_eq_sub sub, total, target] at s₂
  have ccast : ((D+1-k : ℕ) : ℤ) = D+1-k := by omega
  rw [ccast] at s₂
  have w₁ : (∑ i, demand c₁.coloring A B i) = -((B.card : ℤ)-κ) := by linarith only [s₁]
  have w₂ : (∑ i, demand c₂.coloring A B i) = (A.card : ℤ)-κ := by linarith only [s₂]
  exact ⟨c₁, c₂, w₁, w₂, demands_nonpositive _ c₁.spread (by omega),
    demands_nonnegative _ c₂.spread (by omega)⟩

end Conformability.SignedRequests
