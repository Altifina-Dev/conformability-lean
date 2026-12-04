import Conformability.CoreWalkTolerance

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Convert the manuscript's degree normalization to the order normalization
used by the two applications of the palette and matching theorems. -/
theorem normalize_odd_core_walks {b : ℝ} (hb : 0 < b) {n D ℓ : ℕ} (size : n ≤ 2*D) :
    2*(b/(2*(2:ℝ)^(ℓ-1)))*(n:ℝ)^(ℓ-1) ≤ b*(D:ℝ)^(ℓ-1) := by
  have p := pow_le_pow_left₀ (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    (show (n:ℝ) ≤ 2*D by exact_mod_cast size) (ℓ-1)
  rw [mul_pow] at p
  have q : 0 < (2:ℝ)^(ℓ-1) := by positivity
  have h := mul_le_mul_of_nonneg_left p (show 0 ≤ b/(2:ℝ)^(ℓ-1) by positivity)
  field_simp at h ⊢
  nlinarith only [h]

/-- Before any colors are used, remove just the vertices of large deficiency. -/
theorem walks_before_core_matchings {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (U : Finset V) {ℓ : ℕ} (len : 3 ≤ ℓ) {a : ℝ} (ha : 0 < a)
    (rate : (((ℓ-1)*U.card : ℕ) : ℝ) ≤ a*Fintype.card V)
    (initial : ∀ u v : ↥Uᶜ, 2*a*(Fintype.card V : ℝ)^(ℓ-1) ≤ ((G.finsetWalkLength ℓ u.val v.val).card : ℝ)) :
    ∀ u v : ↥Uᶜ, a*(Fintype.card V : ℝ)^(ℓ-1) ≤
      (((G.induce (Uᶜ : Finset V)).finsetWalkLength ℓ u v).card : ℝ) := by
  classical
  have r : (((ℓ-1)*U.card+ℓ*(⊥ : SimpleGraph V).maxDegree : ℕ) : ℝ) ≤ a*Fintype.card V := by
    simpa using rate
  intro u v
  have kept := robust_after_deletions G ⊥ U len ha r initial u v
  have eqG : (G.deleteEdges (⊥ : SimpleGraph V).edgeSet).induce (Uᶜ : Finset V) =
      G.induce (Uᶜ : Finset V) := by simp
  exact kept.trans (Nat.cast_le.mpr (walk_count_of_graph_eq _ _ eqG ℓ u v).le)

end Conformability
