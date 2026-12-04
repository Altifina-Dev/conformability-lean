import Conformability.MatchedWalkLoss
import Conformability.EvenExteriorCompletion

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- A fixed linear error in the walk coefficient permits deletion of a
square-root number of vertices and any fixed number of matching colors. -/
theorem square_root_and_constant_small (a : ℝ) (ha : 0 < a) (K : ℕ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ((D.sqrt : ℝ)+K+1) ≤ a*D := by
  obtain ⟨N₁,small⟩ := sqrt_sparse_threshold a ha
  obtain ⟨N₂,constant⟩ := exists_nat_ge ((2*((K : ℝ)+1))/a)
  refine ⟨max (max N₁ N₂) 1,?_⟩
  intro D hD
  have large := (le_max_left N₁ N₂).trans ((le_max_left ..).trans hD)
  have bound := (small D large).2.2.2
  have sqrtBound : 2*(1+2*(D.sqrt : ℝ)) ≤ a*((D : ℝ)+1)/100 := by exact_mod_cast bound
  have kBound := (div_le_iff₀ ha).mp (constant.trans
    (show (N₂ : ℝ) ≤ D by exact_mod_cast ((le_max_right N₁ N₂).trans ((le_max_left ..).trans hD))))
  have d1 : (1:ℝ) ≤ D := by exact_mod_cast (le_max_right (max N₁ N₂) 1).trans hD
  nlinarith [mul_le_mul_of_nonneg_left d1 ha.le]

theorem retain_half_walks {n m ℓ A B q : ℕ} {a : ℝ} (nonneg : 0 ≤ a)
    (len : 2 ≤ ℓ) (size : m ≤ n) (initial : 2*a*(n : ℝ)^(ℓ-1) ≤ A)
    (lost : A ≤ B + q*n^(ℓ-2)) (rate : (q : ℝ) ≤ a*n) :
    a*(m : ℝ)^(ℓ-1) ≤ B := by
  have bound : (A : ℝ) ≤ B+(q : ℝ)*(n : ℝ)^(ℓ-2) := by exact_mod_cast lost
  have scaled := mul_le_mul_of_nonneg_right rate (show 0 ≤ (n : ℝ)^(ℓ-2) by positivity)
  have power : ℓ-1 = ℓ-2+1 := by omega
  have step : (n : ℝ)^(ℓ-1) = (n : ℝ)^(ℓ-2)*n := by rw [power,pow_succ]
  have h : a*(n : ℝ)^(ℓ-1) ≤ B := by rw [step] at initial ⊢; nlinarith only [bound,scaled,initial]
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by exact_mod_cast size) _) nonneg).trans h

/-- Transfer a walk hypothesis at the original normalization to the actual
induced graph left after vertices and edges are removed. -/
theorem robust_after_deletions {V : Type*} [Fintype V] [DecidableEq V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (U : Finset V) {ℓ : ℕ} (len : 3 ≤ ℓ)
    {a : ℝ} (pos : 0 < a) (rate : (((ℓ-1)*U.card+ℓ*D.maxDegree : ℕ) : ℝ) ≤ a*Fintype.card V)
    (walks : ∀ u v : ↥Uᶜ, 2*a*(Fintype.card V : ℝ)^(ℓ-1) ≤
      ((G.finsetWalkLength ℓ u.val v.val).card : ℝ)) :
    ∀ u v : ↥Uᶜ, a*(Fintype.card V : ℝ)^(ℓ-1) ≤
      ((((G.deleteEdges D.edgeSet).induce (Uᶜ : Finset V)).finsetWalkLength ℓ u v).card : ℝ) := by
  intro u v
  exact retain_half_walks pos.le (by omega) (le_refl _)
    (walks u v) (surviving_core_walks G D U len u v) rate

end Conformability
