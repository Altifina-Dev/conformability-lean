import Conformability.LargePairRoom
import Conformability.EvenExteriorCompletion

/-! Uniform choices for the low matching, the two Hall matches and the reserved colors in Corollary 3.11(2). -/

namespace Conformability

/-- For a fixed positive high-vertex threshold the number of high vertices and
the largest boundary color class are both arbitrarily small fractions of Δ. -/
theorem boundary_sparsity_tolerance (τ ε : ℝ) (ht : 0 < τ) (he : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ D ≥ N, ∀ e z : ℕ,
      (e:ℝ) ≤ η*(D:ℝ)^2 → (z:ℝ)*(τ*D) ≤ 2*e →
      ((z+(4+4*e/D)+4:ℕ):ℝ) ≤ ε*D := by
  let η := min (ε*τ/16) (ε/16)
  have pos : 0<η := lt_min (by positivity) (by positivity)
  obtain ⟨N,hN⟩ := exists_nat_ge (32/ε)
  refine ⟨η,pos,max 1 N,?_⟩
  intro D big e z budget high
  have Dpos : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have tiny : 32 ≤ ε*D := by
    have h := (div_le_iff₀ he).mp (hN.trans (show (N:ℝ) ≤ D by exact_mod_cast (show N≤D by omega)))
    linarith
  have quad1 := mul_le_mul_of_nonneg_right (min_le_left (ε*τ/16) (ε/16)) (sq_nonneg (D:ℝ))
  have quad2 := mul_le_mul_of_nonneg_right (min_le_right (ε*τ/16) (ε/16)) (sq_nonneg (D:ℝ))
  have zbd : (z:ℝ) ≤ ε*D/4 := by
    apply (mul_le_mul_iff_left₀ (mul_pos ht Dpos)).mp
    change (e:ℝ) ≤ min _ _*_ at budget
    nlinarith
  have nat := Nat.div_mul_le_self (4*e) D
  have divbound : ((4*e/D:ℕ):ℝ)*(D:ℝ) ≤ 4*(e:ℝ) := by exact_mod_cast nat
  have kbd : ((4*e/D:ℕ):ℝ) ≤ ε*D/4 := by
    apply (mul_le_mul_iff_left₀ Dpos).mp
    change (e:ℝ) ≤ min _ _*_ at budget
    nlinarith
  push_cast
  linarith

/-- The two margins and a quadratic choice of the high threshold give the
strict ratio needed for a matching of size greater than max(m,Δ/2)+k+2z. -/
theorem large_exterior_room (D m z k t : ℕ) (γ : ℝ) (hg : 0 < γ) (small : γ ≤ 1/4)
    (dp : 0<D) (orders : m+1 ≤ D) (inner : γ*D ≤ m) (outer : γ*D ≤ (D:ℝ)+1-m)
    (threshold : (t:ℝ) ≤ γ^2*D/100+1) (tiny : ((z+k+4:ℕ):ℝ) ≤ γ^2*D/1000) :
    2*(m+t+1)*(max m (D/2)+k+2*z) < (D+1+m-z)*(m-z) ∧
      4*z ≤ D ∧ 2*z+k ≤ m ∧ 2*t+k+z < m ∧ 2*t+k+z+m < D+1 ∧
      4*(z+1) ≤ D+1 ∧ 2*(z+1) ≤ min m (D+1-m) := by
  have d : 0 < (D:ℝ) := by exact_mod_cast dp
  have positive : 0 < γ*D := mul_pos hg d
  have realD : γ*D ≤ D := by nlinarith [mul_le_mul_of_nonneg_right small d.le]
  have square : γ^2*D ≤ γ*D := by nlinarith [mul_le_mul_of_nonneg_right small positive.le]
  push_cast at tiny
  have available : z ≤ D+1+m := by exact_mod_cast (show (z:ℝ) ≤ (D:ℝ)+1+m by linarith)
  have zs : z ≤ m := by exact_mod_cast (show (z:ℝ) ≤ (m:ℝ) by linarith)
  have scarce : 4*((k:ℝ)+3*z+1) ≤ γ*D := by linarith
  have slack := low_pairs_linear_slack m D z k γ inner outer scarce available
  refine ⟨low_pairs_ratio_room _ _ _ _ _ _ γ hg dp (by omega) inner zs slack (by linarith),?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show 4*(z:ℝ) ≤ D by linarith)
  · exact_mod_cast (show 2*(z:ℝ)+k ≤ m by linarith)
  · exact_mod_cast (show 2*(t:ℝ)+k+z < m by linarith)
  · exact_mod_cast (show 2*(t:ℝ)+k+z+m < (D:ℝ)+1 by linarith)
  · exact_mod_cast (show 4*((z:ℝ)+1) ≤ (D:ℝ)+1 by linarith)
  · apply le_min
    · exact_mod_cast (show 2*((z:ℝ)+1) ≤ (m:ℝ) by linarith)
    · have h : 2*(z+1)+m ≤ D+1 := by exact_mod_cast (show 2*((z:ℝ)+1)+m ≤ (D:ℝ)+1 by linarith)
      omega

end Conformability
