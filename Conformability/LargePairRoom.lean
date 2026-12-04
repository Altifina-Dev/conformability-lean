import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/-! Quantitative matching slack for the large-exterior boundary coloring. -/

namespace Conformability

/-- Convert the ratio bound for a matching into the linear spare room needed
for both the high partners and the ordinary pairs. -/
theorem low_pairs_ratio_room (n m D z t need : ℕ) (γ : ℝ) (pos : 0 < γ) (dp : 0 < D)
    (order : n ≤ 2*D) (margin : γ*D ≤ m) (zs : z ≤ m)
    (slack : 2*(need:ℝ)+γ*D/2 ≤ n) (tiny : 8*((z:ℝ)+t+1) ≤ γ^2*D) :
    2*(m+t+1)*need < n*(m-z) := by
  have d : 0 < (D:ℝ) := by exact_mod_cast dp
  have N : (n:ℝ) ≤ 2*D := by exact_mod_cast order
  have nonneg : 0 ≤ (m:ℝ)+t+1 := by positivity
  have s := mul_le_mul_of_nonneg_right slack nonneg
  have delta := mul_le_mul_of_nonneg_left margin (show 0 ≤ γ*D by positivity)
  have little := mul_le_mul_of_nonneg_right tiny d.le
  have error := mul_le_mul_of_nonneg_right N (show 0 ≤ (z:ℝ)+t+1 by positivity)
  have positive : 0 < γ*D := mul_pos pos d
  have final : 2*((m:ℝ)+t+1)*need < n*((m:ℝ)-z) := by
    nlinarith [sq_pos_of_pos positive,mul_nonneg positive.le (show 0 ≤ (t:ℝ)+1 by positivity)]
  exact_mod_cast (show 2*((m:ℝ)+t+1)*need < n*((m-z:ℕ):ℝ) by rwa [Nat.cast_sub zs])

/-- The source's linear margins imply the preceding slack simultaneously
at m and at half of Δ. -/
theorem low_pairs_linear_slack (m D z k₀ : ℕ) (γ : ℝ) (marg : γ*D ≤ m)
    (outside : γ*D ≤ (D:ℝ)+1-m) (small : 4*((k₀:ℝ)+3*z+1) ≤ γ*D) (available : z ≤ D+1+m) :
    2*((max m (D/2)+k₀+2*z:ℕ):ℝ)+γ*D/2 ≤ (D+1+m-z:ℕ) := by
  have half : ((D/2:ℕ):ℝ)*2 ≤ D := by exact_mod_cast Nat.div_mul_le_self D 2
  rw [Nat.cast_sub available]
  push_cast
  rcases le_total m (D/2) with h | h
  · rw [max_eq_right (by exact_mod_cast h)]
    linarith
  · rw [max_eq_left (by exact_mod_cast h)]
    linarith

end Conformability
