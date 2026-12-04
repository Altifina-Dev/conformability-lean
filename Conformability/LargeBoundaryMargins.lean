import Conformability.LargeExteriorTolerances

namespace Conformability

/-- The order margin pays for all already assigned exterior labels and
for the sparse-list edge coloring. The same estimates control the two
deficits of the inner residual palettes. -/
theorem large_boundary_margins (D x a z k t : ℕ) (γ : ℝ) (pos : 0 < γ) (small : γ ≤ 1/4) (dp : 0<D)
    (az : a ≤ z) (ext : (x:ℝ) ≤ (1-γ)*(D+1:ℕ))
    (threshold : (t:ℝ) ≤ γ^2*D/1000+1) (tiny : ((z+k+4:ℕ):ℝ) ≤ γ^2*D/1000) :
    x+z+2*t ≤ D+1 ∧ (1+t)+(2+k)+3*z+D/2 < D ∧
      2*((1+t+z:ℕ):ℝ) ≤ γ*(D+1:ℕ)/100 ∧
      ((max (1+t+a) (2+k+a):ℕ):ℝ) ≤ γ*D/100 ∧ 2*(t+a) ≤ D := by
  have d : 0 < (D:ℝ) := by exact_mod_cast dp
  have gd : γ*(D:ℝ) ≤ D := by nlinarith [mul_le_mul_of_nonneg_right small d.le]
  have gg : γ^2*D ≤ γ*D := by nlinarith [mul_le_mul_of_nonneg_right small (mul_nonneg pos.le d.le)]
  have da : (a:ℝ) ≤ z := by exact_mod_cast az
  have half : ((D/2:ℕ):ℝ) ≤ D/2 := by
    have h : ((D/2:ℕ):ℝ)*2 ≤ D := by exact_mod_cast Nat.div_mul_le_self D 2
    linarith
  push_cast at ext tiny ⊢
  refine ⟨?_,?_,by nlinarith,?_,?_⟩
  · exact_mod_cast (show (x:ℝ)+z+2*t ≤ D+1 by nlinarith)
  · exact_mod_cast (show (1+(t:ℝ))+(2+k)+3*z+((D/2:ℕ):ℝ) < D by nlinarith)
  · rw [max_le_iff]
    constructor <;> nlinarith
  · exact_mod_cast (show 2*((t:ℝ)+a) ≤ D by nlinarith)

end Conformability
