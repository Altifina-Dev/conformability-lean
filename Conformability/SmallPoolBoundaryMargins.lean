import Conformability.LargeBoundaryMargins

/-! Margins for the small singleton pool with every exterior vertex marked. -/

namespace Conformability

theorem small_pool_boundary_margins (D m u x a k t E : ℕ) (γ : ℝ)
    (pos : 0 < γ) (small : γ ≤ 1/4) (dp : 2 ≤ D) (pools : m+u=D+1) (outside : x ≤ u)
    (singles : (u:ℝ) ≤ γ*D/10000) (low : γ*D/1000 ≤ t) (high : (t:ℝ) ≤ γ*D/1000+1)
    (tiny : ((a+k+10:ℕ):ℝ) ≤ γ*D/10000) (eb : (E:ℝ) ≤ (D:ℝ)^2/1000) :
    u+a ≤ t ∧ 2*k+2*a+x ≤ m ∧ u+a+D/2+x ≤ D+1 ∧
    (D/2+a+x)+2*t+(2*k+a+x)+u < D+1 ∧ (1+t)+(2+k)+3*a+D/2 < D ∧
    100*(a+x+1) ≤ D ∧ 100*E ≤ (D/2)*D ∧
    ((max (1+t+a) (2+k+a):ℕ):ℝ) ≤ γ*D/100 ∧ 2*(t+a) ≤ D := by
  have gd : γ*(D:ℝ) ≤ D := by nlinarith [mul_le_mul_of_nonneg_right small (Nat.cast_nonneg D)]
  have ds : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have ex : (x:ℝ) ≤ u := by exact_mod_cast outside
  have pp : (m:ℝ)+u=D+1 := by exact_mod_cast pools
  have hr : ((D/2:ℕ):ℝ)*2 ≤ D := by exact_mod_cast Nat.div_mul_le_self D 2
  have hl : (D:ℝ) ≤ 3*((D/2:ℕ):ℝ) := by exact_mod_cast (show D≤3*(D/2) by omega)
  push_cast at tiny
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (u:ℝ)+a ≤ t by linarith)
  · exact_mod_cast (show 2*(k:ℝ)+2*a+x ≤ m by linarith)
  · exact_mod_cast (show (u:ℝ)+a+(D/2:ℕ)+x ≤ D+1 by linarith)
  · exact_mod_cast (show ((D/2:ℕ):ℝ)+a+x+2*t+(2*k+a+x)+u < D+1 by linarith)
  · exact_mod_cast (show (1+(t:ℝ))+(2+k)+3*a+(D/2:ℕ) < D by linarith)
  · exact_mod_cast (show 100*((a:ℝ)+x+1) ≤ D by linarith)
  · exact_mod_cast (show 100*(E:ℝ) ≤ ((D/2:ℕ):ℝ)*D by nlinarith [mul_le_mul_of_nonneg_right hl ds.le])
  · push_cast
    exact max_le (by linarith) (by linarith)
  · exact_mod_cast (show 2*((t:ℝ)+a) ≤ D by linarith)

end Conformability
