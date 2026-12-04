import Conformability.SelectOneCore

/-! Quantitative choices for selecting a nearby core and finishing both boundary branches. -/

namespace Conformability

theorem one_core_scale (b : ℝ) (bp : 0<b) (ℓ : ℕ) :
    ∃ α : ℝ, 0<α ∧ α ≤ 1/6 ∧ α*(ℓ:ℝ)*2^ℓ ≤ b := by
  let d : ℝ := ((ℓ:ℝ)+1)*2^ℓ
  have pos : 0<d := by dsimp [d]; positivity
  let α := min (1/8) (b/d)
  have ap : 0<α := lt_min (by norm_num) (div_pos bp pos)
  have loss : α*d ≤ b := (le_div_iff₀ pos).mp (min_le_right ..)
  refine ⟨α,ap,(min_le_left ..).trans (by norm_num),?_⟩
  dsimp [d] at loss
  nlinarith [mul_nonneg ap.le (show (0:ℝ) ≤ 2^ℓ by positivity)]

theorem one_core_selection_scale (α c η : ℝ) (ap : 0<α) (cp : 0<c) (ep : 0<η) :
    ∃ κ : ℝ, 0<κ ∧ 6*κ ≤ 1 ∧ 4*κ ≤ α/2 ∧ 8*κ ≤ c ∧ κ^2 ≤ η ∧
    ∃ N : ℕ, ∀ D ≥ N, 0<D ∧ 2*(1+(D.sqrt:ℝ)) ≤ α/2*D ∧ 16 ≤ c*D ∧ 4*D.sqrt ≤ D := by
  let κ := min (1/8) (min (α/8) (min (c/8) η))
  have kp : 0<κ := lt_min (by norm_num) (lt_min (by positivity) (lt_min (by positivity) ep))
  have k1 : κ ≤ 1/8 := min_le_left ..
  have ka : κ ≤ α/8 := (min_le_right ..).trans (min_le_left ..)
  have kc : κ ≤ c/8 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have ke : κ ≤ η := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  obtain ⟨N,hN⟩ := sqrt_sparse_threshold α ap
  obtain ⟨M,hM⟩ := exists_nat_ge (16/c)
  refine ⟨κ,kp,by linarith,by linarith,by linarith,by nlinarith [mul_nonneg kp.le (show 0≤1-κ by linarith)],
    max 1 (max M N),?_⟩
  intro D big
  have dp : 0<D := by omega
  have dr : (1:ℝ) ≤ D := by exact_mod_cast dp
  obtain ⟨rm,_,_,thin⟩ := hN D (by omega)
  have cd := (div_le_iff₀ cp).mp (hM.trans (show (M:ℝ) ≤ D by exact_mod_cast (show M≤D by omega)))
  push_cast at thin
  refine ⟨dp,?_,by linarith,by omega⟩
  nlinarith [mul_le_mul_of_nonneg_left dr ap.le]

end Conformability
