import Conformability.MaximumCutDeficits
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp

/-! Integer and real scale choices for the large-family branch of §6. -/

namespace Conformability.BipartiteAuxiliary

/-- Choose the cut tolerance before the degree. The integer scale then
controls both the total crossing deficit and the two final palette tolerances. -/
theorem large_cut_scale (η : ℝ) (positive : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ D : ℕ, N ≤ D → ∃ z : ℕ,
      1 ≤ z ∧ 1000000000000*z ≤ D ∧ (20000004:ℝ)*z ≤ η*D ∧
      δ*D ≤ z ∧ 2*δ*(D:ℝ)^2 ≤ (z:ℝ)^2 := by
  obtain ⟨K,hK⟩ := exists_nat_gt (max (1000000000000:ℝ) (20000004/η))
  have size : 1000000000000 ≤ K := by
    exact_mod_cast (le_max_left _ _).trans hK.le
  have ratio := (div_lt_iff₀ positive).mp ((le_max_right _ _).trans_lt hK)
  have pos : 0 < (K:ℝ) := by exact_mod_cast (show 0<K by omega)
  have one : 1 ≤ (K:ℝ) := by exact_mod_cast (show 1≤K by omega)
  let δ : ℝ := 1/(8*(K:ℝ)^2)
  refine ⟨δ,by dsimp [δ]; positivity,K,?_⟩
  intro D hd
  let z := D/K
  have nz : 1 ≤ z := (Nat.le_div_iff_mul_le (by omega : 0<K)).mpr (by simpa using hd)
  have lo : K*z ≤ D := Nat.mul_div_le D K
  have hi : D < (z+1)*K := (Nat.div_lt_iff_lt_mul (by omega : 0<K)).mp (by change z<z+1; omega)
  have twice : D ≤ 2*(K:ℝ)*z := by
    have a : D ≤ 2*(K*z) := by
      have h := Nat.mul_le_mul_right K nz
      rw [Nat.add_mul,Nat.one_mul,Nat.mul_comm z K] at hi
      simpa [Nat.mul_comm] using (show D ≤ 2*(z*K) by rw [Nat.mul_comm z K] at *; omega)
    rw [mul_assoc]
    exact_mod_cast a
  have ratio' := mul_le_mul_of_nonneg_right ratio.le (Nat.cast_nonneg z)
  have dlo : (K:ℝ)*z ≤ D := by exact_mod_cast lo
  have dz : (0:ℝ) ≤ z := Nat.cast_nonneg _
  have Kz : (K:ℝ)*z ≤ (K:ℝ)^2*z := by
    apply mul_le_mul_of_nonneg_right _ dz
    nlinarith [mul_nonneg pos.le (sub_nonneg.mpr one)]
  refine ⟨z,nz,(Nat.mul_le_mul_right z size).trans lo,?_,?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left dlo positive.le]
  · dsimp [δ]
    rw [one_div_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    nlinarith [mul_nonneg pos.le dz]
  · have square := pow_le_pow_left₀ (Nat.cast_nonneg D) twice 2
    dsimp [δ]
    field_simp
    nlinarith only [square]

end Conformability.BipartiteAuxiliary
