import Conformability.MarkedCrossingScale
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Conformability.CrossingSelection
open Classical

/-- Choose the high-star parameter after the final palette tolerance.
A single integer budget controls both kinds of paths, the surviving rows
and columns, and the density required to finish either enlarged core. -/
theorem two_core_finish_scale (ε : ℝ) (positive : 0<ε) (N₀ : ℕ) :
    ∃ k : ℕ, 10000≤k ∧ ∃ N : ℕ, ∀ D, N≤D → ∀ a : ℕ, 100*a≤D/(k*k) →
      let h := D/k
      let r := a+D/(k*k)+1
      let b := 2*h+10
      0<b ∧ 100*b≤D+1 ∧ a≤b ∧ r≤b ∧ 1+h+k≤b ∧ 5*a+10+k≤b ∧
      ∀ m : ℕ, D≤m+a → m≤D+a → N₀≤m ∧ (16*b:ℝ)≤ε*m ∧
        ∀ d : ℕ, D≤d+h+r → 3*m≤4*d := by
  obtain ⟨j,hj⟩ := exists_nat_gt (256/ε)
  let k := max j 10000
  have large : 10000≤k := le_max_right ..
  have kpos : 0<k := by omega
  have kp : (0:ℝ)<k := by exact_mod_cast kpos
  have jle : (j:ℝ)≤k := by exact_mod_cast (le_max_left j 10000)
  have rate : (256:ℝ)≤ε*k := by have := (div_lt_iff₀ positive).mp hj; nlinarith only [this,mul_le_mul_of_nonneg_left jle positive.le]
  refine ⟨k,large,max (100*k*k) (2*N₀),?_⟩
  intro D big a cut
  let h := D/k
  let r := a+D/(k*k)+1
  let b := 2*h+10
  have base : 100*k*k≤D := (le_max_left ..).trans big
  have nb : 2*N₀≤D := (le_max_right ..).trans big
  have hk : h*k≤D := Nat.div_mul_le_self ..
  have lower : 100*k≤h := (Nat.le_div_iff_mul_le kpos).mpr base
  have high : 10000*h≤D := (Nat.mul_le_mul_right h large).trans (by simpa only [Nat.mul_comm h k] using hk)
  have t : D/(k*k)≤h := Nat.div_le_div_left (Nat.le_mul_of_pos_right k kpos) kpos
  have small : 100*a≤h := cut.trans t
  change 0<b ∧ 100*b≤_ ∧ a≤b ∧ r≤b ∧ _≤b ∧ _≤b ∧ _
  refine ⟨by dsimp [b];omega,by dsimp [b];omega,by dsimp [b];omega,by dsimp [b,r];omega,
    by dsimp [b];omega,by dsimp [b];omega,?_⟩
  intro m ml mu
  have cap : b*k≤4*D := (Nat.mul_le_mul_right k (show b≤4*h by dsimp [b];omega)).trans (by
    calc 4*h*k=4*(h*k) := Nat.mul_assoc ..
         _≤4*D := Nat.mul_le_mul_left 4 hk)
  have realCap : (b:ℝ)*k≤4*D := by exact_mod_cast cap
  have dm : (D:ℝ)≤2*m := by exact_mod_cast (show D≤2*m by omega)
  have non : (0:ℝ)≤m := Nat.cast_nonneg m
  have tol : (16*b:ℝ)≤ε*m := by
    apply (le_of_mul_le_mul_right _ kp)
    nlinarith only [realCap,dm,mul_le_mul_of_nonneg_right rate non]
  exact ⟨by omega,tol,fun d _ => by omega⟩
end Conformability.CrossingSelection
