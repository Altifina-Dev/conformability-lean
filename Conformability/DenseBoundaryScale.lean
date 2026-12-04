import Conformability.EquitableClassSizes
import Mathlib.Tactic.Linarith

namespace Conformability

/-- At sufficiently large boundary size choose how many equitable
matchings to start with. The capacity hypothesis bounds the average
matching size. The parity choice keeps the number of even matchings
small enough for the subsequent split. -/
theorem dense_boundary_scale (d e p h k : ℕ) (pos : 0 < d) (dense : 5*d ≤ 2*e)
    (cap : e ≤ d*h) (small : h ≤ d) (supply : 5*d+3*h+6*(k+1) ≤ 3*p) :
    ∃ s b : ℕ, d ≤ s ∧ 1 ≤ b ∧ s*b ≤ e ∧ e ≤ s*(b+1) ∧
      s+(if b%2=0 then s*(b+1)-e else e-s*b)+2*(k+1) ≤ p ∧ b+1 ≤ h+1 := by
  by_cases mid : e < 3*d
  · have hh : 2 ≤ h := by
      by_contra! hh
      have := Nat.mul_le_mul_left d (show h≤1 by omega)
      omega
    refine ⟨d,2,le_rfl,by decide,by omega,by omega,?_,by omega⟩
    simp only [Nat.reduceMod,ite_true]
    omega
  · let a := e/d
    have low : 3 ≤ a := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    have top : a ≤ h := by
      have t := Nat.div_mul_le_self e d
      change a*d ≤ e at t
      exact Nat.le_of_mul_le_mul_right (t.trans (cap.trans_eq (Nat.mul_comm d h))) pos
    let b := if a%2=1 then a else a-1
    have step : 3≤b ∧ b≤a ∧ a≤b+1 ∧ b%2=1 := by dsimp [b]; split <;> omega
    let s := e/b
    have bpos : 0 < b := by omega
    have ds : d ≤ s := (Nat.le_div_iff_mul_le bpos).mpr
      ((Nat.mul_le_mul_left d step.2.1).trans (Nat.mul_div_le e d))
    have used : s*b ≤ e := Nat.div_mul_le_self ..
    have remainder := Nat.mod_add_div e b
    change e%b+b*s=e at remainder
    have extra : e-s*b < b := by
      have h := Nat.mod_lt e bpos
      rw [Nat.mul_comm b s] at remainder
      omega
    have bounded : e < (b+2)*d := by
      have h := Nat.lt_mul_div_succ e pos
      change e < d*(a+1) at h
      exact h.trans_le ((Nat.mul_le_mul_left d (by omega : a+1≤b+2)).trans_eq (Nat.mul_comm ..))
    have diff : (s-d)*b < 2*d := by
      have split := Nat.sub_add_cancel ds
      have e' := used.trans_lt bounded
      nlinarith [congrArg (fun z : ℕ => z*b) split]
    have res := Nat.mul_le_mul_left (s-d) step.1
    have five : 3*s ≤ 5*d := by omega
    have smallR : e ≤ s*(b+1) := by rw [Nat.mul_add,Nat.mul_one]; omega
    refine ⟨s,b,ds,by omega,used,smallR,?_,by omega⟩
    rw [ite_eq_right (by omega : ¬b%2=0)]
    omega

end Conformability
