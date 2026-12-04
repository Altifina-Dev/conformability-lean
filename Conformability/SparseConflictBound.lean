import Mathlib.Analysis.Complex.Exponential
import Mathlib.Tactic.Linarith

/-! The numerical union and repair bounds in Lemma 3.4. -/

namespace Conformability

private theorem sq_lt_eight_pow (n : ℕ) : n^2 < 8^n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ 8]
    have pos : 0 < (8:ℕ)^n := pow_pos (by decide) _
    nlinarith [sq_nonneg (n:ℤ),Nat.zero_le ((n-1)^2)]

private theorem factorial_tail {n B t : ℕ} (size : n ≤ t^2) (scale : 24*B ≤ t) (positive : 0 < t) :
    n*B^t < t.factorial := by
  by_cases zero : B = 0
  · simp [zero,Nat.ne_of_gt positive,Nat.factorial_pos]
  have bd := Real.pow_div_factorial_le_exp (x := (t:ℝ)) (by positivity) t
  have expBound : Real.exp (t:ℝ) ≤ (3:ℝ)^t := by
    rw [← mul_one (t:ℝ),Real.exp_nat_mul]
    have expOne := Real.exp_bound' (x := 1) (by norm_num) (by norm_num) (n := 2) (by decide)
    norm_num [Finset.sum_range_succ,Nat.factorial] at expOne
    exact pow_le_pow_left₀ (Real.exp_pos _).le (by linarith : Real.exp 1 ≤ 3) _
  have fact : t^t ≤ 3^t * t.factorial := by
    exact_mod_cast (div_le_iff₀ (show (0:ℝ) < t.factorial by positivity)).mp (bd.trans expBound)
  have comp : (3:ℕ)^t * ((8:ℕ)^t * B^t) ≤ 3^t*t.factorial := calc
    _ = (24*B)^t := by rw [← mul_assoc,← mul_pow,← mul_pow]; rfl
    _ ≤ t^t := Nat.pow_le_pow_left scale t
    _ ≤ _ := fact
  have strong : 8^t*B^t ≤ t.factorial := Nat.le_of_mul_le_mul_left comp (pow_pos (by decide) _)
  exact (Nat.mul_lt_mul_of_pos_right (size.trans_lt (sq_lt_eight_pow t)) (pow_pos (Nat.pos_of_ne_zero zero) _)).trans_le strong

/-- Exact constants from Lemma 3.4. The same threshold makes the union bound
strict and leaves enough spare colors for greedy repair. -/
theorem sparse_conflict_constants (γ : ℝ) (r n : ℕ) (gpos : 0 < γ) (gsmall : γ < 1)
    (large : 16/γ^2 ≤ r) (order : (n:ℝ) ≤ (1-γ)*r) :
    ∃ B t : ℕ, (∀ k : ℕ, (k:ℝ) ≤ γ*r/100 → k ≤ B) ∧ t ≤ r ∧
      n*B^t < t.factorial ∧ n+B+2*(t-1) < r := by
  let B := ⌊γ*r/100⌋₊
  let t := ⌈γ*r/4⌉₊
  have rb := (div_le_iff₀ (sq_pos_of_pos gpos)).mp large
  have rp : (0:ℝ) < r := by by_contra! h; nlinarith [mul_nonpos_of_nonpos_of_nonneg h (sq_nonneg γ)]
  have b : (B:ℝ) ≤ γ*r/100 := Nat.floor_le (by positivity)
  have tlo : γ*r/4 ≤ (t:ℝ) := Nat.le_ceil _
  have thi : (t:ℝ) < γ*r/4+1 := Nat.ceil_lt_add_one (by positivity)
  have tpR : (0:ℝ) < t := by nlinarith [mul_pos gpos rp]
  have tp : 0 < t := by exact_mod_cast tpR
  have nr : n ≤ r := by exact_mod_cast (show (n:ℝ) ≤ r by nlinarith [mul_nonneg gpos.le rp.le])
  have sq : r ≤ t^2 := by
    have base := mul_le_mul_of_nonneg_right rb rp.le
    have sq := mul_self_le_mul_self (show 0 ≤ γ*r/4 by positivity) tlo
    exact_mod_cast (show (r:ℝ) ≤ (t:ℝ)^2 by nlinarith)
  have scale : 24*B ≤ t := by exact_mod_cast (show (24:ℝ)*B ≤ t by nlinarith [mul_nonneg gpos.le rp.le])
  refine ⟨B,t,(fun k hk => Nat.le_floor hk),Nat.ceil_le.mpr ?_,factorial_tail (nr.trans sq) scale tp,?_⟩
  · nlinarith [mul_lt_mul_of_pos_right gsmall rp]
  · have tm : (↑(t-1) : ℝ) = (t:ℝ)-1 := by rw [Nat.cast_sub tp,Nat.cast_one]
    exact_mod_cast (show (n:ℝ)+B+2*(↑(t-1):ℝ) < r by rw [tm]; nlinarith [mul_pos gpos rp])

end Conformability
