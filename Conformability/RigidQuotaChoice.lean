import Conformability.Allocation
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! Choosing the sizes of the two §6 color families in the even-weight case. -/

namespace Conformability.SignedAllocation

/-- Decrease the target to an attainable even weight, either by moving one color
or, when both shores are odd, by reserving a crossing pair and maximizing the
larger family. In the latter case the larger family will color the pair. -/
theorem rigid_quota_choice (a b : ℤ) (lo k hi : ℕ) (lower : lo < k) (upper : k < hi) :
    ∃ k' p : ℕ, lo ≤ k' ∧ k' ≤ hi ∧ p ≤ 1 ∧
      Even (b-p+k'*(a-b)) ∧ b-p+k'*(a-b) ≤ b+k*(a-b) ∧
      (p=1 → Odd a ∧ Odd b ∧ ((0 ≤ a-b ∧ k'=lo) ∨ (a-b<0 ∧ k'=hi))) := by
  let d := a-b
  let target := b+k*d
  by_cases even : Even target
  · exact ⟨k,0,lower.le,upper.le,by decide,by simpa [target,d] using even,by simp,by omega⟩
  have odd : Odd target := Int.not_even_iff_odd.mp even
  obtain ⟨z,hz⟩ := odd
  by_cases ed : Even d
  · obtain ⟨h,hh⟩ := ed
    have old : (k:ℤ)*d = 2*((k:ℤ)*h) := by rw [hh]; ring
    have bOdd : Odd b := ⟨z-k*h,by dsimp only [target] at hz; omega⟩
    obtain ⟨bh,hb⟩ := bOdd
    have aOdd : Odd a := ⟨bh+h,by dsimp only [d] at hh; omega⟩
    have good (j : ℕ) : Even (b-1+j*d) := by
      exact ⟨bh+j*h,by rw [hb,hh]; ring⟩
    by_cases nonneg : 0 ≤ d
    · have hL := mul_le_mul_of_nonneg_right (show (lo:ℤ) ≤ k by exact_mod_cast lower.le) nonneg
      exact ⟨lo,1,le_rfl,lower.le.trans upper.le,le_rfl,good lo,by
        change b-1+lo*d ≤ b+k*d; omega,fun _ => ⟨aOdd,⟨bh,hb⟩,Or.inl ⟨nonneg,rfl⟩⟩⟩
    · have hH := mul_le_mul_of_nonpos_right (show (k:ℤ) ≤ hi by exact_mod_cast upper.le) (le_of_not_ge nonneg)
      exact ⟨hi,1,lower.le.trans upper.le,le_rfl,le_rfl,good hi,by
        change b-1+hi*d ≤ b+k*d; omega,fun _ => ⟨aOdd,⟨bh,hb⟩,Or.inr ⟨lt_of_not_ge nonneg,rfl⟩⟩⟩
  · obtain ⟨dh,hd⟩ := Int.not_even_iff_odd.mp ed
    by_cases positive : 0 < d
    · have hsub : ((k-1:ℕ):ℤ) = (k:ℤ)-1 := by omega
      have shift : b-0+((k-1:ℕ):ℤ)*d=target-d := by rw [hsub]; dsimp [target]; ring
      refine ⟨k-1,0,by omega,by omega,by decide,?_,?_,by omega⟩
      · change Even (b-0+((k-1:ℕ):ℤ)*d)
        rw [shift]
        exact ⟨z-dh,by omega⟩
      · change b-0+((k-1:ℕ):ℤ)*d ≤ target
        omega
    · have shift : b-0+((k+1:ℕ):ℤ)*d=target+d := by push_cast; dsimp [target]; ring
      refine ⟨k+1,0,by omega,by omega,by decide,?_,?_,by omega⟩
      · change Even (b-0+((k+1:ℕ):ℤ)*d)
        rw [shift]
        exact ⟨z+dh+1,by omega⟩
      · change b-0+((k+1:ℕ):ℤ)*d ≤ target
        omega

end Conformability.SignedAllocation
