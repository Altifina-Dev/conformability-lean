import Conformability.ExceptionalEdges
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! The lower endpoint in §6, Step 3, from the available places at the exceptional stars. -/

namespace Conformability.SignedAllocation

open Finset

variable {E I : Type*}

/-- Selecting the lightest edges takes at least the global color fraction of the
negative edges and leaves at least the complementary fraction of the positive edges.
The inequality is multiplied by `q` to avoid division. -/
theorem Star.fraction_lower (s : Star E) (q k : ℤ) (hk : 0 ≤ k) (hle : k ≤ q)
    (negativePlaces : k*s.neg.card ≤ q*s.quota)
    (positivePlaces : (q-k)*s.pos.card ≤
      q*((s.neg.card : ℤ) + s.zero.card + s.pos.card - s.quota)) :
    q*s.lower ≤ k*((s.pos.card : ℤ)-s.neg.card) := by
  have hP : 0 ≤ (s.pos.card : ℤ) := by omega
  have hN : 0 ≤ (s.neg.card : ℤ) := by omega
  have p := mul_nonneg hk hP
  have n := mul_nonneg (sub_nonneg.mpr hle) hN
  unfold Star.lower
  simp only [max_def]
  split <;> try split <;> nlinarith

/-- Summing the local inequalities and the contributions of the freely assigned
ordinary private and internal edges gives the lower bound for the whole graph. -/
theorem weighted_lower (centers : Finset I) (star : I → Star E) (q k : ℤ)
    (hk : 0 ≤ k) (hle : k ≤ q) (n₁ p₁ n₂ p₂ : ℕ)
    (negativePlaces : ∀ i ∈ centers, k*(star i).neg.card ≤ q*(star i).quota)
    (positivePlaces : ∀ i ∈ centers, (q-k)*(star i).pos.card ≤
      q*(((star i).neg.card : ℤ) + (star i).zero.card + (star i).pos.card - (star i).quota)) :
    q*((∑ i ∈ centers, (star i).lower) - n₁ - 2*n₂) ≤
      k*((∑ i ∈ centers, (((star i).pos.card : ℤ)-(star i).neg.card)) +
          p₁ - n₁ + 2*p₂ - 2*n₂) := by
  have hs := sum_le_sum (fun i hi => (star i).fraction_lower q k hk hle
    (negativePlaces i hi) (positivePlaces i hi))
  rw [← mul_sum, ← mul_sum] at hs
  have n₁' : 0 ≤ (n₁ : ℤ) := by omega
  have n₂' : 0 ≤ (n₂ : ℤ) := by omega
  have p₁' : 0 ≤ (p₁ : ℤ) := by omega
  have p₂' : 0 ≤ (p₂ : ℤ) := by omega
  nlinarith only [hs, mul_nonneg hk p₁', mul_nonneg hk p₂',
    mul_nonneg (sub_nonneg.mpr hle) n₁', mul_nonneg (sub_nonneg.mpr hle) n₂']

/-- The mean is below the target, including subtraction of one for a reserved pair. -/
theorem target_above_mean (D k a b : ℤ) (hD : 0 ≤ D) (hk : 0 ≤ k) (hsize : k ≤ D+1)
    (ha : 1 < a) (hb : 1 < b) :
    k*D*(a-b) < (D+1)*(b + k*(a-b) - 1) := by
  nlinarith only [mul_nonneg hk (show 0 ≤ a-2 by omega),
    mul_nonneg (show 0 ≤ D+1-k by omega) (show 0 ≤ b-2 by omega), hD]

end Conformability.SignedAllocation
