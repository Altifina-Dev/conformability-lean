import Conformability.Walks

/-! Counting walks through a prescribed middle edge in §2.3, Step 3. -/

open Finset SimpleGraph

namespace Conformability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem count_zero_walks (u v : V) :
    (G.finsetWalkLength 0 u v).card = if u = v then 1 else 0 := by
  by_cases h : u = v
  · subst v
    simp [SimpleGraph.finsetWalkLength]
  · simp [SimpleGraph.finsetWalkLength, h]

/-- Split each walk at its unique vertex after the first `m` edges. -/
theorem walk_count_add (m n : ℕ) (u v : V) :
    (G.finsetWalkLength (m + n) u v).card =
      ∑ p, (G.finsetWalkLength m u p).card * (G.finsetWalkLength n p v).card := by
  induction m generalizing u with
  | zero => simp [count_zero_walks, ite_mul]
  | succ m ih =>
    rw [Nat.succ_add, Overfull.Expansion.walk_count_rec]
    simp_rw [ih]
    rw [sum_comm]
    apply sum_congr rfl
    intro p _
    rw [Overfull.Expansion.walk_count_rec, sum_mul]

open private reverse_walk_count from Conformability.Walks

/-- Join a walk from `u` to `P` to a reversed walk from `v` to `Q`
across one ordered adjacent pair in `P × Q`. -/
theorem walks_join_across_edges (P Q : Finset V) (m n : ℕ) (u v : V)
    {a b : ℝ} (ha : 0 ≤ a)
    (hP : ∀ p ∈ P, a ≤ ((G.finsetWalkLength m u p).card : ℝ))
    (hQ : ∀ q ∈ Q, a ≤ ((G.finsetWalkLength n v q).card : ℝ))
    (hE : b ≤ (((P ×ˢ Q).filter fun pq => G.Adj pq.1 pq.2).card : ℝ)) :
    a ^ 2 * b ≤ ((G.finsetWalkLength (m + (n + 1)) u v).card : ℝ) := by
  let E := (P ×ˢ Q).filter fun pq => G.Adj pq.1 pq.2
  let c (k : ℕ) (x y : V) : ℝ := ((G.finsetWalkLength k x y).card : ℝ)
  have hnonneg (k : ℕ) (x y : V) : 0 ≤ c k x y := Nat.cast_nonneg _
  have hQ' (q : V) (hq : q ∈ Q) : a ≤ c n q v := by
    unfold c
    rw [reverse_walk_count G n q v]
    exact hQ q hq
  have hmem (e : V × V) : e ∈ E ↔ e.1 ∈ P ∧ e.2 ∈ Q.filter (G.Adj e.1) := by
    simp [E, and_assoc]
  calc
    a ^ 2 * b ≤ a ^ 2 * (E.card : ℝ) := mul_le_mul_of_nonneg_left hE (sq_nonneg a)
    _ = ∑ _e ∈ E, a * a := by simp [pow_two, mul_comm]
    _ ≤ ∑ e ∈ E, c m u e.1 * c n e.2 v := by
      apply sum_le_sum
      intro e he
      obtain ⟨hp, hq⟩ := (hmem e).mp he
      exact mul_le_mul (hP e.1 hp) (hQ' e.2 (mem_filter.mp hq).1) ha (hnonneg m u e.1)
    _ = ∑ p ∈ P, ∑ q ∈ Q.filter (G.Adj p), c m u p * c n q v :=
      sum_finset_product' E P (fun p => Q.filter (G.Adj p)) hmem
        (f := fun p q => c m u p * c n q v)
    _ ≤ ∑ p ∈ P, c m u p * c (n + 1) p v := by
      apply sum_le_sum
      intro p _
      rw [← mul_sum]
      apply mul_le_mul_of_nonneg_left _ (hnonneg m u p)
      unfold c
      rw [Overfull.Expansion.walk_count_rec, Nat.cast_sum]
      exact sum_le_sum_of_subset_of_nonneg
        (fun q hq => (G.mem_neighborFinset p q).mpr (mem_filter.mp hq).2)
        (fun _ _ _ => Nat.cast_nonneg _)
    _ ≤ ∑ p, c m u p * c (n + 1) p v :=
      sum_le_sum_of_subset_of_nonneg (subset_univ P)
        (fun p _ _ => mul_nonneg (hnonneg m u p) (hnonneg (n + 1) p v))
    _ = _ := by
      unfold c
      rw [walk_count_add G m (n + 1), Nat.cast_sum]
      simp

/-- Two three-walks and the middle edge give the seven-walk estimate of §2.3, Step 3. -/
theorem seven_walks_join_across_edges (P Q : Finset V) (u v : V) {a b : ℝ} (ha : 0 ≤ a)
    (hP : ∀ p ∈ P, a ≤ ((G.finsetWalkLength 3 u p).card : ℝ))
    (hQ : ∀ q ∈ Q, a ≤ ((G.finsetWalkLength 3 v q).card : ℝ))
    (hE : b ≤ (((P ×ˢ Q).filter fun pq => G.Adj pq.1 pq.2).card : ℝ)) :
    a ^ 2 * b ≤ ((G.finsetWalkLength 7 u v).card : ℝ) :=
  walks_join_across_edges G P Q 3 3 u v ha hP hQ hE

end Conformability
