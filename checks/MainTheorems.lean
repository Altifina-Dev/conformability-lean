import Conformability
open Conformability

example : ∃ n₀, MainAt n₀ := Conformability.theorem_1_1
example : ∃ n₀, MainAt n₀ ∧ TotalBoundAt n₀ := Conformability.corollary_1_2

example (n₀ : ℕ) : MainAt n₀ ↔
    ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n + 1 ≤ 2 * G.maxDegree →
        (Nonempty (TotalColoring G (G.maxDegree + 1)) ↔ Admissible G G.maxDegree) := Iff.rfl

example (n₀ : ℕ) : TotalBoundAt n₀ ↔
    ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      n ≤ 2 * G.maxDegree + 1 → Nonempty (TotalColoring G (G.maxDegree + 2)) := Iff.rfl

#print axioms Conformability.theorem_1_1
#print axioms Conformability.corollary_1_2
