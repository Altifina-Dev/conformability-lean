import Conformability.Statements
import Conformability.BlockedCut
import Overfull.Completion

/-! The three sufficiency inputs as stated in §2.2. These are propositions for
which the verification still requires proofs. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Theorem 2.4. The cores partition an induced subgraph together with its exceptional set. -/
def TwoCores : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let D := G.maxDegree
    ∀ S A B U : Finset (Fin n),
    n + 1 ≤ 2 * D → Admissible G D →
    Disjoint A B → Disjoint A U → Disjoint B U → A ∪ B ∪ U = S →
    (U.card : ℝ) ≤ η * D → |(A.card : ℝ) - D| ≤ η * D → |(B.card : ℝ) - D| ≤ η * D →
    (1 - η) * D ≤ ((G.induce (A : Set _)).minDegree : ℝ) →
    (1 - η) * D ≤ ((G.induce (B : Set _)).minDegree : ℝ) →
    ((S = univ ∧ 2 * D = n + 1 ∧
      ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v) ∨
      deficiency (G.induce (S : Set _)) D < D) →
    Nonempty (TotalColoring G (D + 1))

/-- Theorem 2.5. The walk counts are in the induced subgraph itself. -/
def OneCore : Prop :=
  ∀ c b : ℝ, 0 < c → 0 < b → ∀ L : ℕ, Odd L → 3 ≤ L →
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let D := G.maxDegree
    ∀ W : Finset (Fin n), n + 1 ≤ 2 * D → Admissible G D →
    (1 + c) * D ≤ (W.card : ℝ) →
    (deficiency (G.induce (W : Set _)) D : ℝ) ≤ η * (D : ℝ)^2 →
    (∀ u v : W, b * (D : ℝ)^(L - 1) ≤
      (((G.induce (W : Set _)).finsetWalkLength L u v).card : ℝ)) →
    Nonempty (TotalColoring G (D + 1))

/-- Theorem 2.6. Only the even-order regular components must be conformable. -/
def BipartiteCore : Prop :=
  ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
    ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    let D := G.maxDegree
    n + 1 ≤ 2 * D →
    (∃ S : Finset (Fin n), (1 - η) * (D : ℝ)^2 ≤ (edgeCutSize G S : ℝ)) →
    (∀ C : G.ConnectedComponent, Even (Fintype.card C) →
      C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D) →
    Nonempty (TotalColoring G (D + 1))

end Conformability
