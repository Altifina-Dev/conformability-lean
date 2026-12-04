import Conformability.BipartiteCoreSufficiency
import Conformability.TwoCoreSufficiency
import Conformability.OneCoreSufficiency
import Conformability.DenseClique
import Conformability.Corollary

namespace Conformability

/-- Theorem 1.1. At all sufficiently large orders, a graph of maximum
degree Δ with n+1 ≤ 2Δ has a total (Δ+1)-coloring exactly when it is
admissible. -/
theorem theorem_1_1 : LargeOrderConjecture :=
  characterization_from_three_core_theorems two_core_sufficiency one_core_sufficiency bipartite_core_sufficiency

/-- Corollary 1.2 with the same threshold as Theorem 1.1. For n ≤ 2Δ+1
the total chromatic number is at most Δ+2. -/
theorem corollary_1_2 : ∃ n₀, MainAt n₀ ∧ TotalBoundAt n₀ :=
  characterization_and_total_bound theorem_1_1

end Conformability
