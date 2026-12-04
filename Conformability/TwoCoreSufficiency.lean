import Conformability.LargeDeficientTwoCore
import Conformability.TwoCoresFromLargeDeficiency

namespace Conformability

/-- Theorem 2.4 of the 3 December revision, with one tolerance and one
order threshold for both alternatives. -/
theorem two_core_sufficiency : TwoCores := by
  apply CrossingSelection.two_cores_of_large_deficient_shore
  intro τ pos
  obtain ⟨η,ep,N,finish⟩ := large_deficient_two_core τ pos
  refine ⟨η,ep,N,?_⟩
  intro n G _ D a big tol adm cap order clique A B dis la lb da db many surplus
  exact finish G D a big tol adm cap (by simpa only [Fintype.card_fin] using order) clique A B dis la lb da db many surplus

end Conformability
