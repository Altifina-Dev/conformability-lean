import Conformability.Necessity
import Conformability.ChenFu

namespace Conformability

/-- Necessity in Theorem 1.1, at every order and without the density restriction. -/
theorem admissible_of_totalColoring {n D : ℕ} {G : SimpleGraph (Fin n)}
    (h : Nonempty (TotalColoring G (D + 1))) : Admissible G D := by
  obtain ⟨C⟩ := h
  constructor
  · intro m H _ hcopy _
    exact subgraphs_conformable_of_totalColoring C hcopy
  · exact C.excludes_chenFu

end Conformability
