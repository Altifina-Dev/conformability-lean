import Conformability.OddRobustPalette
import Conformability.OddEmptyExterior

/-! The odd small-deficiency branch of §5.5 from an admissible graph and robust walks. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

/-- In the odd branch all boundary, exterior and inner colors can be chosen
from the graph hypotheses, including when its core has order 2Δ−1. -/
theorem odd_core_total_of_walks (b : ℝ) (pos : 0 < b) (ℓ : ℕ) (oddℓ : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ D₀ : ℕ, ∀ {S U : Type*} [Fintype S] [Fintype U], ∀ D ≥ D₀, ∀ (G : SimpleGraph (S ⊕ U)),
      Admissible G D → (∀ v, G.degree v ≤ D) → Fintype.card S + Fintype.card U + 1 ≤ 2*D →
      Odd (Fintype.card S) → D+1+deficiency (shoreGraph G) D ≤ Fintype.card S →
      (∀ u v : S, D-(shoreGraph G).degree u ≤ D.sqrt → D-(shoreGraph G).degree v ≤ D.sqrt →
        b*(D:ℝ)^(ℓ-1) ≤ (((shoreGraph G).finsetWalkLength ℓ u v).card:ℝ)) →
      Nonempty (TotalColoring G (D+1)) := by
  classical
  obtain ⟨N,finish⟩ := odd_robust_palette b pos ℓ oddℓ len
  refine ⟨N,?_⟩
  intro S U _ _ D big G adm cap order odd room walks
  obtain ⟨p,_⟩ := odd_core_preparation_of_admissible G D adm cap odd room order
  have jcap (s : S) : (shoreGraph G).degree s ≤ D := by
    have := splitDegree G s
    have := cap (.inl s)
    omega
  obtain ⟨B,_,same,f,hf⟩ := finish (G := shoreGraph G) (D := D) (Y := coreDeficient G D) big odd jcap
    (by omega) room (fun _ hy => (mem_filter.mp hy).2) (.inr (fun y hy => mem_filter.mpr ⟨mem_univ _,hy⟩))
    p.inner p.extremal (coreOmissions p.boundary) p.omissions walks
  exact p.complete_with_changed_omissions order B same f hf

end Conformability
