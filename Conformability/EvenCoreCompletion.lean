import Conformability.EvenInnerPreparation
import Conformability.DenseStarCore
import Conformability.EvenTotalCompletion
import Conformability.UniformEvenExterior

/-! The inner order-gap and simultaneous total-coloring conclusions of Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

/-- Final clause of Lemma 5.3. The witnessing preparation includes all vertex,
cut-edge, and private-edge colors. The returned inner coloring is compatible
with that same preparation. -/
theorem even_core_inner_of_gap (γ : ℝ) (positive : 0 < γ) (small : γ < 1) :
    ∃ D₀ : ℕ, ∀ {S U : Type*} [Fintype S] [Fintype U], ∀ D ≥ D₀, ∀ (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ D) → Fintype.card S + Fintype.card U + 1 ≤ 2*D →
      D+1 ≤ Fintype.card S → Even (Fintype.card S) → Conformable (shoreGraph G) D →
      Fintype.card S + deficiency (shoreGraph G) D ≤ 2*(D+1) →
      deficiency (shoreGraph G) D + 2 ≤ D → Fintype.card (CrossingAt G)+2 ≤ D →
      (Fintype.card S + deficiency (shoreGraph G) D = 2*(D+1) →
        D+1 ≤ 2*deficiency (shoreGraph G) D → ∀ u,
        (univ.filter (fun e : CoreBoundaryEdge G D => boundaryOuter e = some u)).card ≠
          Fintype.card (CoreBoundaryEdge G D)) →
      (Even D → ∀ a b : Fin (D+1), a ≠ b → ¬ Occurs (subdividedClique a b) (shoreGraph G)) →
      (Fintype.card S:ℝ) ≤ (2-γ)*D →
      ∃ p : EvenCorePreparation G D, Nonempty (ListEdgeColoring (shoreGraph G) p.palette) := by
  classical
  obtain ⟨N,finish⟩ := dense_even_palette_completion γ positive small
  refine ⟨max N 6,?_⟩
  intro S U _ _ D big G _ cap order large even conf room budget cut noStar excluded gap
  obtain ⟨p,two⟩ := even_inner_preparation G D cap order large even (by omega) conf room budget cut noStar excluded
  obtain ⟨exactRows,cols⟩ := p.palette_counts cap even
  have jcap (s : S) : (shoreGraph G).degree s ≤ D := by
    have := splitDegree G s
    have := cap (.inl s)
    omega
  obtain ⟨f,realizes⟩ := finish (shoreGraph G) D p.palette (by omega) large gap jcap budget
    (fun s => (exactRows s).1) cols two
  exact ⟨p,⟨ListEdgeColoring.ofLineGraph f (fun x y h =>
    (realizes x _).mpr ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,rfl⟩)⟩⟩

/-- The two fixed-gap conclusions of Lemma 5.3 hold simultaneously, giving
a total coloring of the original graph. -/
theorem even_core_total_of_gaps (γ margin : ℝ) (positive : 0 < γ) (small : γ < 1)
    (positive' : 0 < margin) (small' : margin < 1) :
    ∃ D₀ : ℕ, ∀ {S U : Type*} [Fintype S] [Fintype U], ∀ D ≥ D₀, ∀ (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ D) → Fintype.card S + Fintype.card U + 1 ≤ 2*D →
      D+1 ≤ Fintype.card S → Even (Fintype.card S) → Conformable (shoreGraph G) D →
      Fintype.card S + deficiency (shoreGraph G) D ≤ 2*(D+1) →
      deficiency (shoreGraph G) D + 2 ≤ D → Fintype.card (CrossingAt G)+2 ≤ D →
      (Fintype.card S + deficiency (shoreGraph G) D = 2*(D+1) →
        D+1 ≤ 2*deficiency (shoreGraph G) D → ∀ u,
        (univ.filter (fun e : CoreBoundaryEdge G D => boundaryOuter e = some u)).card ≠
          Fintype.card (CoreBoundaryEdge G D)) →
      (Even D → ∀ a b : Fin (D+1), a ≠ b → ¬ Occurs (subdividedClique a b) (shoreGraph G)) →
      (Fintype.card S:ℝ) ≤ (2-γ)*D → (Fintype.card U:ℝ) ≤ (1-margin)*D →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨N,inner⟩ := even_core_inner_of_gap γ positive small
  obtain ⟨N',outer⟩ := uniform_even_core_exterior_of_gap margin positive' small'
  refine ⟨max N N',?_⟩
  intro S U _ _ D big G _ cap order large even conf room budget cut noStar excluded gap extGap
  obtain ⟨p,⟨f⟩⟩ := inner D (by omega) G cap order large even conf room budget cut noStar excluded gap
  obtain ⟨g⟩ := outer D (by omega) G p cap cut extGap
  exact p.complete f g

end Conformability
