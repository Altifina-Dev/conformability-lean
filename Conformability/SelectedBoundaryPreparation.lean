import Conformability.TwoPoolBoundaryPreparation
import Conformability.SmallPoolBoundaryPreparation
import Conformability.PhysicalGeneralBoundary

/-! Boundary preparation on the original two shores across all singleton-pool sizes. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

theorem selected_boundary_preparation (γ : ℝ) (pos : 0 < γ) (small : γ ≤ 1/4) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {S X : Type*} [Fintype S] [Fintype X] [Nonempty S],
      ∀ D ≥ N, ∀ (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj],
      let m := Fintype.card S-(D+1)
      let E := deficiency (shoreGraph G) D
      let p := boundaryParityTarget D (Fintype.card S)
      (∀ v, G.degree v ≤ D) → D+4 ≤ Fintype.card S → Fintype.card S+Fintype.card X+1 ≤ 2*D →
      γ/10000*D ≤ m → (Fintype.card X:ℝ) ≤ (1-γ/10000)*(D+1:ℕ) →
      (E:ℝ) ≤ η*(D:ℝ)^2 → p < E →
      (∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (E+p)) →
      (∀ x, 2*(crossingAtOuter G x).card ≤ min D (E+p)) →
      ∃ (A : Finset S) (t : ℕ) (L : ↥Aᶜ → Finset (Fin (D+1))),
        (A.card:ℝ) ≤ γ*D/100 ∧ 2*(t+A.card) ≤ D ∧ (∀ s ∉ A, D-(shoreGraph G).degree s ≤ t) ∧
        (∀ v, (L v).card=(afterStars (shoreGraph G) A).degree v) ∧
        (∀ i, Even ((univ.filter (fun v => i ∈ L v)).card)) ∧
        (∀ v, ((D+1-(L v).card:ℕ):ℝ) ≤ γ*D/100) ∧
        (∀ i, ((univ.filter (fun v => i ∉ L v)).card:ℝ) ≤ γ*D/100) ∧
        (ListEdgeColoring (afterStars (shoreGraph G) A) L → Nonempty (TotalColoring G (D+1))) := by
  let δ := γ/10000
  have ds : δ ≤ 1/4 := by dsimp [δ]; linarith
  obtain ⟨η,hη,N,f⟩ := two_pool_boundary_preparation δ (by dsimp [δ]; positivity) ds
  obtain ⟨ξ,hξ,M,g⟩ := small_pool_boundary_preparation_of_physical γ pos small
  refine ⟨min η ξ,lt_min hη hξ,max N M,?_⟩
  intro S X _ _ _ D big G _ m E p cap large order inside ext budget high left right
  classical
  by_cases thin : (D:ℝ)+1-m ≤ γ*D/10000
  · apply g D (by omega) G cap (by omega) order thin
      (budget.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))) high left right
    intro A O count parity tiny sparse
    have e2 : 2 ≤ E+O.card := by omega
    have maxO : O.card ≤ D := by
      rw [count]
      unfold boundaryParityTarget
      split <;> omega
    exact physical_general_boundary G D A univ O cap e2 (by simpa only [count] using left)
      (by simpa only [count] using right) (by omega) parity maxO (by simpa using tiny) sparse
  · have ss : δ*D ≤ (D:ℝ)+1-m := by dsimp [δ]; linarith
    obtain ⟨A,t,L,az,room,lo,rows,even,rm,cm,glue⟩ := f D (by omega) G cap (by omega) (by omega) inside ss ext
      (budget.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))) high left right
    have le : δ*D/100 ≤ γ*D/100 := by
      dsimp [δ]
      nlinarith [mul_nonneg pos.le (Nat.cast_nonneg D)]
    exact ⟨A,t,L,az.trans le,room,lo,rows,even,fun v => (rm v).trans le,fun i => (cm i).trans le,glue⟩

end Conformability
