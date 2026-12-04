import Conformability.SparsePreparationParameters
import Conformability.PhysicalSparseBoundary
import Conformability.WholeExteriorCompletion

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

/-- Apply the small-exterior construction directly to an original shore
with fewer than D units of deficiency. Both the high vertices and all
boundary and vertex colors are chosen from the graph. The last map puts
any completion of the surviving lists back on the full original host. -/
theorem small_sparse_preparation {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D k : ℕ) (cap : ∀ v, G.degree v ≤ D) (scale : 8 ≤ k)
    (large : D+1 ≤ Fintype.card S) (order : Fintype.card S ≤ 2*D)
    (margin : 40*(2*(D+1)-Fintype.card S + Fintype.card X+k+8) ≤ D/k)
    (budget : deficiency (shoreGraph G) D < D)
    (bound : boundaryParityTarget D (Fintype.card S) ≤ deficiency (shoreGraph G) D)
    (left : ∀ v : S, 2*(D-(shoreGraph G).degree v) ≤ min D
      (deficiency (shoreGraph G) D+boundaryParityTarget D (Fintype.card S)))
    (right : ∀ v : X, 2*(crossingAtOuter G v).card ≤ min D
      (deficiency (shoreGraph G) D+boundaryParityTarget D (Fintype.card S))) :
    ∃ (A : Finset S) (P : ↥Aᶜ → Finset (Fin (D+1)))
      (vcol : (afterStars (shoreGraph G) A).Coloring (Fin (D+1))),
      (∀ v, v ∈ A ↔ D/k < D-(shoreGraph G).degree v) ∧ A.card ≤ k ∧
      (∀ v, vcol v ∉ P v) ∧ (∀ v, (P v).card = (afterStars (shoreGraph G) A).degree v) ∧
      (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)) ∧
      (∀ v, D+1-(P v).card ≤ 1+D/k+A.card) ∧
      (∀ i, (univ.filter (fun v => i ∉ P v)).card ≤ 4+A.card) ∧
      (ListEdgeColoring (afterStars (shoreGraph G) A) P → Nonempty (TotalColoring G (D+1))) := by
  classical
  let J := shoreGraph G
  let A := univ.filter (fun v : S => D/k < D-J.degree v)
  have sizeA : A.card ≤ k := core_high_budget J D k (by omega) budget
  have high (v : S) : v ∈ A ↔ D/k < D-J.degree v := by simp [A]
  have bounded (s : S) : J.degree s ≤ D := by
    change (shoreGraph G).degree s ≤ D
    have := splitDegree G s
    have := cap (.inl s)
    omega
  have ratio : 8*(D/k) ≤ D := (Nat.mul_le_mul_right (D/k) scale).trans (Nat.mul_div_le D k)
  obtain ⟨I,O,single,odd,par,compatible⟩ := physical_boundary_labels J D bounded large order
  obtain ⟨p⟩ := physical_sparse_boundary G D A univ O cap (by omega) budget
    (by rw [card_univ]; omega) (by rwa [odd]) par
    (by rw [odd]; exact left) (by rw [odd]; exact right)
  have ideg (v : S) : D-J.degree v ≤ D/2 := by
    have h := (left v).trans (min_le_left ..)
    change 2*(D-J.degree v) ≤ D at h
    omega
  have odeg (v : X) : (crossingAtOuter G v).card ≤ D/2 := by
    have := (right v).trans (min_le_left ..)
    omega
  obtain ⟨P,c,om,r,e,rm,cm,glue⟩ := p.small_exterior_residual I (Fintype.card S-(D+1)) (D/2)
    (D/k) cap (by omega) single ideg odeg
    (fun v hv => by
      have h := (high v).mp hv
      change D/k < D-(shoreGraph G).degree v at h
      omega)
    (fun v hv => le_of_not_gt (fun h => hv ((high v).mpr h)))
    (by omega) (by omega) (by omega) (by omega) compatible
  exact ⟨A,P,c,high,sizeA,om,r,e,rm,cm,glue⟩

end Conformability
