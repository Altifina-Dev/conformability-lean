import Conformability.LabelDemandShore
import Conformability.PreparedSignedDemands

/-! Ordinary vertex labels directly from the signed-demand and color-class bounds. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- From a signed multiplicity of constant sign and spread two, produce vertex
labels on an embedded shore with exact multiplicities and no incident edge conflict. -/
theorem label_signed_shore (K : SimpleGraph V) [DecidableRel K.Adj]
    (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ} (f : J.lineGraph.Coloring (Fin r))
    (inc : V ↪ W) (m : Fin r → ℤ) (k d e h : ℕ) (size : 0 < r)
    (nonneg : ∀ i, 0 ≤ m i) (total : (∑ i, m i) = Fintype.card V)
    (spread : ∀ i j, m i ≤ m j+2) (two : 2 ≤ k) (mean : Fintype.card V ≤ r*(k-2))
    (degree : ∀ v, K.degree v ≤ d) (incidence : ∀ v, J.degree (inc v) ≤ h)
    (classes : ∀ i, r*(colorClass f i).card ≤ r*e)
    (room : h*k + 2*e + 2*d*k < Fintype.card V) :
    ∃ c : K.Coloring (Fin r), (∀ i, ((univ.filter (fun v => c v = i)).card:ℤ) = m i) ∧
      ∀ v, c v ∈ missingColors J f (inc v) := by
  let mult (i : Fin r) := (m i).toNat
  have eq (i : Fin r) : (mult i : ℤ) = m i := Int.toNat_of_nonneg (nonneg i)
  have sumEq : (∑ i, mult i) = Fintype.card V := by
    exact_mod_cast (show (∑ i, (mult i : ℤ)) = Fintype.card V by simpa only [eq] using total)
  have spr (i j : Fin r) : mult i ≤ mult j+2 := by
    have := spread i j
    rw [← eq i, ← eq j] at this
    exact_mod_cast this
  have bound := magnitude_bound mult (Fintype.card V) k size sumEq spr mean two
  obtain ⟨c,counts,valid⟩ := label_shore K J f inc mult k d e h sumEq bound degree incidence
    (fun i => Nat.le_of_mul_le_mul_left (classes i) size) room
  exact ⟨c,fun i => (congrArg (fun n : ℕ => (n:ℤ)) (counts i)).trans (eq i),valid⟩

end Conformability.SignedRequests
