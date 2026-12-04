import Conformability.ForbiddenLabels
import Conformability.SignedRequests

/-! Assigning ordinary vertex colors of prescribed multiplicity away from edge colors in §6. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V W : Type*} [Fintype V] [Fintype W]

/-- Label one shore with the prescribed multiplicities. At an embedded position
at most its auxiliary degree colors are forbidden. A fixed color excludes at
most twice its edge-class size positions. -/
theorem label_shore (K : SimpleGraph V) [DecidableRel K.Adj]
    (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ} (f : J.lineGraph.Coloring (Fin r))
    (inc : V ↪ W) (m : Fin r → ℕ) (k d e h : ℕ)
    (total : ∑ i, m i = Fintype.card V) (mult : ∀ i, m i ≤ k)
    (degree : ∀ v, K.degree v ≤ d) (incidence : ∀ v, J.degree (inc v) ≤ h)
    (classes : ∀ i, (colorClass f i).card ≤ e)
    (room : h*k + 2*e + 2*d*k < Fintype.card V) :
    ∃ c : K.Coloring (Fin r), (∀ i, (univ.filter (fun v => c v = i)).card = m i) ∧
      ∀ v, c v ∈ missingColors J f (inc v) := by
  let B (v : V) := (missingColors J f (inc v))ᶜ
  have row (v : V) : (∑ i ∈ B v, m i) ≤ h*k := by
    have dBound : J.degree (inc v) ≤ r := by
      simpa only [card_incidenceSet_eq_degree,Fintype.card_fin] using
        Fintype.card_le_of_injective _ (incidentColor_injective J f (inc v))
    have cardB : (B v).card ≤ h := by
      dsimp only [B]
      rw [card_compl,Fintype.card_fin,card_missingColors]
      have := incidence v
      omega
    calc
      _ ≤ ∑ _i ∈ B v, k := sum_le_sum (fun i _ => mult i)
      _ = (B v).card*k := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ cardB
  have col (i : Fin r) : (univ.filter (fun v => i ∈ B v)).card ≤ 2*e := by
    have eq : univ.filter (fun v => i ∈ B v) = univ.filter (fun v => inc v ∈ endpoints f i) := by
      ext v
      simp [B,mem_endpoints]
    rw [eq]
    exact (covered_le_twice_class f inc univ i).trans (Nat.mul_le_mul_left 2 (classes i))
  obtain ⟨c,counts,avoid⟩ := lemma_3_2 K B m k (h*k) (2*e) d total mult row
    (fun i _ => col i) degree room
  exact ⟨c,counts,fun v => by simpa [B] using avoid v⟩

/-- A common weak sign, a known total and spread two give the multiplicity
bound used by the vertex-color assignment, expressed without real division. -/
theorem magnitude_bound {r : ℕ} (m : Fin r → ℕ) (n k : ℕ) (size : 0 < r)
    (total : ∑ i, m i = n) (spread : ∀ i j, m i ≤ m j+2)
    (mean : n ≤ r*(k-2)) (two : 2 ≤ k) (i : Fin r) : m i ≤ k := by
  have lower := sum_le_sum (s := (univ : Finset (Fin r))) (g := m)
    (fun j _ => (show m i-2 ≤ m j by have := spread i j; omega))
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id,total] at lower
  have div := Nat.le_of_mul_le_mul_left (lower.trans mean) size
  omega

end Conformability.SignedRequests
