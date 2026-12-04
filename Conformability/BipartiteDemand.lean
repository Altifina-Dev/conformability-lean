import Conformability.BipartiteIncidences
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The total signed edge weight of the actual auxiliary graph, before allocation. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem sum_original_sign (A U : Finset V) (D : ℕ) :
    ∑ v : V, sign G A U D (.inl v) = ((A \ U).card : ℤ) - (Aᶜ \ U).card := by
  have eq (v : V) : sign G A U D (.inl v) =
      (if v ∈ A \ U then (1 : ℤ) else 0) - (if v ∈ Aᶜ \ U then 1 else 0) := by
    by_cases h : v ∈ U <;> by_cases a : v ∈ A <;> simp [sign, h, a]
  simp_rw [eq]
  have count (S : Finset V) : (∑ v, if v ∈ S then (1 : ℤ) else 0) = S.card := by
    rw [← sum_filter]
    simp
  rw [sum_sub_distrib, count, count]

private theorem remaining_weight_zero (A U : Finset V) (D : ℕ) :
    ∑ v, ((remaining G A U).degree v : ℤ) * sign G A U D (.inl v) = 0 := by
  rw [← sum_edge_weights]
  apply sum_eq_zero
  intro e he
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
  have adj := (remaining G A U).mem_edgeFinset.mp he
  change G.Adj a b ∧ a ∉ U ∧ b ∉ U ∧ ¬(a ∈ A ↔ b ∈ A) at adj
  change ExceptionalEdges.signedEdge (fun v => sign G A U D (.inl v)) s(a,b) = 0
  by_cases ha : a ∈ A <;> by_cases hb : b ∈ A <;> simp_all [sign, ExceptionalEdges.signedEdge]

/-- Every uncolored crossing edge has one ordinary endpoint on each shore.
The signed weights of all edges of `J` therefore sum to `D (|A₀|-|B₀|)`. -/
theorem total_edge_weight (A U : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D) :
    (∑ e ∈ (graph G A U D).edgeFinset, ExceptionalEdges.signedEdge (sign G A U D) e) =
      D * (((A \ U).card : ℤ) - (Aᶜ \ U).card) := by
  rw [sum_edge_weights]
  have every (u : V) : ((graph G A U D).degree (.inl u) : ℤ)*sign G A U D (.inl u) +
      ((remaining G A U).degree u : ℤ)*sign G A U D (.inl u) = D*sign G A U D (.inl u) := by
    by_cases hu : u ∈ U
    · simp [sign, hu]
    · rw [← add_mul]
      have h := ordinary_degree_add_remaining G A U D cap u hu
      exact congrArg (fun n : ℤ => n*sign G A U D (.inl u))
        (by exact_mod_cast h)
  have eq := sum_congr (s₁ := (univ : Finset V)) rfl (fun u _ => every u)
  rw [sum_add_distrib, remaining_weight_zero, add_zero, ← mul_sum, sum_original_sign] at eq
  rw [Fintype.sum_sum_type]
  have noAux : ∑ v : Unit ⊕ Leaf G D, ((graph G A U D).degree (.inr v) : ℤ)*
      sign G A U D (.inr v) = 0 := by simp [sign]
  rw [noAux, add_zero]
  exact eq

end Conformability.BipartiteAuxiliary
