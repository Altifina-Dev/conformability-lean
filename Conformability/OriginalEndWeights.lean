import Conformability.BipartiteDemand
import Conformability.AllocatedSubgraphs

/-! Conversion between the signed count of all original ends and the ordinary signed weight in §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At every feasible assignment, deleting the contributions of the exceptional
ends subtracts exactly `k` times the difference in exceptional shore sizes. -/
theorem original_ends_to_ordinary (A U : Finset V) (D k : ℕ)
    (F : Finset (Sym2 (Vertex G D))) (sub : F ⊆ (graph G A U D).edgeFinset)
    (quota : ∀ u ∈ exceptional G U D, ((graph G A U D).incidenceFinset u ∩ F).card = k) :
    (∑ e ∈ F, signedEdge (sign G A ∅ D) e) =
      (∑ e ∈ F, signedEdge (sign G A U D) e) +
      k*(((A.card : ℤ)-Aᶜ.card)-(((A \ U).card:ℤ)-(Aᶜ \ U).card)) := by
  let J := graph G A U D
  let K := part J F
  have edges : K.edgeFinset = F := by
    ext e
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
    rw [mem_edgeFinset]
    change (J.Adj a b ∧ s(a,b) ∈ F) ↔ _
    exact ⟨And.right,fun h => ⟨J.mem_edgeFinset.mp (sub h),h⟩⟩
  let t (T : Finset V) (v : V) := sign G A T D (.inl v)
  have byVertex (T : Finset V) :
      (∑ e ∈ F, signedEdge (sign G A T D) e) = ∑ v : V, (K.degree (.inl v):ℤ)*t T v := by
    rw [← edges,sum_edge_weights,Fintype.sum_sum_type]
    simp [t,sign]
  have atVertex (v : V) : (K.degree (.inl v) : ℤ)*t ∅ v = (K.degree (.inl v):ℤ)*t U v +
      k*(t ∅ v-t U v) := by
    by_cases h : v ∈ U
    · have eq : K.degree (.inl v) = k := (part_degree J F (.inl v)).trans
        (quota _ (mem_map.mpr ⟨v,h,rfl⟩))
      rw [eq]
      ring
    · simp [t,sign,h]
  have eq := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => atVertex v)
  rw [sum_add_distrib,← mul_sum,sum_sub_distrib] at eq
  have empty : (∑ v, t ∅ v) = (A.card:ℤ)-Aᶜ.card := by
    simpa [t] using sum_original_sign G A ∅ D
  have ordinary : (∑ v, t U v) = ((A \ U).card:ℤ)-(Aᶜ \ U).card := sum_original_sign G A U D
  rw [empty,ordinary] at eq
  rw [byVertex,byVertex]
  exact eq

/-- It suffices to reach the original-end target while making the center quotas.
Crossing edges have zero original signed weight, regardless of which family takes them. -/
theorem reaches_ordinary_target (A U : Finset V) (D k : ℕ)
    (F : Finset (Sym2 (Vertex G D))) (sub : F ⊆ (graph G A U D).edgeFinset)
    (quota : ∀ u ∈ exceptional G U D, ((graph G A U D).incidenceFinset u ∩ F).card = k)
    (target : ((Aᶜ \ U).card:ℤ)+k*((A.card:ℤ)-Aᶜ.card) ≤
      ∑ e ∈ F, signedEdge (sign G A ∅ D) e) :
    ((Aᶜ \ U).card:ℤ)+k*(((A \ U).card:ℤ)-(Aᶜ \ U).card) ≤
      ∑ e ∈ F, signedEdge (sign G A U D) e := by
  rw [original_ends_to_ordinary G A U D k F sub quota] at target
  simp only [mul_sub] at target ⊢
  omega

end Conformability.BipartiteAuxiliary
