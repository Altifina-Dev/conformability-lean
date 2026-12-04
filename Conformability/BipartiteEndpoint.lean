import Conformability.LargeCutDichotomy
import Conformability.CutIsolates

/-! Theorem 2.6 away from the endpoint and its remaining small cut at the endpoint. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

private theorem isolate_missing {W : Type*} [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (S : Finset W) (m : ℕ) (missing : edgeCutSize H S+m=S.card*Sᶜ.card)
    (z : W) (isol : ∀ y, ¬H.Adj z y) : min S.card Sᶜ.card ≤ m := by
  have cross : crossNeighbors H S z=∅ := by
    ext y
    simp [crossNeighbors,isol]
  have eq := missing_degree H S z
  rw [cross,card_empty,Nat.add_zero] at eq
  have num := missing_edge_count H S
  have bound := card_le_card ((missingGraph H S).incidenceFinset_subset z)
  rw [card_incidenceFinset_eq_degree,eq] at bound
  split at bound <;> omega

/-- In the original order range, the only possible remainder of the
large-family argument is a D-by-(D−1) maximum cut of the original graph
missing fewer than D/100 edges. A padded isolate excludes this case. -/
theorem bipartite_core_endpoint_reduction :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), N ≤ Fintype.card V →
      (∀ v,G.degree v ≤ D) → Fintype.card V+1 ≤ 2*D →
      (∃ S : Finset V,(1-η)*(D:ℝ)^2 ≤ edgeCutSize G S) →
      (∀ C : G.ConnectedComponent, Even (Fintype.card C) →
        C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D) →
      Nonempty (TotalColoring G (D+1)) ∨ Fintype.card V+1=2*D ∧ ∃ (A : Finset V) (m : ℕ),
        (∀ S,edgeCutSize G S ≤ edgeCutSize G A) ∧ A.card=D ∧ Aᶜ.card+1=D ∧
        edgeCutSize G A+m=A.card*Aᶜ.card ∧ 100*(m+1)<D := by
  obtain ⟨η,hη,N,choose⟩ := large_cut_or_small_missing
  refine ⟨η,hη,2*N+2,?_⟩
  intro V _ _ G _ D many cap upper given conform
  by_cases eq : Fintype.card V+1=2*D
  · exact (choose G D (by omega) cap eq given conform).imp_right (And.intro eq)
  left
  let W := Fin (2*D-1-Fintype.card V)
  let H := withIsolates G W
  let _ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have full : Fintype.card (V ⊕ W)+1=2*D := by simp only [Fintype.card_sum,W,Fintype.card_fin]; omega
  have retained : ∃ S : Finset (V ⊕ W),(1-η)*(D:ℝ)^2 ≤ edgeCutSize H S := by
    obtain ⟨S,hs⟩ := given
    exact ⟨S.map Function.Embedding.inl,(cut_with_isolates (W := W) G S).symm ▸ hs⟩
  rcases choose H D (by omega) (degree_bound_with_isolates G D cap) full retained
      (even_regular_with_isolates G D (by omega) conform) with done|⟨A,m,_,leftSize,rightSize,miss,small⟩
  · obtain ⟨col⟩ := done
    exact col.of_occurs ⟨Function.Embedding.inl,fun {_ _} a => a⟩
  · let w : W := ⟨0,by omega⟩
    have isolated (x : V ⊕ W) : ¬ H.Adj (Sum.inr w) x := by cases x <;> exact id
    have mo := isolate_missing H A m miss (.inr w) isolated
    omega

/-- The complete non-endpoint range of Theorem 2.6. -/
theorem bipartite_core_below_endpoint :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], let D := G.maxDegree
      n+1<2*D → (∃ S : Finset (Fin n),(1-η)*(D:ℝ)^2 ≤ edgeCutSize G S) →
      (∀ C : G.ConnectedComponent, Even (Fintype.card C) →
        C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η,pos,N,reduce⟩ := bipartite_core_endpoint_reduction
  refine ⟨η,pos,N,?_⟩
  intro n many G _ D order given conform
  obtain done|⟨eq,_⟩ := reduce G D (by simpa using many) G.degree_le_maxDegree (by simpa using order.le) given conform
  · exact done
  · rw [Fintype.card_fin] at eq
    omega

end Conformability.BipartiteAuxiliary
