import Conformability.MaximumCutDeficits

/-! The edge count of the actual auxiliary graph used to bound every balanced color class. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every internal or private edge has an original end. Its degree in the retained
graph is at most the original crossing deficit. -/
theorem internal_private_count (A : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D) :
    (graph G A ∅ D).edgeFinset.card ≤ ∑ v : V, (D-(crossNeighbors G A v).card) := by
  let J := graph G A ∅ D
  have all : J.edgeFinset ⊆ univ.biUnion (fun v : V => J.incidenceFinset (.inl v)) := by
    intro e he
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
    have adj := J.mem_edgeFinset.mp he
    apply mem_biUnion.mpr
    rcases a with x|s <;> rcases b with y|t
    · exact ⟨x,mem_univ _,J.mem_incidenceFinset.mpr ⟨adj,Sym2.mem_iff.mpr (Or.inl rfl)⟩⟩
    · exact ⟨x,mem_univ _,J.mem_incidenceFinset.mpr ⟨adj,Sym2.mem_iff.mpr (Or.inl rfl)⟩⟩
    · exact ⟨y,mem_univ _,J.mem_incidenceFinset.mpr ⟨adj,Sym2.mem_iff.mpr (Or.inr rfl)⟩⟩
    · rcases s with z|p <;> rcases t with w|q <;> exact False.elim adj
  apply (card_le_card all).trans (card_biUnion_le.trans ?_)
  apply sum_le_sum
  intro u _
  rw [card_incidenceFinset_eq_degree]
  simpa [J] using ordinary_degree_le G A ∅ D cap (u := u) (notMem_empty _)

/-- Edges introduced beyond the internal and private graph touch an exceptional
center, so at most `|U|(D+1)` further edges are present. -/
theorem edge_budget (A U : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D) :
    (graph G A U D).edgeFinset.card ≤
      (∑ v : V, (D-(crossNeighbors G A v).card)) + U.card*(D+1) := by
  let J := graph G A U D
  let J₀ := graph G A ∅ D
  let C := exceptional G U D
  have all : J.edgeFinset ⊆ J₀.edgeFinset ∪ C.biUnion (fun v => J.incidenceFinset v) := by
    intro e he
    by_cases touch : ∃ v ∈ C, v ∈ e
    · obtain ⟨v,hv,inc⟩ := touch
      exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,J.mem_incidenceFinset.mpr ⟨J.mem_edgeFinset.mp he,inc⟩⟩)
    · apply mem_union_left
      obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
      have adj := J.mem_edgeFinset.mp he
      apply J₀.mem_edgeFinset.mpr
      have left : a ∉ C := fun ha => touch ⟨a,ha,Sym2.mem_iff.mpr (Or.inl rfl)⟩
      have right : b ∉ C := fun hb => touch ⟨b,hb,Sym2.mem_iff.mpr (Or.inr rfl)⟩
      rcases a with x|z|p <;> rcases b with y|w|q <;> try exact adj
      · change keep G A U x y at adj
        change keep G A ∅ x y
        have nx : x ∉ U := fun h => left (mem_map.mpr ⟨x,h,rfl⟩)
        have ny : y ∉ U := fun h => right (mem_map.mpr ⟨y,h,rfl⟩)
        simp only [keep,notMem_empty,false_or]
        exact ⟨adj.1,by rcases adj.2 with h|h|h <;> tauto⟩
      · exact (left (mem_map.mpr ⟨x,adj,rfl⟩)).elim
      · exact (right (mem_map.mpr ⟨y,adj,rfl⟩)).elim
  have centers : (C.biUnion (fun v => J.incidenceFinset v)).card ≤ U.card*(D+1) := by
    apply card_biUnion_le.trans
    have each (v : Vertex G D) (hv : v ∈ C) : (J.incidenceFinset v).card = D+1 :=
      (J.card_incidenceFinset_eq_degree v).trans (exceptional_degree G A U D cap v hv)
    rw [sum_congr rfl each]
    simp [C]
  exact ((card_le_card all).trans (card_union_le _ _)).trans
    (Nat.add_le_add (internal_private_count G A D cap) centers)

end Conformability.BipartiteAuxiliary
