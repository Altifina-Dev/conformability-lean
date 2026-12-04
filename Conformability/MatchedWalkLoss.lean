import Conformability.MatchedResidual
import Conformability.SurvivingCoreWalks

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {W : C → Finset V}
    {S : Finset C} {M : C → G.Subgraph}

/-- The union of the selected matching edges, on the full vertex type. -/
def matchingUnion (S : Finset C) (M : C → G.Subgraph) : SimpleGraph V where
  Adj u v := ∃ i ∈ S, (M i).Adj u v
  symm := ⟨fun _ _ ⟨i,hi,h⟩ => ⟨i,hi,h.symm⟩⟩
  loopless := ⟨fun _ ⟨_,_,h⟩ => h.ne rfl⟩

omit [Fintype V] in
theorem matchingUnion_edges : (matchingUnion S M).edgeSet = matchedEdges S M := by
  ext e
  induction e using Sym2.inductionOn
  rfl

theorem matchingUnion_degree (matchings : DisjointRequestMatchings G W S M) :
    (matchingUnion S M).maxDegree ≤ S.card := by
  classical
  apply SimpleGraph.maxDegree_le_of_forall_degree_le
  intro v
  have eq : (matchingUnion S M).neighborFinset v = univ.filter (fun u => s(v,u) ∈ matchedEdges S M) := by
    ext u
    rw [mem_neighborFinset]
    simp [matchingUnion,matchedEdges,Subgraph.mem_edgeSet]
  rw [← card_neighborFinset_eq_degree,eq]
  exact matched_neighbors_le matchings v

theorem walk_count_of_graph_eq {X : Type*} [Fintype X] [DecidableEq X] (A B : SimpleGraph X)
    [dA : DecidableRel A.Adj] [dB : DecidableRel B.Adj] (ab : A = B) (ℓ : ℕ) (x y : X) :
    (A.finsetWalkLength ℓ x y).card = (B.finsetWalkLength ℓ x y).card := by
  subst B
  have eq : dA = dB := Subsingleton.elim _ _
  cases eq
  rfl

/-- After deleting U and all chosen matching edges, each pair of remaining
vertices loses at most the displayed number of walks. -/
theorem matched_walk_loss [DecidableEq V] [DecidableRel G.Adj]
    (matchings : DisjointRequestMatchings G W S M) (U : Finset V) {ℓ : ℕ} (len : 3 ≤ ℓ)
    (u v : ↥Uᶜ) : (G.finsetWalkLength ℓ u.val v.val).card ≤
      (((G.deleteEdges (matchedEdges S M)).induce (Uᶜ : Finset V)).finsetWalkLength ℓ u v).card +
      ((ℓ-1)*U.card+ℓ*S.card)*Fintype.card V^(ℓ-2) := by
  classical
  have count := surviving_core_walks G (matchingUnion S M) U len u v
  have h := matchingUnion_degree matchings
  have mono := Nat.mul_le_mul_right (Fintype.card V^(ℓ-2))
    (Nat.add_le_add_left (Nat.mul_le_mul_left ℓ h) ((ℓ-1)*U.card))
  have st := matchingUnion_edges (S := S) (M := M)
  have eqG := congrArg (fun E : Set (Sym2 V) => (G.deleteEdges E).induce (Uᶜ : Finset V)) st
  apply count.trans
  apply Nat.add_le_add _ mono
  exact (walk_count_of_graph_eq _ _ eqG ℓ u v).le

end Conformability
