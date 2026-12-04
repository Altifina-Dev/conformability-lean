import Conformability.BipartiteAuxiliary
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Incidence identities for the actual auxiliary graph and the remaining bipartite graph. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical
open private leafFiber from Conformability.BipartiteAuxiliary

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Only crossing edges whose two ends are ordinary remain outside the auxiliary graph. -/
def remaining (A U : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ U ∧ y ∉ U ∧ ¬(x ∈ A ↔ y ∈ A)
  symm := by
    constructor
    rintro x y ⟨xy, hx, hy, opp⟩
    exact ⟨xy.symm, hy, hx, fun eq => opp eq.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x h.1⟩

private def ordinaryNeighbors (A U : Finset V) (D : ℕ) (u : V) (h : u ∉ U) :
    (graph G A U D).neighborSet (.inl u) ≃ {v : V // keep G A U u v} ⊕ Fin (D - G.degree u) where
  toFun := by
    rintro ⟨x | z | p, hx⟩
    · exact .inl ⟨x,hx⟩
    · exact (h hx).elim
    · exact .inr (leafFiber G D u ⟨p,hx⟩)
  invFun := by
    rintro (⟨x, hx⟩ | k)
    · exact ⟨.inl x,hx⟩
    · exact ⟨.inr (.inr ⟨u,k⟩),rfl⟩
  left_inv := by
    rintro ⟨x | z | ⟨v,k⟩, hx⟩
    · rfl
    · exact (h hx).elim
    · change v = u at hx
      subst v
      rfl
  right_inv := by rintro (⟨x,hx⟩ | k) <;> rfl

private noncomputable def splitNeighbors (A U : Finset V) (u : V) :
    G.neighborSet u ≃ {v : V // keep G A U u v} ⊕ (remaining G A U).neighborSet u where
  toFun p := if hc : keep G A U u p.val then .inl ⟨p.val,hc⟩ else
    .inr ⟨p.val, p.property, by
      have adj : G.Adj u p.val := p.property
      unfold keep at hc
      tauto⟩
  invFun := fun v => v.elim (fun x => ⟨x.val,x.property.1⟩) (fun x => ⟨x.val,x.property.1⟩)
  left_inv := by
    rintro ⟨x,h⟩
    by_cases keep' : keep G A U u x <;> simp [keep']
  right_inv := by
    rintro (⟨x,hx⟩ | ⟨x,hx⟩)
    · simp [hx]
    · have hnot : ¬keep G A U u x := by
        change G.Adj u x ∧ u ∉ U ∧ x ∉ U ∧ ¬(u ∈ A ↔ x ∈ A) at hx
        unfold keep
        tauto
      simp [hnot]

/-- At an ordinary vertex the auxiliary and remaining degrees add to the ambient maximum. -/
theorem ordinary_degree_add_remaining (A U : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (u : V) (hu : u ∉ U) :
    (graph G A U D).degree (.inl u) + (remaining G A U).degree u = D := by
  have eq := Fintype.card_congr (ordinaryNeighbors G A U D u hu)
  have split := Fintype.card_congr (splitNeighbors G A U u)
  rw [Fintype.card_sum, Fintype.card_fin, (graph G A U D).card_neighborSet_eq_degree] at eq
  rw [Fintype.card_sum, G.card_neighborSet_eq_degree, (remaining G A U).card_neighborSet_eq_degree] at split
  have := cap u
  omega

theorem sum_edge_weights (w : V → ℤ) :
    (∑ e ∈ G.edgeFinset, ExceptionalEdges.signedEdge w e) = ∑ v, (G.degree v : ℤ)*w v := by
  have row (e : Sym2 V) (he : e ∈ G.edgeFinset) :
      ExceptionalEdges.signedEdge w e = ∑ v, if v ∈ e then w v else 0 := by
    obtain ⟨⟨a,b⟩, rfl⟩ := Sym2.mk_surjective e
    have hab := (G.mem_edgeFinset.mp he).ne
    change ExceptionalEdges.signedEdge w s(a,b) = ∑ v, if v ∈ s(a,b) then w v else 0
    rw [← sum_filter]
    have eq : (univ.filter fun v : V => v ∈ s(a,b)) = {a,b} := by
      ext v
      simp [Sym2.mem_iff]
    rw [eq]
    simp [ExceptionalEdges.signedEdge, hab]
  rw [sum_congr rfl row, sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← sum_filter, ← G.incidenceFinset_eq_filter, sum_const, G.card_incidenceFinset_eq_degree]
  simp

end Conformability.BipartiteAuxiliary
