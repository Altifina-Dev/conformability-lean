import Conformability.BipartiteAllocation

/-! The auxiliary graph of §6, with a private leaf for every omission and a common vertex
for the exceptional vertex colors. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Leaf (D : ℕ) := (v : V) × Fin (D - G.degree v)
abbrev Vertex (D : ℕ) := V ⊕ (Unit ⊕ Leaf G D)

/-- In the original graph retain internal edges and crossing edges incident to an exceptional vertex. -/
def keep (A U : Finset V) (x y : V) : Prop :=
  G.Adj x y ∧ (x ∈ U ∨ y ∈ U ∨ (x ∈ A ↔ y ∈ A))

def graph (A U : Finset V) (D : ℕ) : SimpleGraph (Vertex G D) where
  Adj
    | .inl x, .inl y => keep G A U x y
    | .inl x, .inr (.inl _) | .inr (.inl _), .inl x => x ∈ U
    | .inl x, .inr (.inr p) | .inr (.inr p), .inl x => p.1 = x
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (x | ⟨⟩ | p) (y | ⟨⟩ | t) <;> try exact id
    rintro ⟨xy, e⟩
    exact ⟨xy.symm, by tauto⟩
  loopless := by
    constructor
    rintro (x | ⟨⟩ | p) <;> try exact id
    exact fun h => G.loopless.irrefl x h.1

abbrev exceptional (U : Finset V) (D : ℕ) : Finset (Vertex G D) :=
  U.map Function.Embedding.inl

def sign (A U : Finset V) (D : ℕ) : Vertex G D → ℤ
  | .inl v => if v ∈ U then 0 else if v ∈ A then 1 else -1
  | .inr _ => 0

private def leafFiber (D : ℕ) (u : V) : {p : Leaf G D // p.1 = u} ≃ Fin (D - G.degree u) where
  toFun := by rintro ⟨⟨v,k⟩,rfl⟩; exact k
  invFun := fun k => ⟨⟨u,k⟩,rfl⟩
  left_inv := by rintro ⟨⟨v,k⟩,rfl⟩; rfl
  right_inv := by intro k; rfl

private def centerNeighbors (A U : Finset V) (D : ℕ) (u : V) (h : u ∈ U) :
    (graph G A U D).neighborSet (.inl u) ≃ G.neighborSet u ⊕ (Unit ⊕ Fin (D - G.degree u)) where
  toFun := by
    rintro ⟨v, hv⟩
    rcases v with x | z | p
    · exact .inl ⟨x, hv.1⟩
    · exact .inr (.inl z)
    · exact .inr (.inr (leafFiber G D u ⟨p,hv⟩))
  invFun := by
    rintro (⟨x, hx⟩ | z | k)
    · exact ⟨.inl x, hx, Or.inl h⟩
    · exact ⟨.inr (.inl z), h⟩
    · exact ⟨.inr (.inr ⟨u,k⟩),rfl⟩
  left_inv := by
    rintro ⟨x | z | ⟨v,k⟩, hx⟩
    · rfl
    · rfl
    · change v = u at hx
      subst v
      rfl
  right_inv := by rintro (⟨x,hx⟩ | z | k) <;> rfl

theorem exceptional_degree (A U : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (v : Vertex G D) (hv : v ∈ exceptional G U D) :
    (graph G A U D).degree v = D+1 := by
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
  rw [← (graph G A U D).card_neighborSet_eq_degree]
  calc
    _ = Fintype.card (G.neighborSet u ⊕ (Unit ⊕ Fin (D - G.degree u))) :=
      Fintype.card_congr (centerNeighbors G A U D u hu)
    _ = _ := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_unit, Fintype.card_fin,
        G.card_neighborSet_eq_degree]
      have := cap u
      omega

theorem sign_bounds (A U : Finset V) (D : ℕ) (v : Vertex G D) :
    -1 ≤ sign G A U D v ∧ sign G A U D v ≤ 1 := by
  rcases v with x | v
  · by_cases hu : x ∈ U <;> by_cases ha : x ∈ A <;> simp [sign, hu, ha]
  · simp [sign]

theorem exceptional_sign (A U : Finset V) (D : ℕ) (v : Vertex G D) (hv : v ∈ exceptional G U D) :
    sign G A U D v = 0 := by
  obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
  simp [sign, hu]

theorem neutral_edges (A U : Finset V) (D : ℕ) :
    ∀ v ∈ exceptional G U D, ∃ e ∈ ExceptionalEdges.free (graph G A U D) (exceptional G U D) v,
      ExceptionalEdges.signedEdge (sign G A U D) e = 0 := by
  apply ExceptionalEdges.neutral_at_centers (graph G A U D) (exceptional G U D) (sign G A U D)
    (exceptional_sign G A U D) (z := Sum.inr (Sum.inl ()))
  · simp [exceptional]
  · rfl
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := mem_map.mp hv
    exact hu

end Conformability.BipartiteAuxiliary
