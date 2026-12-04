import Conformability.BipartiteIncidences

/-! Degree bounds on both sides of any edge allocation in §6, Step 4. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def crossNeighbors (A : Finset V) (x : V) : Finset V :=
  (G.neighborFinset x).filter fun y => ¬(x ∈ A ↔ y ∈ A)

theorem ordinary_degree_le (A U : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D)
    {u : V} (hu : u ∉ U) :
    (graph G A U D).degree (.inl u) ≤ D - (crossNeighbors G A u).card + U.card := by
  have eq : (remaining G A U).neighborFinset u = crossNeighbors G A u \ U := by
    ext v
    simp only [mem_sdiff, crossNeighbors, mem_filter, mem_neighborFinset]
    change (G.Adj u v ∧ u ∉ U ∧ v ∉ U ∧ ¬(u ∈ A ↔ v ∈ A)) ↔ _
    tauto
  have rem := (remaining G A U).card_neighborFinset_eq_degree u
  rw [eq, card_sdiff] at rem
  have capU : (U ∩ crossNeighbors G A u).card ≤ U.card := card_le_card inter_subset_left
  have cross := (card_le_card (filter_subset (fun v => ¬(u ∈ A ↔ v ∈ A)) (G.neighborFinset u))).trans
    (G.card_neighborFinset_eq_degree u).le
  change (crossNeighbors G A u).card ≤ G.degree u at cross
  have := ordinary_degree_add_remaining G A U D cap u hu
  have := cap u
  omega

theorem auxiliary_degree_bound (A U : Finset V) (D t : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (small : ∀ u ∉ U, D - (crossNeighbors G A u).card ≤ t) (positive : 0 < t + U.card)
    {v : Vertex G D} (outside : v ∉ exceptional G U D) :
    (graph G A U D).degree v ≤ t + U.card := by
  obtain u | z | p := v
  · have hu : u ∉ U := fun h => outside (mem_map.mpr ⟨u,h,rfl⟩)
    exact (ordinary_degree_le G A U D cap hu).trans (Nat.add_le_add_right (small u hu) _)
  · have eq : (graph G A U D).neighborFinset (.inr (.inl z)) = exceptional G U D := by
      ext v
      rw [mem_neighborFinset]
      rcases v with x | w
      · change x ∈ U ↔ Sum.inl x ∈ U.map Function.Embedding.inl
        simp
      · change False ↔ Sum.inr w ∈ U.map Function.Embedding.inl
        simp
    have card := congrArg Finset.card eq
    rw [card_neighborFinset_eq_degree, card_map] at card
    omega
  · have eq : (graph G A U D).neighborFinset (.inr (.inr p)) = {Sum.inl p.1} := by
      ext v
      rw [mem_neighborFinset,mem_singleton]
      rcases v with x | w
      · change p.1 = x ↔ Sum.inl x = Sum.inl p.1
        simp [eq_comm]
      · change False ↔ Sum.inr w = Sum.inl p.1
        simp
    have card := congrArg Finset.card eq
    rw [card_neighborFinset_eq_degree, card_singleton] at card
    omega

end Conformability.BipartiteAuxiliary
