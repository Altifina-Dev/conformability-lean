import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Overfull.ExpansionWalks
import Overfull.Walks

/-! Walk estimates of Lemma 2.7 in the 3 December manuscript. -/

open Finset SimpleGraph

namespace Conformability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem count_two_walks (x y : V) :
    (G.finsetWalkLength 2 x y).card = (G.neighborFinset x ∩ G.neighborFinset y).card := by
  have hset : (G.commonNeighbors x y).toFinset = G.neighborFinset x ∩ G.neighborFinset y := by
    ext z
    rw [Set.mem_toFinset]
    simp [SimpleGraph.commonNeighbors]
  rw [← hset, Set.toFinset_card, ← G.card_set_walk_length_eq]
  exact Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors x y)

/-- Expose the first edge, then choose a common neighbor inside a set of size at most `m`. -/
private theorem count_three_walks_of_union_bound (u v : V) (m : ℕ)
    (hunion : ∀ w ∈ G.neighborFinset u,
      (G.neighborFinset w ∪ G.neighborFinset v).card ≤ m) :
    G.minDegree * (2 * G.minDegree - m) ≤ (G.finsetWalkLength 3 u v).card := by
  have hinter (w : V) (hw : w ∈ G.neighborFinset u) :
      2 * G.minDegree - m ≤ (G.finsetWalkLength 2 w v).card := by
    rw [count_two_walks]
    have h := card_union_add_card_inter (G.neighborFinset w) (G.neighborFinset v)
    rw [G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at h
    have := hunion w hw
    have := G.minDegree_le_degree w
    have := G.minDegree_le_degree v
    omega
  calc
    _ ≤ G.degree u * (2 * G.minDegree - m) := Nat.mul_le_mul_right _ (G.minDegree_le_degree u)
    _ = ∑ _w ∈ G.neighborFinset u, (2 * G.minDegree - m) := by
      simp [G.card_neighborFinset_eq_degree]
    _ ≤ ∑ w ∈ G.neighborFinset u, (G.finsetWalkLength 2 w v).card := sum_le_sum hinter
    _ = _ := (Overfull.Expansion.walk_count_rec G 2 u v).symm

/-- Lemma 2.7(1), ordinary graph. Natural subtraction also gives the zero bound
when the minimum degree is at most half the order. -/
theorem three_walks_lower_bound (u v : V) :
    G.minDegree * (2 * G.minDegree - Fintype.card V) ≤ (G.finsetWalkLength 3 u v).card :=
  count_three_walks_of_union_bound G u v _ fun _ _ => card_le_univ _

/-- Lemma 2.7(1), across the shores of a bipartite graph. -/
theorem bipartite_three_walks_lower_bound (A B : Finset V)
    (hb : G.IsBipartiteWith (A : Set V) (B : Set V)) {u v : V} (hu : u ∈ A) (hv : v ∈ B) :
    G.minDegree * (2 * G.minDegree - max A.card B.card) ≤ (G.finsetWalkLength 3 u v).card := by
  apply count_three_walks_of_union_bound
  intro w hw
  have hwB := hb.mem_of_mem_adj hu ((G.mem_neighborFinset u w).mp hw)
  apply le_trans (card_le_card (t := A) (union_subset ?_ ?_)) (le_max_left _ _)
  · intro z hz
    exact hb.mem_of_mem_adj' hwB ((G.mem_neighborFinset w z).mp hz).symm
  · intro z hz
    exact hb.mem_of_mem_adj' hv ((G.mem_neighborFinset v z).mp hz).symm

/-- The walks lost by deleting the vertices in `U` and the edges of `D`. -/
noncomputable def walksLost (U : Finset V) (D : SimpleGraph V) (ℓ : ℕ) (u v : V) :
    Finset (G.Walk u v) := by
  classical
  exact (G.finsetWalkLength ℓ u v).filter fun p =>
    (∃ z ∈ p.support, z ∈ U) ∨ ∃ e ∈ p.edges, e ∈ D.edgeSet

private theorem mem_walksLost (U : Finset V) (D : SimpleGraph V) (ℓ : ℕ) {u v : V}
    (p : G.Walk u v) : p ∈ walksLost G U D ℓ u v ↔ p ∈ G.finsetWalkLength ℓ u v ∧
      ((∃ z ∈ p.support, z ∈ U) ∨ ∃ e ∈ p.edges, e ∈ D.edgeSet) := by
  classical
  exact mem_filter

private theorem mem_walksUsingEdge (D : SimpleGraph V) (ℓ : ℕ) {u v : V} (p : G.Walk u v) :
    p ∈ Overfull.walksUsingEdge G D ℓ u v ↔
      p ∈ G.finsetWalkLength ℓ u v ∧ ∃ e ∈ p.edges, e ∈ D.edgeSet := by
  classical
  exact mem_filter

/-- Lemma 2.7(2). The bound also holds when some edges of `D` are absent from `G`. -/
theorem walks_lost_upper_bound (U : Finset V) (D : SimpleGraph V) [DecidableRel D.Adj]
    {ℓ : ℕ} (hℓ : 3 ≤ ℓ) {u v : V} (hu : u ∉ U) (hv : v ∉ U) :
    (walksLost G U D ℓ u v).card ≤
      ((ℓ - 1) * U.card + ℓ * D.maxDegree) * Fintype.card V ^ (ℓ - 2) := by
  classical
  obtain ⟨k, rfl⟩ : ∃ k, ℓ = k + 2 := ⟨ℓ - 2, by omega⟩
  let internal := (G.finsetWalkLength (k + 2) u v).filter fun p =>
    ∃ i : Fin (k + 1), p.getVert (i.val + 1) ∈ U
  have hsub : walksLost G U D (k + 2) u v ⊆
      internal ∪ Overfull.walksUsingEdge G D (k + 2) u v := by
    intro p hp
    obtain ⟨hp, hvertex | hedge⟩ := (mem_walksLost G U D _ p).mp hp
    · obtain ⟨z, hz, hzU⟩ := hvertex
      obtain ⟨j, hj, hjlen⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      have hjU : p.getVert j ∈ U := hj.symm ▸ hzU
      have hj0 : j ≠ 0 := fun h => hu (by simpa [h] using hjU)
      have hjend : j ≠ p.length := fun h => hv (by simpa [h] using hjU)
      have hlen := SimpleGraph.mem_finsetWalkLength_iff.mp hp
      apply mem_union_left _ (mem_filter.mpr ⟨hp, ?_⟩)
      refine ⟨⟨j - 1, by omega⟩, ?_⟩
      simpa only [show j - 1 + 1 = j by omega] using hjU
    · exact mem_union_right _ ((mem_walksUsingEdge G D _ p).mpr ⟨hp, hedge⟩)
  have hdeg (z : V) : G.degree z ≤ Fintype.card V := (G.degree_lt_card_verts z).le
  calc
    _ ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ (k + 1) * U.card * Fintype.card V ^ k +
        (k + 2) * D.maxDegree * Fintype.card V ^ k :=
      add_le_add (Overfull.walkCount_meeting_internal_set_le G _ hdeg k u v U)
        (Overfull.walkCount_using_deleted_edge_le G D _ _ hdeg D.degree_le_maxDegree k u v)
    _ = _ := by simp [Nat.add_mul]

private theorem induced_walk_count_le (W : Finset V) (n : ℕ) (x y : W) :
    ((G.induce (W : Set V)).finsetWalkLength n x y).card ≤
      (G.finsetWalkLength n x.val y.val).card := by
  let e := SimpleGraph.Embedding.induce (G := G) (W : Set V)
  rw [← SimpleGraph.card_set_walk_length_eq, ← SimpleGraph.card_set_walk_length_eq]
  apply Fintype.card_le_of_injective (fun p => ⟨p.val.map e.toHom, by
    change (p.val.map e.toHom).length = n
    exact (Walk.length_map _ _).trans p.property⟩)
  intro p q hpq
  apply Subtype.ext
  exact Walk.map_injective_of_injective e.injective _ _ (congrArg Subtype.val hpq)

private theorem reverse_walk_count (n : ℕ) (u v : V) :
    (G.finsetWalkLength n u v).card = (G.finsetWalkLength n v u).card := by
  rw [← G.card_set_walk_length_eq, ← G.card_set_walk_length_eq]
  apply Fintype.card_congr
  exact {
    toFun := fun p => ⟨p.val.reverse, p.val.length_reverse.trans p.property⟩
    invFun := fun p => ⟨p.val.reverse, p.val.length_reverse.trans p.property⟩
    left_inv := fun p => Subtype.ext p.val.reverse_reverse
    right_inv := fun p => Subtype.ext p.val.reverse_reverse }

/-- Lemma 2.7(3). Extending at both ends works for every internal walk length. -/
theorem walks_extend_at_both_ends (W X : Finset V) (ℓ : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hwalk : ∀ x y : W, b ≤ (((G.induce (W : Set V)).finsetWalkLength ℓ x y).card : ℝ))
    (hdeg : ∀ x ∈ X, a ≤ ((W.filter (G.Adj x)).card : ℝ))
    {u v : V} (hu : u ∈ X) (hv : v ∈ X) :
    a ^ 2 * b ≤ ((G.finsetWalkLength (ℓ + 2) u v).card : ℝ) := by
  have hrobust (x : V) (hx : x ∈ X) : x ∈ Overfull.Expansion.robust G X W a :=
    mem_filter.mpr ⟨hx, hdeg x hx⟩
  have hhost (x : V) (hx : x ∈ W) (y : V) (hy : y ∈ W) :
      b ≤ ((G.finsetWalkLength ℓ x y).card : ℝ) := by
    apply (hwalk ⟨x, hx⟩ ⟨y, hy⟩).trans
    exact_mod_cast induced_walk_count_le G W ℓ ⟨x, hx⟩ ⟨y, hy⟩
  have htail (x : V) (hx : x ∈ W) :
      a * b ≤ ((G.finsetWalkLength (ℓ + 1) x v).card : ℝ) := by
    rw [reverse_walk_count G (ℓ + 1) x v]
    exact Overfull.Expansion.propagate G hb (hrobust v hv) (fun w hw => hhost w hw x hx)
  simpa [pow_two, mul_assoc] using
    Overfull.Expansion.propagate G (mul_nonneg ha hb) (hrobust u hu) htail

end Conformability
