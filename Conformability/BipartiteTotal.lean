import Conformability.MainNecessity
import Overfull.Bipartite

/-! The bipartite case at the endpoint of the conjecture. One shore is too
small for a vertex in the other shore to see every edge color. -/

namespace Conformability

open SimpleGraph Finset Overfull
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A bipartition in which every vertex outside S has degree below D allows
a D-edge-coloring to be extended by one color on all the vertices. -/
theorem total_of_spare_shore {D : ℕ} (S : Finset V)
    (cut : ∀ x y, G.Adj x y → (x ∈ S ↔ y ∉ S))
    (low : ∀ v ∉ S, G.degree v < D) (ec : G.lineGraph.Coloring (Fin D)) :
    Nonempty (TotalColoring G (D+1)) := by
  classical
  have spare (v : V) (hv : v ∉ S) : (missingColors G ec v).Nonempty :=
    card_pos.mp (by rw [card_missingColors]; exact Nat.sub_pos_of_lt (low v hv))
  let vertex (v : V) : Fin (D+1) :=
    if h : v ∈ S then Fin.last D else ((spare v h).choose).castSucc
  have atS (v : V) (h : v ∈ S) : vertex v = Fin.last D := dite_eq_left h
  have offS (v : V) (h : v ∉ S) : vertex v = ((spare v h).choose).castSucc := dite_eq_right h
  have cross {x y : V} (hx : x ∈ S) (hy : y ∉ S) : vertex x ≠ vertex y := by
    rw [atS x hx, offS y hy]
    exact (Fin.castSucc_ne_last _).symm
  let vc := Coloring.mk (G := G) vertex (by
    intro x y adj
    by_cases h : x ∈ S
    · exact cross h ((cut x y adj).mp h)
    · exact (cross ((cut y x adj.symm).mpr h) h).symm)
  let edges := Coloring.mk (G := G.lineGraph) (fun e => (ec e).castSucc)
    (fun h eq => ec.valid h (Fin.castSucc_injective D eq))
  refine ⟨⟨vc, edges, ?_⟩⟩
  intro e v hv
  change vertex v ≠ (ec e).castSucc
  by_cases inS : v ∈ S
  · rw [atS v inS]
    exact (Fin.castSucc_ne_last _).symm
  · rw [offS v inS]
    intro eq
    exact (mem_missingColors G ec v _).mp (spare v inS).choose_spec
      ⟨⟨e.val, e.property, hv⟩, (Fin.castSucc_injective D eq).symm⟩

/-- Every bipartite graph in the conjectured degree range has a total
coloring with one color above the maximum degree, at every order. -/
theorem bipartite_total_coloring (bip : G.Colorable 2)
    (order : Fintype.card V + 1 ≤ 2*G.maxDegree) :
    Nonempty (TotalColoring G (G.maxDegree+1)) := by
  classical
  obtain ⟨ec⟩ := Overfull.edge_colorable_of_bipartite G bip
  obtain ⟨c⟩ := bip
  let S := univ.filter fun v => c v = 0
  have crosses (x y : V) (adj : G.Adj x y) : (x ∈ S ↔ y ∉ S) := by
    have ne := c.valid adj
    simp only [S, mem_filter, mem_univ, true_and]
    omega
  have smallSide (A : Finset V) (size : A.card < G.maxDegree)
      (across : ∀ x y, G.Adj x y → (x ∈ A ↔ y ∉ A)) : Nonempty (TotalColoring G (G.maxDegree+1)) := by
    apply total_of_spare_shore G A across _ ec
    intro v hv
    have sub : G.neighborFinset v ⊆ A := fun x hx =>
      (across x v ((G.mem_neighborFinset _ _).mp hx).symm).mpr hv
    exact (G.card_neighborFinset_eq_degree v) ▸ (card_le_card sub).trans_lt size
  by_cases small : S.card < G.maxDegree
  · exact smallSide S small crosses
  · have size : Sᶜ.card < G.maxDegree := by rw [card_compl]; omega
    apply smallSide Sᶜ size
    intro x y h
    simpa [not_iff_comm, iff_comm] using (crosses y x h.symm)

end Conformability
