import Conformability.AllocatedSubgraphs
import Overfull.CaoChenAdjacency
import Overfull.Critical

/-! Coloring both assigned subgraphs in §6, Step 4, using Vizing's adjacency lemma. -/

namespace Conformability.ExceptionalEdges

open SimpleGraph Finset
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V]

private theorem critical_adjacency {H : SimpleGraph V} [DecidableRel H.Adj] {k : ℕ}
    (minimal : Overfull.EdgeMinimal H k) (max : H.maxDegree ≤ k) {x y : V} (edge : H.Adj x y) :
    k+1 ≤ H.degree y + (((H.neighborFinset x).erase y).filter (fun v => H.degree v = k)).card := by
  let K := H.deleteEdges {s(x,y)}
  have strict : K < H := by
    apply lt_of_le_of_ne (H.deleteEdges_le _)
    intro eq
    have present : (H.deleteEdges {s(x,y)}).Adj x y := by rw [eq]; exact edge
    simp [deleteEdges_adj] at present
  obtain ⟨col⟩ := minimal.2 K strict
  exact Overfull.CaoChen.adjacency (Overfull.CaoChen.deleted_hole edge col) minimal.1 max

/-- In a minimal obstruction a low-degree endpoint requires more maximum-degree
vertices than there are exceptional vertices. If all edges stay inside the exceptional
set, Vizing's upper bound already supplies the coloring. -/
theorem edge_color_of_few_exceptional (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) (k d : ℕ) (cap : ∀ u, G.degree u ≤ k) (low : ∀ u ∉ U, G.degree u ≤ d)
    (small : d < k) (few : U.card + d ≤ k) : G.lineGraph.Colorable k := by
  classical
  by_contra fail
  obtain ⟨H, sub, minimal⟩ := Overfull.exists_edgeMinimal fail
  have max : H.maxDegree ≤ k :=
    H.maxDegree_le_of_forall_degree_le k fun u => (H.degree_le_of_le (v := u) sub).trans (cap u)
  have lowH (u) (hu : u ∉ U) : H.degree u ≤ d := (H.degree_le_of_le (v := u) sub).trans (low u hu)
  have someEdge : ∃ x y, H.Adj x y ∧ y ∉ U := by
    by_contra! h
    have all (u : V) : H.degree u ≤ k-1 := by
      by_cases hu : u ∈ U
      · have ns : H.neighborFinset u ⊆ U.erase u := by
          intro v hv
          have edge := (H.mem_neighborFinset u v).mp hv
          exact mem_erase.mpr ⟨edge.ne.symm, h _ _ edge⟩
        have count := card_le_card ns
        rw [H.card_neighborFinset_eq_degree, card_erase_of_mem hu] at count
        omega
      · have := lowH u hu
        omega
    have sm := H.maxDegree_le_of_forall_degree_le (k-1) all
    exact minimal.1 (SimpleGraph.Colorable.mono (by omega) (LeanPool.Vizing.lineGraph_colorable H))
  obtain ⟨x, y, edge, hy⟩ := someEdge
  have adj := critical_adjacency minimal max edge
  have count : (((H.neighborFinset x).erase y).filter (fun v => H.degree v = k)).card ≤ U.card := by
    apply card_le_card
    intro v hv
    by_contra hv'
    have := lowH v hv'
    have full := (mem_filter.mp hv).2
    omega
  have := lowH y hy
  omega

/-- In the small-missing-edge case, the internal and private edge graph on the
large shore has an edge coloring whenever the endpoint-degree sums are at most `k+1`. -/
theorem edge_color_of_degree_sums (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (cap : ∀ u, G.degree u ≤ k) (sums : ∀ x y, G.Adj x y → G.degree x + G.degree y ≤ k+1) :
    G.lineGraph.Colorable k := by
  classical
  by_contra fail
  obtain ⟨H, sub, minimal⟩ := Overfull.exists_edgeMinimal fail
  have max : H.maxDegree ≤ k :=
    H.maxDegree_le_of_forall_degree_le k fun u => (H.degree_le_of_le (v := u) sub).trans (cap u)
  rcases isEmpty_or_nonempty H.edgeSet with empty | nonempty
  · exact minimal.1 (SimpleGraph.Colorable.of_isEmpty _)
  obtain ⟨e, he⟩ := nonempty.some
  obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
  have edge : H.Adj x y := he
  have adj := critical_adjacency minimal max edge
  have positive := edge.degree_pos_left
  have count := card_filter_le ((H.neighborFinset x).erase y) (fun v => H.degree v = k)
  rw [card_erase_of_mem ((H.mem_neighborFinset x y).mpr edge), H.card_neighborFinset_eq_degree] at count
  have sum := sums x y (sub edge)
  have := H.degree_le_of_le (v := x) sub
  have := H.degree_le_of_le (v := y) sub
  omega

theorem both_parts_colorable (J : SimpleGraph V) [DecidableRel J.Adj] (U : Finset V)
    (q k d : ℕ) (F : Finset (Sym2 V)) (degree : ∀ u ∈ U, J.degree u = q)
    (low : ∀ u ∉ U, J.degree u ≤ d) (quota : ∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k)
    (small₁ : d < k) (small₂ : d < q-k) (few₁ : U.card + d ≤ k) (few₂ : U.card + d ≤ q-k) :
    (part J F).lineGraph.Colorable k ∧ (part J (J.edgeFinset \ F)).lineGraph.Colorable (q-k) := by
  have ⟨high, ordinary⟩ := assigned_degrees J U q k d F degree low quota
  constructor
  · refine edge_color_of_few_exceptional _ U k d ?_ (fun u hu => (ordinary u hu).1) small₁ few₁
    intro u
    by_cases h : u ∈ U
    · exact (high u h).1.le
    · exact (ordinary u h).1.trans small₁.le
  · refine edge_color_of_few_exceptional _ U (q-k) d ?_ (fun u hu => (ordinary u hu).2) small₂ few₂
    intro u
    by_cases h : u ∈ U
    · exact (high u h).2.le
    · exact (ordinary u h).2.trans small₂.le

end Conformability.ExceptionalEdges
