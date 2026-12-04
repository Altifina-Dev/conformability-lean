import Conformability.CrossingPathColoring
import Conformability.RegularExtension

/-! Completing a partial total coloring using prescribed palettes on disjoint
cores. One or several cores, ordinary or bipartite, have the same gluing step. -/

namespace Conformability

open SimpleGraph Overfull

variable {V : Type*} {G : SimpleGraph V} {q : ℕ}

namespace PartialTotalColoring

/-- Only the as-yet uncolored edges need to lie in the images of the cores.
The colors realized at each core vertex are available in the original host. -/
theorem complete_from_cores (P : PartialTotalColoring G (Fin q))
    {I : Type*} {W : I → Type*} (H : (i : I) → SimpleGraph (W i))
    (j : ∀ i, (H i).Copy G) (lists : ∀ i, W i → Set (Fin q))
    (free : ∀ i w c, c ∈ lists i w → P.Free (j i w) c)
    (disjoint : ∀ i k x y, j i x = j k y → i = k)
    (cover : ∀ e, P.edge e = none → ∃ i a, (j i).toLineGraphEmbedding a = e)
    (solved : ∀ i, ∃ f : (H i).lineGraph.Coloring (Fin q), Realizes (H i) (lists i) f) :
    ∃ Q : TotalColoring G q, Q.vertex = P.vertex ∧ ∀ e c, P.edge e = some c → Q.edge e = c := by
  classical
  choose coloring realizes using solved
  have pick (e : G.edgeSet) : ∃ c, (P.edge e = some c ∨
      ∃ i a, (j i).toLineGraphEmbedding a = e ∧ coloring i a = c) ∧
      ∀ d, P.edge e = some d → c = d := by
    cases he : P.edge e with
    | some c => exact ⟨c, Or.inl rfl, fun _ hd => Option.some.inj hd⟩
    | none =>
      obtain ⟨i, a, ha⟩ := cover e he
      exact ⟨coloring i a, Or.inr ⟨i, a, ha, rfl⟩, fun _ hd => by cases hd⟩
  choose color hc using pick
  have liftEnd {i : I} (a : (H i).edgeSet) {v : V}
      (hv : v ∈ ((j i).toLineGraphEmbedding a).val) : ∃ w ∈ a.val, j i w = v :=
    Sym2.mem_map.mp hv
  have newFree {i : I} (a : (H i).edgeSet) {v : V} (hv : v ∈ ((j i).toLineGraphEmbedding a).val) :
      P.Free v (coloring i a) := by
    obtain ⟨w, hw, rfl⟩ := liftEnd a hv
    exact free i w _ ((realizes i w _).mpr ⟨a, hw, rfl⟩)
  have proper (e f : G.edgeSet) (v : V) (he : v ∈ e.val) (hf : v ∈ f.val)
      (equal : color e = color f) : e = f := by
    rcases (hc e).1 with old | ⟨i, a, ha, ca⟩ <;>
      rcases (hc f).1 with other | ⟨k, b, hb, cb⟩
    · exact P.proper e f v _ he hf old (other.trans (congrArg some equal.symm))
    · subst f
      exact ((newFree b hf).2 e he (old.trans (congrArg some (equal.trans cb.symm)))).elim
    · subst e
      exact ((newFree a he).2 f hf (other.trans (congrArg some (equal.symm.trans ca.symm)))).elim
    · subst e
      subst f
      obtain ⟨x, hx, hxx⟩ := liftEnd a he
      obtain ⟨y, hy, hyy⟩ := liftEnd b hf
      obtain rfl := disjoint i k x y (hxx.trans hyy.symm)
      have xy := (j i).injective (hxx.trans hyy.symm)
      subst y
      by_contra different
      have ab : a ≠ b := fun h => different (congrArg (j i).toLineGraphEmbedding h)
      exact (coloring i).valid (lineGraph_adj_iff_exists.mpr ⟨ab, x, hx, hy⟩)
        (ca.trans (equal.trans cb.symm))
  let edge := SimpleGraph.Coloring.mk (G := G.lineGraph) color (by
    intro e f adj eq
    obtain ⟨ne, v, hv, hw⟩ := lineGraph_adj_iff_exists.mp adj
    exact ne (proper e f v hv hw eq))
  refine ⟨⟨P.vertex, edge, ?_⟩, rfl, fun e => (hc e).2⟩
  intro e v hv
  change P.vertex v ≠ color e
  rcases (hc e).1 with old | ⟨i, a, ha, ca⟩
  · exact P.compatible e v _ hv old
  · subst e
    rw [← ca]
    exact (newFree a hv).1

end PartialTotalColoring

end Conformability
