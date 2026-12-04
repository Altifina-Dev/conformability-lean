import Conformability.BoundaryGroupMatching
import Conformability.ColorSparseAuxiliary
import Mathlib.Combinatorics.SimpleGraph.Sum

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private group_degree from Conformability.BoundaryGroupMatching

/-- Send every edge of a simple graph to its pair of ends. -/
noncomputable def shoreEdgeEnds {V : Type*} (H : SimpleGraph V) : H.edgeSet ↪ Finset V where
  toFun e := e.val.toFinset
  inj' := by
    intro a b eq
    apply Subtype.ext
    apply Sym2.ext
    intro v
    change a.val.toFinset = b.val.toFinset at eq
    rw [← Sym2.mem_toFinset,← Sym2.mem_toFinset,eq]

theorem shore_edge_two {V : Type*} (H : SimpleGraph V) (e : H.edgeSet) : (shoreEdgeEnds H e).card = 2 :=
  Sym2.card_toFinset_of_not_isDiag e.val (H.not_isDiag_of_mem_edgeSet e.property)

theorem shore_conflict_degree {V : Type*} [Fintype V] (H : SimpleGraph V) (z : ℕ)
    (degree : ∀ v, H.degree v ≤ z) (e : H.edgeSet) : H.lineGraph.degree e ≤ 2*z := by
  classical
  let all := (shoreEdgeEnds H e).biUnion (fun v => H.incidenceFinset v)
  have incl : (H.lineGraph.neighborFinset e).image Subtype.val ⊆ all := by
    intro edge he
    obtain ⟨f,hf,rfl⟩ := mem_image.mp he
    obtain ⟨_,v,ve,vf⟩ := lineGraph_adj_iff_exists.mp ((H.lineGraph.mem_neighborFinset e f).mp hf)
    exact mem_biUnion.mpr ⟨v,Sym2.mem_toFinset.mpr ve,H.mem_incidenceFinset.mpr ⟨f.property,vf⟩⟩
  have large := card_le_card incl
  rw [card_image_of_injective _ Subtype.val_injective,card_neighborFinset_eq_degree] at large
  apply large.trans (card_biUnion_le.trans _)
  have h := sum_le_sum (s := shoreEdgeEnds H e) (g := fun _ => z)
    (fun v _ => (H.card_incidenceFinset_eq_degree v).le.trans (degree v))
  simpa [sum_const,nsmul_eq_mul,shore_edge_two] using h

private theorem sum_degree_bound {A B : Type*} [Fintype A] [Fintype B] (H : SimpleGraph A)
    (K : SimpleGraph B) (k : ℕ) (hl : ∀ a, H.degree a ≤ k) (hr : ∀ b, K.degree b ≤ k)
    (t : A ⊕ B) (F : Fintype ((H ⊕g K).neighborSet t)) : @SimpleGraph.degree _ (H ⊕g K) t F ≤ k := by
  classical
  have align (u v : Fintype ((H ⊕g K).neighborSet t)) : @SimpleGraph.degree _ (H ⊕g K) t u =
      @SimpleGraph.degree _ (H ⊕g K) t v := by rw [Subsingleton.elim u v]
  obtain ⟨_,front,back⟩ : ∃ q, @SimpleGraph.degree _ (H ⊕g K) t F = q ∧
      q = (univ.filter (fun a => (H ⊕g K).Adj t (.inl a))).card +
        (univ.filter (fun b => (H ⊕g K).Adj t (.inr b))).card :=
    ⟨_,align F _,group_degree (H := H ⊕g K) t⟩
  rw [front,back]
  rcases t with a|b
  · have eqA : univ.filter (fun x => (H ⊕g K).Adj (.inl a) (.inl x)) = H.neighborFinset a := by
      ext x; simp [mem_neighborFinset]
    have eqB : univ.filter (fun x => (H ⊕g K).Adj (.inl a) (.inr x)) = ∅ := by ext x; simp
    rw [eqA,eqB,card_empty,Nat.add_zero,card_neighborFinset_eq_degree]
    exact hl a
  · have eqA : univ.filter (fun x => (H ⊕g K).Adj (.inr b) (.inl x)) = ∅ := by ext x; simp
    have eqB : univ.filter (fun x => (H ⊕g K).Adj (.inr b) (.inr x)) = K.neighborFinset b := by
      ext x; simp [mem_neighborFinset]
    rw [eqA,eqB,card_empty,Nat.zero_add,card_neighborFinset_eq_degree]
    exact hr b

/-- Simultaneous coloring of the boundary and the two given simple graphs
on its shores, with each odd color occurring exactly once on the boundary.
The embedding on the right permits private leaves there as well. -/
theorem sparse_boundary_and_shore_edges {E L R X : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype X]
    (l : E → L) (r : E → R) (inject : Function.Injective (fun e => (l e,r e)))
    (H : SimpleGraph L) (K : SimpleGraph X) (j : X ↪ R)
    (q d z : ℕ) (O : Finset (Fin q)) (sparse : Fintype.card E < q) (large : 4 ≤ d)
    (left : ∀ v, H.degree v ≤ z) (right : ∀ v, K.degree v ≤ z)
    (room : Fintype.card E+d+4*z+4 ≤ 2*q)
    (lm : ∀ a, Fintype.card {e // l e = a} ≤ d) (rm : ∀ b, Fintype.card {e // r e = b} ≤ d)
    (oddBound : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2)
    (rows : ∀ a, 2*Fintype.card {e // l e = a} ≤ Fintype.card E+O.card)
    (cols : ∀ a, 2*Fintype.card {e // r e = a} ≤ Fintype.card E+O.card) :
    ∃ (c : E → Fin q) (u : H.lineGraph.Coloring (Fin q)) (v : K.lineGraph.Coloring (Fin q)),
      RequestMatching l r c ∧ (∀ i, (requestClass c i).card%2 = 1 ↔ i ∈ O) ∧
      (∀ i, (requestClass c i).card ≤ 2) ∧
      (∀ (e : H.edgeSet) b, l b ∈ e.val → u e ≠ c b) ∧
      ∀ (e : K.edgeSet) b x, r b = j x → x ∈ e.val → v e ≠ c b := by
  classical
  let T := H.lineGraph ⊕g K.lineGraph
  let rightEnds (e : K.edgeSet) := (shoreEdgeEnds K e).map j
  let ends : H.edgeSet ⊕ K.edgeSet ↪ Finset L ⊕ Finset R := Function.Embedding.sumMap
    (shoreEdgeEnds H) ⟨rightEnds,fun a b eq => (shoreEdgeEnds K).injective (map_injective _ eq)⟩
  have two (t) : Sum.elim Finset.card Finset.card (ends t) = 2 := by
    cases t with
    | inl e => exact shore_edge_two H e
    | inr e => exact (card_map ..).trans (shore_edge_two K e)
  obtain ⟨c,f,hp,ho,sz,no⟩ := color_sparse_auxiliary l r inject q d (2*z) T ends two
    (fun t => sum_degree_bound H.lineGraph K.lineGraph (2*z) (shore_conflict_degree H z left)
      (shore_conflict_degree K z right) t _) O sparse large
    (by omega) lm rm oddBound parity rows cols
  let u := Coloring.mk (G := H.lineGraph) (fun e => f (.inl e)) (fun {x y} xy => f.valid (sum_adj_inl.mpr xy))
  let v := Coloring.mk (G := K.lineGraph) (fun e => f (.inr e)) (fun {x y} xy => f.valid (sum_adj_inr.mpr xy))
  refine ⟨c,u,v,hp,ho,sz,?_,?_⟩
  · intro e b hit eq
    exact no (.inl e) (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,Sym2.mem_toFinset.mpr hit⟩,eq.symm⟩)
  · intro e b x rx hit eq
    exact no (.inr e) (mem_image.mpr ⟨b,mem_filter.mpr ⟨mem_univ _,mem_map.mpr
      ⟨x,Sym2.mem_toFinset.mpr hit,rx.symm⟩⟩,eq.symm⟩)

end Conformability
