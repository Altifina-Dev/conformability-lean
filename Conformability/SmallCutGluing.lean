import Conformability.SmallCutInitialPalettes
import Conformability.IncidentPairColoring

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 900000 in
/-- Glue the two actual internal edge families to the colored crossing
stars. On each shore, a crossing color avoids the vertex and every
previously used color at that vertex. -/
theorem glue_small_cut_colors (A : Finset V) (D r s : ℕ) (size : r+s=D+1)
    (f : (graph G A ∅ D).lineGraph.Coloring (Fin r)) (c : smallSideEdges G A D ↪ Fin s)
    (left : (onShore G A).Coloring (Fin s)) (right : ↥(Aᶜ : Finset V) → Fin r)
    (rightProper : ∀ b d, G.Adj b.val d.val → right b≠right d)
    (X : ∀ a : A, ∀ b : ↥(Aᶜ : Finset V), G.Adj a.val b.val → Fin r ⊕ Fin s)
    (row : ∀ a b d h h', X a b h=X a d h' → b=d) (col : ∀ a b d h h', X a d h=X b d h' → a=b)
    (freeA : ∀ a b h, X a b h∉(occupiedFirst G A D r f a.val).disjSum {left a})
    (freeB : ∀ a b h, X a b h∉({right b} : Finset (Fin r)).disjSum (occupiedSecond G A D s c b)) :
    Nonempty (TotalColoring G (D+1)) := by
  classical
  let B := ↥(Aᶜ : Finset V)
  let J := graph G A ∅ D
  let e : ↥A ⊕ B ≃ V := {
    toFun := Sum.elim Subtype.val Subtype.val
    invFun := fun v => if h : v∈A then .inl ⟨v,h⟩ else .inr ⟨v,mem_compl.mpr h⟩
    left_inv := by
      rintro (a|b)
      · simp [a.property]
      · simp [mem_compl.mp b.property]
    right_inv := fun v => by dsimp; split <;> rfl }
  let H := G.comap e
  let aa (a d : A) (h : G.Adj a.val d.val) : J.edgeSet :=
    ⟨s(Sum.inl a.val,Sum.inl d.val),h,.inr (.inr ⟨fun _ => d.property,fun _ => a.property⟩)⟩
  let bt (b d : B) (h : G.Adj b.val d.val) : J.incidenceFinset (.inl b.val) :=
    ⟨s(Sum.inl b.val,Sum.inl d.val),mem_incidenceFinset.mpr ⟨⟨h,.inr (.inr ⟨fun hb =>
      (mem_compl.mp b.property hb).elim,fun hd => (mem_compl.mp d.property hd).elim⟩)⟩,Sym2.mem_mk_left _ _⟩⟩
  let bb (b d : B) (h : G.Adj b.val d.val) := tokenEdge G A D ⟨b,bt b d h⟩
  have seenA (a d : A) (h : G.Adj a.val d.val) : f (aa a d h)∈occupiedFirst G A D r f a.val := by
    apply mem_filter.mpr ⟨mem_univ _,?_⟩
    apply mem_biUnion.mpr
    exact ⟨aa a d h,mem_filter.mpr ⟨mem_univ _,rfl⟩,Sym2.mem_toFinset.mpr (Sym2.mem_mk_left _ _)⟩
  have seenB (b d : B) (h : G.Adj b.val d.val) : c (bb b d h)∈occupiedSecond G A D s c b :=
    mem_map.mpr ⟨bt b d h,mem_univ _,rfl⟩
  have injA (a b d : A) (h : G.Adj a.val b.val) (k : G.Adj a.val d.val) (eq : f (aa a b h)=f (aa a d k)) : b=d := by
    have same : aa a b h=aa a d k := by
      by_contra ne
      exact f.valid (lineGraph_adj_iff_exists.mpr ⟨ne,Sum.inl a.val,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩) eq
    exact Subtype.ext (Sum.inl.inj (Sym2.congr_right.mp (congrArg Subtype.val same)))
  have injB (a b d : B) (h : G.Adj a.val b.val) (k : G.Adj a.val d.val) (eq : c (bb a b h)=c (bb a d k)) : b=d := by
    have same := congrArg Subtype.val (c.injective eq)
    exact Subtype.ext (Sum.inl.inj (Sym2.congr_right.mp same))
  let vc : H.Coloring (Fin r⊕Fin s) := Coloring.mk (Sum.elim (fun a => Sum.inr (left a)) (fun b => Sum.inl (right b))) (by
    rintro (a|b) (d|w) h eq
    · exact left.valid h (Sum.inr.inj eq)
    · contradiction
    · contradiction
    · exact rightProper b w h (Sum.inl.inj eq))
  let entry (x y : ↥A⊕B) (h : H.Adj x y) : Fin r ⊕ Fin s := match x,y with
    | .inl a,.inl d => .inl (f (aa a d h))
    | .inl a,.inr b => X a b h
    | .inr b,.inl a => X a b h.symm
    | .inr b,.inr d => .inr (c (bb b d h))
  have mixedA (a d : A) (b : B) (h : G.Adj a.val d.val) (k : G.Adj a.val b.val) :
      X a b k ≠ .inl (f (aa a d h)) := fun eq => freeA a b k
        (eq ▸ inl_mem_disjSum.mpr (seenA a d h))
  have mixedB (b d : B) (a : A) (h : G.Adj b.val d.val) (k : G.Adj a.val b.val) :
      X a b k ≠ .inr (c (bb b d h)) := fun eq => freeB a b k
        (eq ▸ inr_mem_disjSum.mpr (seenB b d h))
  obtain ⟨paint⟩ := total_of_adjacent_pair_colors H D (by simpa using size) vc entry (by
    rintro (a|b) (d|w) h
    · exact congrArg Sum.inl (congrArg f (Subtype.ext Sym2.eq_swap))
    · rfl
    · rfl
    · exact congrArg Sum.inr (congrArg c (Subtype.ext Sym2.eq_swap))) (by
    rintro (a|b) (d|w) (d'|w') h k eq
    · exact congrArg Sum.inl (injA _ _ _ h k (Sum.inl.inj eq))
    · exact (mixedA _ _ _ h k eq.symm).elim
    · exact (mixedA _ _ _ k h eq).elim
    · exact congrArg Sum.inr (row a w w' h k eq)
    · exact congrArg Sum.inl (col d d' b h.symm k.symm eq)
    · exact (mixedB _ _ _ k h.symm eq).elim
    · exact (mixedB _ _ _ h k.symm eq.symm).elim
    · exact congrArg Sum.inr (injB _ _ _ h k (Sum.inr.inj eq))) (by
    rintro (a|b) (d|w) h eq
    · contradiction
    · change Sum.inr (left a) = X a w h at eq
      apply freeA a w h
      rw [←eq]
      exact inr_mem_disjSum.mpr (mem_singleton_self _)
    · change Sum.inl (right b) = X d b h.symm at eq
      apply freeB d b h.symm
      rw [←eq]
      exact inl_mem_disjSum.mpr (mem_singleton_self _)
    · contradiction)
  exact paint.of_occurs ⟨e.symm.toEmbedding,fun {x y} xy => by change G.Adj (e (e.symm x)) (e (e.symm y));simpa using xy⟩

end Conformability.BipartiteAuxiliary
