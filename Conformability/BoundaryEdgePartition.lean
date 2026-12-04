import Conformability.FinishCorePalettes
import Conformability.CrossingBoundaryCounts

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private repr_pair from Conformability.FinishCorePalettes

variable {V : Type*} {G : SimpleGraph V}

def between (A B : Finset V) (e : G.edgeSet) : Prop := ∃ a∈A, ∃ b∈B, e.val=s(a,b)

/-- The five possible locations of an edge relative to the two shores
and their exceptional vertices. -/
theorem boundary_edge_partition [Fintype V] (A B Y : Finset V) (cover : A∪B∪Y=univ) (e : G.edgeSet) :
    internal A e ∨ internal B e ∨ internal Y e ∨ between A B e ∨ between Y (A∪B) e := by
  obtain ⟨x,y,h⟩ := repr_pair e.val
  have side (v : V) : v∈A ∨ v∈B ∨ v∈Y := by
    have := (cover ▸ mem_univ v : v∈A∪B∪Y)
    simpa only [mem_union,or_assoc] using this
  have own (K : Finset V) (hx : x∈K) (hy : y∈K) : internal K e :=
    fun v hv => by
      rw [h,Sym2.mem_iff] at hv
      exact hv.elim (fun k => k ▸ hx) (fun k => k ▸ hy)
  have fwd (K J : Finset V) (hx : x∈K) (hy : y∈J) : between K J e := ⟨x,hx,y,hy,h⟩
  have rev (K J : Finset V) (hy : y∈K) (hx : x∈J) : between K J e := ⟨y,hy,x,hx,h.trans Sym2.eq_swap⟩
  rcases side x with xa|xb|xy <;> rcases side y with ya|yb|yy
  · exact .inl (own A xa ya)
  · exact .inr (.inr (.inr (.inl (fwd _ _ xa yb))))
  · exact .inr (.inr (.inr (.inr (rev _ _ yy (mem_union_left _ xa)))))
  · exact .inr (.inr (.inr (.inl (rev _ _ ya xb))))
  · exact .inr (.inl (own B xb yb))
  · exact .inr (.inr (.inr (.inr (rev _ _ yy (mem_union_right _ xb)))))
  · exact .inr (.inr (.inr (.inr (fwd _ _ xy (mem_union_left _ ya)))))
  · exact .inr (.inr (.inr (.inr (fwd _ _ xy (mem_union_right _ yb)))))
  · exact .inr (.inr (.inl (own Y xy yy)))

theorem between_ends {A B : Finset V} {e : G.edgeSet} (h : between A B e) (v : V) (hv : v∈e.val) : v∈A∪B := by
  obtain ⟨x,hx,y,hy,eq⟩ := h
  rw [eq,Sym2.mem_iff] at hv
  exact hv.elim (fun k => k ▸ mem_union_left _ hx) (fun k => k ▸ mem_union_right _ hy)

theorem direct_load_from_degrees [Fintype V] [DecidableRel G.Adj] (S : Finset G.edgeSet) (A B : Finset V)
    (dis : Disjoint A B) (d : ℕ) (loc : ∀ e : S, between A B e.val)
    (left : ∀ v∈A, (G.neighborFinset v∩B).card≤d) (right : ∀ v∈B, (G.neighborFinset v∩A).card≤d) :
    ∀ v∈A∪B, edgeLoad S v≤d := by
  classical
  intro v hv
  rcases mem_union.mp hv with ha|hb
  · apply (edge_load_neighbor_bound S v B ?_).trans (left v ha)
    intro e w eq
    obtain ⟨a,_,b,bB,h⟩ := loc e
    rcases Sym2.eq_iff.mp (eq.symm.trans h) with t|t
    · exact t.2 ▸ bB
    · exact (Finset.disjoint_left.mp dis ha (t.1 ▸ bB)).elim
  · apply (edge_load_neighbor_bound S v A ?_).trans (right v hb)
    intro e w eq
    obtain ⟨a,aA,b,_,h⟩ := loc e
    rcases Sym2.eq_iff.mp (eq.symm.trans h) with t|t
    · exact (Finset.disjoint_left.mp dis (t.1 ▸ aA) hb).elim
    · exact t.2 ▸ aA
end Conformability.CrossingSelection
