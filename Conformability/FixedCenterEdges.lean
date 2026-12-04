import Conformability.PhysicalCenterRows

/-! Fixing the exceptional–exceptional edges consistently at both ends in §6, Step 3. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Orient every exceptional crossing edge at the protected vertex into the other shore's
family. In the rest of the exceptional crossing graph choose the first family.
Internal edges stay in their own family's set. -/
noncomputable def fixedFirst (A U : Finset V) (D : ℕ) (z : Option V) : Finset (Sym2 (Vertex G D)) :=
  (inner (graph G A U D) (exceptional G U D)).filter
    (fun e => 0 < signedEdge (sign G A ∅ D) e ∨
      (signedEdge (sign G A ∅ D) e=0 ∧ ¬∃ v ∈ A, z=some v ∧ (Sum.inl v:Vertex G D) ∈ e))

noncomputable def fixedAt (A U : Finset V) (D : ℕ) (x : V) : Finset (Sym2 (Vertex G D)) :=
  (graph G A U D).incidenceFinset (.inl x) ∩ inner (graph G A U D) (exceptional G U D)

noncomputable def ownFixed (A U : Finset V) (D : ℕ) (z : Option V) (x : V) : Finset (Sym2 (Vertex G D)) :=
  (fixedAt G A U D x).filter (fun e => (e ∈ fixedFirst G A U D z ↔ x ∈ A))

noncomputable def crossFixed (A U : Finset V) (D : ℕ) (z : Option V) (x : V) : Finset (Sym2 (Vertex G D)) :=
  (ownFixed G A U D z x).filter (fun e => centerWeight G A D x e=0)

theorem ownFixed_le (A U : Finset V) (D : ℕ) (z : Option V) (x : V) :
    (ownFixed G A U D z x).card ≤ U.card := by
  apply (card_le_card (filter_subset _ _)).trans
  simpa [fixedAt] using card_inner_incidence_le (graph G A U D) (exceptional G U D) (.inl x)

theorem crossFixed_le (A U : Finset V) (D : ℕ) (z : Option V) (x : V) :
    (crossFixed G A U D z x).card ≤ U.card :=
  (card_le_card (filter_subset _ _)).trans (ownFixed_le G A U D z x)

/-- Every exceptional crossing edge at the protected vertex is fixed in the opposite
family. Thus the protected vertex has exactly zero fixed own-family crossing edges. -/
theorem protected_crossing_empty (A U : Finset V) (D : ℕ) (x : V) :
    crossFixed G A U D (some x) x = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨inside,zero⟩ := mem_filter.mp he
  obtain ⟨atU,side⟩ := mem_filter.mp inside
  obtain ⟨incident,inner⟩ := mem_inter.mp atU
  have member := ((graph G A U D).mem_incidenceFinset.mp incident).2
  change (e ∈ fixedFirst G A U D (some x) ↔ x ∈ A) at side
  by_cases hx : x ∈ A
  · have weight : signedEdge (sign G A ∅ D) e = 0 := by simpa [centerWeight,ownSign,hx] using zero
    obtain ⟨_,hs⟩ := mem_filter.mp (side.mpr hx)
    rcases hs with pos | no
    · omega
    · exact no.2 ⟨x,hx,rfl,member⟩
  · have weight : signedEdge (sign G A ∅ D) e = 0 := by simpa [centerWeight,ownSign,hx] using zero
    apply hx (side.mp _)
    apply mem_filter.mpr
    refine ⟨inner,Or.inr ⟨weight,?_⟩⟩
    rintro ⟨v,hv,eq,_⟩
    exact hx (Option.some.inj eq ▸ hv)

end Conformability.BipartiteAuxiliary
