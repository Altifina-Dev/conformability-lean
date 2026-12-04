import Conformability.CrossingReservationBounds

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] {G : SimpleGraph V} {T : SimpleGraph C} [DecidableRel T.Adj]
  {A B : Finset V}

omit [Fintype V] in
/-- Each path meeting an exceptional vertex has exactly its two distinct
end edges incident there. A direct path meets only its two core endpoints. -/
theorem crossing_at_internal (p : MarkedCrossing G A B) (ab : Disjoint A B) (v : V)
    (va : v∉A) (vb : v∉B) (touch : p.path.Touches v) :
    p.path.first≠p.path.last ∧ v∈p.path.first.val ∧ v∈p.path.last.val := by
  have xh := ((p.left p.path.first p.start (Or.inl rfl)).mpr ⟨rfl,rfl⟩)
  have zh := ((p.right p.path.last p.finish (Or.inr rfl)).mpr ⟨rfl,rfl⟩)
  have xz : p.start.val≠p.finish.val := fun h => Finset.disjoint_left.mp ab p.start.property (h ▸ p.finish.property)
  have ne : p.path.first≠p.path.last := by
    intro eq
    have pair := (Sym2.mem_and_mem_iff xz).mp ⟨xh,eq ▸ zh⟩
    have t : v∈p.path.first.val := touch.elim id (fun h => eq ▸ h)
    rw [pair,Sym2.mem_iff] at t
    exact t.elim (fun h => va (h ▸ p.start.property)) (fun h => vb (h ▸ p.finish.property))
  obtain ⟨w,first,last⟩ := p.path.meet
  have xs : p.start.val≠w := fun h => ne (((p.left _ p.start (Or.inr rfl)).mp (h ▸ last)).2.symm)
  have zs : p.finish.val≠w := fun h => ne (((p.right _ p.finish (Or.inl rfl)).mp (h ▸ first)).2)
  have f := (Sym2.mem_and_mem_iff xs).mp ⟨xh,first⟩
  have l := (Sym2.mem_and_mem_iff zs).mp ⟨zh,last⟩
  have own : v=w := by
    rcases touch with h|h
    · rw [f,Sym2.mem_iff] at h;exact h.resolve_left (fun e => va (e ▸ p.start.property))
    · rw [l,Sym2.mem_iff] at h;exact h.resolve_left (fun e => vb (e ▸ p.finish.property))
  exact ⟨ne,own ▸ first,own ▸ last⟩

noncomputable def pathEdgesAt (cross : T.edgeSet → MarkedCrossing G A B) (v : V) :=
  univ.filter (fun e : G.edgeSet => v∈e.val ∧ ∃ i, (cross i).path.Uses e)

/-- At each exceptional center the number of unavailable labels from paths
is precisely the number of boundary edges already reserved there. -/
theorem center_reservations_exact (L : PathLabels T) (cross : T.edgeSet → MarkedCrossing G A B)
    (ab : Disjoint A B) (dis : ∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j)
    (separate : ∀ i j v c, (cross i).path.Touches v → (cross j).path.Touches v → c∈i.val → c∈j.val → i=j)
    (v : V) (va : v∉A) (vb : v∉B) :
    (reservations cross v).card=(pathEdgesAt cross v).card := by
  classical
  let I := univ.filter (fun i => (cross i).path.Touches v)
  let pair (i : T.edgeSet) : Finset C := {L.first i,L.second i}
  let edges (i : T.edgeSet) : Finset G.edgeSet := {(cross i).path.first,(cross i).path.last}
  have memPair (i : T.edgeSet) (c : C) : c∈pair i ↔ c∈i.val := by rw [←L.edge_eq i];simp [pair,Sym2.mem_iff]
  have memEdges (i : T.edgeSet) (e : G.edgeSet) : e∈edges i ↔ (cross i).path.Uses e := by simp [edges,CrossingPathEdges.Uses]
  have labels : reservations cross v=I.biUnion pair := by
    ext c;simp [reservations,I,memPair]
  have uses : pathEdgesAt cross v=I.biUnion edges := by
    ext e
    simp only [pathEdgesAt,I,mem_filter,mem_biUnion,mem_univ,true_and,memEdges]
    constructor
    · rintro ⟨ve,i,use⟩;exact ⟨i,(cross i).path.touches_of_use use ve,use⟩
    · rintro ⟨i,touch,use⟩
      obtain ⟨_,first,last⟩ := crossing_at_internal _ ab _ va vb touch
      exact ⟨use.elim (fun h => h ▸ first) (fun h => h ▸ last),i,use⟩
  have dp : (I : Set T.edgeSet).PairwiseDisjoint pair := fun i hi j hj ne => Finset.disjoint_left.mpr
    (fun c hc hk => ne (separate i j v c (mem_filter.mp hi).2 (mem_filter.mp hj).2
      ((memPair _ _).mp hc) ((memPair _ _).mp hk)))
  have de : (I : Set T.edgeSet).PairwiseDisjoint edges := fun i _ j _ ne => Finset.disjoint_left.mpr
    (fun e he hk => ne (dis e i j ((memEdges _ _).mp he) ((memEdges _ _).mp hk)))
  rw [labels,uses,card_biUnion dp,card_biUnion de]
  apply sum_congr rfl
  intro i hi
  exact (card_pair (L.endpoints_ne i)).trans (card_pair (crossing_at_internal (cross i) ab v va vb (mem_filter.mp hi).2).1).symm
end Conformability.CrossingSelection
