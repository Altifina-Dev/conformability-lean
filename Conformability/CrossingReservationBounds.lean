import Conformability.FixedPaletteCrossings

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype C] {G : SimpleGraph V} {T : SimpleGraph C} [DecidableRel T.Adj]
variable {A B : Finset V}

noncomputable def reservations (cross : T.edgeSet → MarkedCrossing G A B) (v : V) : Finset C :=
  univ.filter (fun l => ∃ i, (cross i).path.Touches v ∧ l∈i.val)

private theorem incident_count (T : SimpleGraph C) [DecidableRel T.Adj] (l : C) :
    (univ.filter (fun i : T.edgeSet => l∈i.val)).card=T.degree l := by
  classical
  let I := univ.filter (fun i : T.edgeSet => l∈i.val)
  have eq : I.map (Function.Embedding.subtype (·∈T.edgeSet))=T.incidenceFinset l := by
    ext e
    simp [I,SimpleGraph.mem_incidenceFinset,SimpleGraph.incidenceSet,and_comm]
  have h := congrArg Finset.card eq
  rw [card_map,T.card_incidenceFinset_eq_degree] at h
  exact h

/-- While the tree is still reversible, at most two labels per touched
path must be held at any vertex and at most six core vertices per color. -/
theorem crossing_reservation_bounds (L : PathLabels T) (cross : T.edgeSet → MarkedCrossing G A B)
    (r : ℕ) (load : ∀ v, (univ.filter (fun e => (cross e).path.Touches v)).card≤r)
    (degree : ∀ l, T.degree l≤3) :
    (∀ v, (reservations cross v).card≤2*r) ∧
      ∀ l, ((A∪B).filter (fun v => l∈reservations cross v)).card≤6 := by
  classical
  constructor
  · intro v
    let hit := univ.filter (fun e => (cross e).path.Touches v)
    have sub : reservations cross v⊆hit.biUnion (fun e => {L.first e,L.second e}) := by
      intro c hc
      obtain ⟨i,hi,ic⟩ := (mem_filter.mp hc).2
      rw [←L.edge_eq i,Sym2.mem_iff] at ic
      exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩,by simpa using ic⟩
    have d := (card_biUnion_le (s:=hit) (t:=fun e => {L.first e,L.second e})).trans
      (sum_le_sum (fun e _ => card_le_two (a:=L.first e) (b:=L.second e)))
    simp only [sum_const,Nat.nsmul_eq_mul] at d
    have n := load v
    exact (card_le_card sub).trans (d.trans (by change hit.card≤r at n;omega))
  · intro l
    let I := univ.filter (fun i : T.edgeSet => l∈i.val)
    let ends (i : T.edgeSet) : Finset V := {(cross i).start.val,(cross i).finish.val}
    have sub : (A∪B).filter (fun v => l∈reservations cross v) ⊆ I.biUnion ends := by
      intro v hv
      obtain ⟨ab,hv⟩ := mem_filter.mp hv
      obtain ⟨i,hi,li⟩ := (mem_filter.mp hv).2
      apply mem_biUnion.mpr
      refine ⟨i,mem_filter.mpr ⟨mem_univ _,li⟩,?_⟩
      rcases mem_union.mp ab with va|vb
      · let a : A := ⟨v,va⟩
        have endEq : (cross i).start=a := hi.elim
          (fun h => (((cross i).left _ a (Or.inl rfl)).mp h).1)
          (fun h => (((cross i).left _ a (Or.inr rfl)).mp h).1)
        exact mem_insert.mpr (.inl (congrArg Subtype.val endEq.symm))
      · let b : B := ⟨v,vb⟩
        have endEq : (cross i).finish=b := hi.elim
          (fun h => (((cross i).right _ b (Or.inl rfl)).mp h).1)
          (fun h => (((cross i).right _ b (Or.inr rfl)).mp h).1)
        exact mem_insert_of_mem (mem_singleton.mpr (congrArg Subtype.val endEq.symm))
    have d := (card_biUnion_le (s:=I) (t:=ends)).trans
      (sum_le_sum (fun e _ => card_le_two (a:=(cross e).start.val) (b:=(cross e).finish.val)))
    simp only [sum_const,Nat.nsmul_eq_mul] at d
    have n : I.card≤3 := (incident_count T l).le.trans (degree l)
    exact (card_le_card sub).trans (d.trans (by omega))
end Conformability.CrossingSelection
