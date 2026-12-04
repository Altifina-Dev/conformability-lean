import Conformability.LoadedCrossingPaths
import Conformability.TwoCoreSwitching

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V} {D : ℕ} {A B Z : Finset V}
variable {P : V → Finset (Fin (D+1))}

/-- All incidences, reservations and loads, expressed on the original
D+1 palette for use by the actual partial coloring of the graph. -/
theorem fixed_palette_crossings (R : PhysicalCrossingTree G A B Z D P) (r : ℕ) (load : R.LoadAtMost r) :
    ∃ (T : SimpleGraph (Fin (D+1))) (_ : DecidableRel T.Adj) (_L : PathLabels T)
      (cross : T.edgeSet → MarkedCrossing G A B),
      T.Connected ∧ (∀ l, T.degree l≤3) ∧ (∀ v, (univ.filter (fun i => (cross i).path.Touches v)).card≤r) ∧
      (∀ i v, (cross i).path.Touches v → v∉Z) ∧
      (∀ i v l, (cross i).path.Touches v → l∈i.val → l∈P v) ∧
      (∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j) ∧
      ∀ i j v l, (cross i).path.Touches v → (cross j).path.Touches v → l∈i.val → l∈j.val → i=j := by
  classical
  let _ := R.finiteIndex
  let _ := R.decTree
  let T := R.tree.comap R.color.symm
  let I : R.tree ≃g T := ⟨R.color,by intro a b;change R.tree.Adj (R.color.symm (R.color a)) (R.color.symm (R.color b)) ↔ R.tree.Adj a b;simp⟩
  let use := I.mapEdgeSet.symm
  have mapped (e : T.edgeSet) : Sym2.map R.color (use e).val=e.val :=
    congrArg Subtype.val (I.mapEdgeSet.apply_symm_apply e)
  let L : PathLabels T := ⟨fun i => R.color (R.labels.first (use i)),fun i => R.color (R.labels.second (use i)),by
    intro i;rw [←Sym2.map_mk,R.labels.edge_eq,mapped]⟩
  have pull (e : T.edgeSet) (l : Fin (D+1)) (h : l∈e.val) : R.color.symm l∈(use e).val := by
    rw [←mapped] at h
    obtain ⟨x,hx,rfl⟩ := Sym2.mem_map.mp h
    simpa using hx
  refine ⟨T,(inferInstance : DecidableRel T.Adj),L,fun i => R.crossing (use i),I.connected_iff.mp R.connected,?_,?_,
    fun i => R.avoids (use i),?_,fun e i j a b => use.injective (R.edgeDisjoint e _ _ a b),?_⟩
  · intro l
    have d := I.degree_eq (R.color.symm l)
    change T.degree (R.color (R.color.symm l))=_ at d
    rw [Equiv.apply_symm_apply] at d
    exact d.le.trans (R.degree _)
  · intro v
    let s := univ.filter (fun i : T.edgeSet => (R.crossing (use i)).path.Touches v)
    let w := univ.filter (fun j : R.tree.edgeSet => (R.crossing j).path.Touches v)
    have sub : s.map use.toEmbedding⊆w := by
      intro j hj;obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
    exact (card_map _).symm.le.trans ((card_le_card sub).trans (load v))
  · intro i v l hi hl
    simpa using R.free (use i) v (R.color.symm l) hi (pull _ _ hl)
  · intro i j v l hi hj li lj
    exact use.injective (R.separate _ _ v (R.color.symm l) hi hj (pull _ _ li) (pull _ _ lj))
end Conformability.CrossingSelection
