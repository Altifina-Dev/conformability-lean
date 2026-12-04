import Conformability.EligibleCutWeights
import Conformability.LoadedCrossingPaths

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private filter_card_eq from Conformability.GeometricPathLabels

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {A B : Finset V} {D : ℕ}

set_option maxHeartbeats 850000 in
/-- Use the actual path weights, including the forbidden auxiliary colors,
to put all the Section 4.2 paths on one reversible tree of the fixed palette. -/
theorem weighted_cut_path_tree (routes : Fin D → MarkedCrossing G A B) (P : V → Finset (Fin (D+1)))
    (dis : ∀ i j e, (routes i).path.Uses e → (routes j).path.Uses e → i=j)
    (r f : ℕ) (large : 100≤D+1) (rScale : 300*r≤D+1) (fScale : 300*f≤D+1)
    (load : ∀ v, cutPathLoad (fun i => (routes i).path) v≤r)
    (point : ∀ i v, (routes i).path.Touches v → (P v)ᶜ.card≤f)
    (weight : ∀ l, (∑ v∈univ.filter (fun v => l∉P v), cutPathLoad (fun i => (routes i).path) v)≤(D+1)/6) :
    ∃ R : PhysicalCrossingTree G A B ∅ D P, R.LoadAtMost r := by
  classical
  let U := Fin D⊕Empty
  let card := Equiv.sumEmpty (Fin D) Empty
  let color := Equiv.sumEmpty (Fin (D+1)) Empty
  let path (j : U) := (routes (card j)).path
  let allow (j : U) (l : Fin (D+1)⊕Empty) := ∀ v, (path j).Touches v → color l∈P v
  let K := intersectionGraph path
  have loadU (v : V) : (univ.filter (fun j : U => (path j).Touches v)).card≤r := by
    let W := univ.filter (fun j : U => (path j).Touches v)
    have sub : W.map card.toEmbedding⊆univ.filter (fun j => (routes j).path.Touches v) := by
      intro j hj;obtain ⟨w,hw,rfl⟩ := mem_map.mp hj
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
    exact (card_map _).symm.le.trans ((card_le_card sub).trans (load v))
  have badColor (l : Fin (D+1)) : (univ.filter (fun j : Fin D => ¬allow (.inl j) (.inl l))).card≤(D+1)/6 := by
    let F := univ.filter (fun v => l∉P v)
    let hit (v : V) := univ.filter (fun j => (routes j).path.Touches v)
    have sub : univ.filter (fun j : Fin D => ¬allow (.inl j) (.inl l))⊆F.biUnion hit := by
      intro i hi
      have n := (mem_filter.mp hi).2
      change ¬∀ v, (routes i).path.Touches v → l∈P v at n
      push Not at n
      obtain ⟨v,t,no⟩ := n
      exact mem_biUnion.mpr ⟨v,mem_filter.mpr ⟨mem_univ _,no⟩,mem_filter.mpr ⟨mem_univ _,t⟩⟩
    exact (card_le_card sub).trans ((card_biUnion_le ..).trans (weight l))
  have badPath (j : U) : (univ.filter (fun l : Fin (D+1) => ¬allow j (.inl l))).card≤3*f := by
    let W := univ.filter (fun l => ∃ v, (path j).Touches v ∧ l∈(P v)ᶜ)
    have sub : univ.filter (fun l : Fin (D+1) => ¬allow j (.inl l))⊆W := by
      intro l hl
      have n := (mem_filter.mp hl).2
      change ¬∀ v, (path j).Touches v → l∈P v at n
      push Not at n
      obtain ⟨v,t,no⟩ := n
      exact mem_filter.mpr ⟨mem_univ _,v,t,mem_compl.mpr no⟩
    have d := forbidden_on_one_path (path j) (fun v => (P v)ᶜ) f (point (card j))
    exact (card_le_card sub).trans ((filter_card_eq _ _ _ _).le.trans d)
  obtain ⟨T,dec,L,use,conn,degs,allowed,separate⟩ := PathChain.label_crossing_paths
    (n:=D) (q:=D+1) (r:=(D+1)/6) (s:=3*f) (b:=3*r) K allow (Fintype.card_fin D) (by simp) large (by simp)
    (fun j => intersectionGraph_degree path j r (fun v _ => loadU v)) (by omega) (by omega) (by omega)
    (fun i => (filter_card_eq _ _ _ _).le.trans (badColor i))
    (fun j => (filter_card_eq _ _ _ _).le.trans (badPath j)) (fun m => nomatch m)
  let ix := use.trans card
  let R : PhysicalCrossingTree G A B ∅ D P := ⟨_,color,T,L,conn,degs,fun i => routes (ix i),
    (Fintype.card_congr ix).trans (Fintype.card_fin D),by simp,fun i v l hv hl => by
      rw [←L.edge_eq i,Sym2.mem_iff] at hl
      exact hl.elim (fun h => h ▸ (allowed i).1 v hv) (fun h => h ▸ (allowed i).2 v hv),
    fun e i j hi hj => ix.injective (dis (ix i) (ix j) e hi hj),fun i j v l hi hj li lj => by
      by_contra diff
      exact separate i j l li lj ⟨fun h => diff (use.injective h),v,hi,hj⟩⟩
  refine ⟨R,fun v => ?_⟩
  let F := univ.filter (fun i : T.edgeSet => (routes (ix i)).path.Touches v)
  have incl : F.map ix.toEmbedding⊆univ.filter (fun j => (routes j).path.Touches v) := by
    intro j hj;obtain ⟨e,he,rfl⟩ := mem_map.mp hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2⟩
  exact (card_map _).symm.le.trans ((card_le_card incl).trans (load v))
end Conformability.CrossingSelection
