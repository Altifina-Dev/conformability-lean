import Conformability.PhysicalCrossingTree

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

def PhysicalCrossingTree.LoadAtMost {A B Z : Finset V} {P : V → Finset (Fin (D+1))}
    (R : PhysicalCrossingTree G A B Z D P) (r : ℕ) : Prop :=
  let _ := R.finiteIndex
  let _ := R.decTree
  ∀ v, (univ.filter (fun i : R.tree.edgeSet => (R.crossing i).path.Touches v)).card ≤ r

/-- Assemble the geometric paths and actual reservations, keeping their
edge-disjointness, endpoints, and avoidance of all high stars. -/
theorem loaded_physical_tree_of_marked_crossings {A B Z : Finset V} (F : Family G A B D)
    (c : V → Fin (D+1)) (U : Finset (Fin D)) (M : Finset (Fin (D+1)))
    (Q : M → MarkedCrossing G A B) (size : U.card+M.card=D) (correct : M=markedLabels F.path c)
    (left : ∀ j e a, (F.path j).Uses e → (a.val∈e.val ↔ F.start j=a ∧ e=(F.path j).first))
    (right : ∀ j e b, (F.path j).Uses e → (b.val∈e.val ↔ F.finish j=b ∧ e=(F.path j).last))
    (clean : ∀ j∈U, ∀ v, (F.path j).Touches v → v∉Z)
    (qclean : ∀ j v, (Q j).path.Touches v → v∉Z)
    (reserved : ∀ j k : M, j≠k → Disjoint (touchedVertices (Q j).path) (touchedVertices (Q k).path))
    (noConflict : ∀ j∈U, ∀ l e, (F.path j).Uses e → ¬(Q l).path.Uses e)
    (P : V → Finset (Fin (D+1))) (X : Fin (D+1) → Finset V)
    (r f h : ℕ) (large : 2700≤D+1) (load : ∀ v, (univ.filter (fun j => (F.path j).Touches v)).card≤r)
    (rScale : 300*(r+1)≤D+1) (fScale : 300*f≤D+1) (hScale : 18*h*r≤D)
    (extras : ∀ l, (X l).card≤h)
    (forbidden : ∀ v∉Z, ∀ l∉P v, c v=l ∨ v∈X l)
    (limited : ∀ v∉Z, (P v)ᶜ.card≤f)
    (free : ∀ j : M, ∀ v, (Q j).path.Touches v → j.val∈P v) :
    ∃ R : PhysicalCrossingTree G A B Z D P, R.LoadAtMost (r+1) := by
  classical
  let old (j : U) : MarkedCrossing G A B := ⟨F.path j.val,F.start j.val,F.finish j.val,left j.val,right j.val⟩
  let a := Sum.elim old Q
  have guard (j : U⊕M) (v : V) (t : (a j).path.Touches v) : v∉Z := by
    cases j with
    | inl j => exact clean j.val j.property v t
    | inr j => exact qclean j v t
  have eq (j : U⊕M) : (Sum.elim (fun t : U => F.path t.val) (fun l : M => (Q l).path) j)=(a j).path := by
    cases j <;> rfl
  have dis (e : G.edgeSet) (j k : U⊕M) (u : (a j).path.Uses e) (w : (a k).path.Uses e) : j=k := by
    cases j with
    | inl j =>
      cases k with
      | inl k => exact congrArg Sum.inl (Subtype.ext (F.edgeDisjoint _ _ e u w))
      | inr k => exact (noConflict _ j.property k e u w).elim
    | inr j =>
      cases k with
      | inl k => exact (noConflict _ k.property j e w u).elim
      | inr k =>
        by_contra ne
        have diff : j≠k := fun h => ne (congrArg Sum.inr h)
        obtain ⟨v,one,two⟩ := (Q j).path.meet
        have hv : v∈e.val := u.elim (fun h => h ▸ one) (fun h => h ▸ two)
        exact Finset.disjoint_left.mp (reserved j k diff)
          (mem_filter.mpr ⟨mem_univ _,(Q j).path.touches_of_use u hv⟩)
          (mem_filter.mpr ⟨mem_univ _,(Q k).path.touches_of_use w hv⟩)
  obtain ⟨color,tree,dec,labels,use,conn,degree,allow,separate⟩ := label_geometric_crossings
    F.path c U M (fun j => (Q j).path) size correct reserved (fun v => (P v)ᶜ) X r f h large load
    rScale fScale hScale extras (fun j hj v hv l hl => forbidden v (clean _ hj v hv) l (mem_compl.mp hl))
    (fun j v hv => limited v (guard j v (eq j ▸ hv)))
    (fun j v hv hr => (mem_compl.mp hr) (free j v hv))
  refine ⟨⟨_,color,tree,labels,conn,degree,fun i => a (use i),?_,fun i v => guard (use i) v,?_,?_,?_⟩,?_⟩
  · have count := Fintype.card_congr use
    simpa [size] using count
  · intro i v l hv hl
    have pair := allow i v ((eq _).symm ▸ hv)
    rw [←labels.edge_eq i,Sym2.mem_iff] at hl
    rcases hl with rfl|rfl
    · exact not_not.mp (fun h => pair.1 (mem_compl.mpr h))
    · exact not_not.mp (fun h => pair.2 (mem_compl.mpr h))
  · intro e i j h k;exact use.injective (dis e _ _ h k)
  · intro i j v l hi hj li lj
    by_contra ne
    have d := separate i j l ne li lj
    rw [eq,eq] at d
    exact Finset.disjoint_left.mp d (mem_filter.mpr ⟨mem_univ _,hi⟩) (mem_filter.mpr ⟨mem_univ _,hj⟩)
  · intro v
    let pick := univ.filter (fun i : tree.edgeSet => (a (use i)).path.Touches v)
    let hit := univ.filter (fun j : U ⊕ M => (Sum.elim (fun t : U => F.path t.val) (fun l : M => (Q l).path) j).Touches v)
    have sub : pick.map use.toEmbedding ⊆ hit := by
      intro j hj
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hj
      apply mem_filter.mpr
      exact ⟨mem_univ _,(eq _).symm ▸ (mem_filter.mp hi).2⟩
    have cap := combined_vertex_load F.path U (fun j => (Q j).path) reserved v r (load v)
    have align {I : Type} (q : I → Prop) (s : Finset I) (d e : DecidablePred q) :
        (@filter _ q d s).card=(@filter _ q e s).card := by rw [Subsingleton.elim d e]
    exact (align _ _ _ _).le.trans ((card_map _).symm.le.trans ((card_le_card sub).trans
      ((align _ _ _ _).le.trans cap)))
end Conformability.CrossingSelection
