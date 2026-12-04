import Conformability.InternalPathDegrees
import Conformability.RemainingBoundaryRequests

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] [dc : DecidableEq C] {G : SimpleGraph V}
  {T : SimpleGraph C} [DecidableRel T.Adj] {A B : Finset V}

omit [Fintype V] in
private theorem other_eq {v x y : V} (h : s(v,x)=s(v,y)) : x=y :=
  (Sym2.eq_iff.mp h).elim And.right (fun p => p.2.trans p.1)

omit [Fintype V] [Fintype C] [DecidableEq C] in
private theorem vacant {Q : PartialTotalColoring G C} (v w : V) :
    (uncoloredGraph Q).Adj v w ↔ ∃ h : G.Adj v w, Q.edge ⟨s(v,w),h⟩=none := by
  constructor
  · rintro ⟨vw,no⟩
    exact ⟨vw,Option.not_isSome_iff_eq_none.mp (fun h => no ⟨vw,h⟩)⟩
  · rintro ⟨vw,eq⟩
    refine ⟨vw,?_⟩
    rintro ⟨_,bad⟩
    rw [eq] at bad
    contradiction

set_option maxHeartbeats 600000 in
/-- Each exceptional vertex has exactly one available requested label for
each remaining ordinary star edge after reserving the reversible paths. -/
theorem boundary_star_quota (Q : PartialTotalColoring G C) (P : V → Finset C)
    (L : PathLabels T) (cross : T.edgeSet → MarkedCrossing G A B) (ab : Disjoint A B)
    (dis : ∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j)
    (separate : ∀ i j v c, (cross i).path.Touches v → (cross j).path.Touches v → c∈i.val → c∈j.val → i=j)
    (unused : ∀ i e, (cross i).path.Uses e → Q.edge e=none)
    (allowed : ∀ i v c, (cross i).path.Touches v → c∈i.val → c∈afterBoundary P Q v)
    (v : V) (va : v∉A) (vb : v∉B) (W : Finset V)
    (row : (afterBoundary P Q v).card=(uncoloredGraph Q).degree v)
    (leaf : ∀ w (h : G.Adj v w), Q.edge ⟨s(v,w),h⟩=none →
      (∀ i, ¬(cross i).path.Uses ⟨s(v,w),h⟩) → w∈W) :
    ((afterBoundary P Q v)\reservations cross v).card=
      (univ.filter (fun w : W => ∃ h : G.Adj v w.val, Q.edge ⟨s(v,w.val),h⟩=none ∧
        ∀ i, ¬(cross i).path.Uses ⟨s(v,w.val),h⟩)).card := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  let H := uncoloredGraph Q
  let E := univ.filter (fun e : G.edgeSet => v∈e.val ∧ Q.edge e=none)
  let N := univ.filter (fun w : W => ∃ h : G.Adj v w.val, Q.edge ⟨s(v,w.val),h⟩=none ∧
        ∀ i, ¬(cross i).path.Uses ⟨s(v,w.val),h⟩)
  let R := pathEdgesAt cross v
  have ps : reservations cross v⊆afterBoundary P Q v := by
    intro c hc
    obtain ⟨i,touch,ic⟩ := (mem_filter.mp hc).2
    exact allowed i v c touch ic
  have rs : R⊆E := by
    intro e he
    obtain ⟨ve,i,use⟩ := (mem_filter.mp he).2
    exact mem_filter.mpr ⟨mem_univ _,ve,unused _ _ use⟩
  have deg : (H.neighborFinset v).card=E.card := by
    let pair (w : V) (hw : w∈H.neighborFinset v) : G.edgeSet :=
      ⟨s(v,w),((vacant v w).mp ((H.mem_neighborFinset _ _).mp hw)).choose⟩
    apply card_bij pair
    · intro w hw
      obtain ⟨h,no⟩ := (vacant v w).mp ((H.mem_neighborFinset _ _).mp hw)
      exact mem_filter.mpr ⟨mem_univ _,Sym2.mem_mk_left _ _,no⟩
    · intro x _ y _ eq;exact other_eq (congrArg Subtype.val eq)
    · intro e he
      obtain ⟨ve,no⟩ := (mem_filter.mp he).2
      obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp ve
      have h := G.mem_edgeSet.mp (eq ▸ e.property)
      have same : (⟨s(v,w),h⟩ : G.edgeSet)=e := Subtype.ext eq.symm
      exact ⟨w,(H.mem_neighborFinset _ _).mpr ((vacant _ _).mpr ⟨h,same ▸ no⟩),same⟩
  have rem : N.card=(E\R).card := by
    let pair (w : W) (hw : w∈N) : G.edgeSet := ⟨s(v,w.val),((mem_filter.mp hw).2).choose⟩
    apply card_bij pair
    · intro w hw
      obtain ⟨h,no,off⟩ := (mem_filter.mp hw).2
      exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,Sym2.mem_mk_left _ _,no⟩,
        fun hi => ((mem_filter.mp hi).2.2).elim (fun i use => off i use)⟩
    · intro x _ y _ eq;exact Subtype.ext (other_eq (congrArg Subtype.val eq))
    · intro e he
      obtain ⟨inE,out⟩ := mem_sdiff.mp he
      obtain ⟨ve,no⟩ := (mem_filter.mp inE).2
      obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp ve
      have h := G.mem_edgeSet.mp (eq ▸ e.property)
      have same : (⟨s(v,w),h⟩ : G.edgeSet)=e := Subtype.ext eq.symm
      have off (i) : ¬(cross i).path.Uses e := fun use => out (mem_filter.mpr ⟨mem_univ _,ve,i,use⟩)
      have incl := leaf w h (same ▸ no) (same ▸ off)
      exact ⟨⟨w,incl⟩,mem_filter.mpr ⟨mem_univ _,h,same ▸ no,same ▸ off⟩,same⟩
  change _=N.card
  rw [card_sdiff_of_subset ps,row,←H.card_neighborFinset_eq_degree,deg,rem,card_sdiff_of_subset rs,
    center_reservations_exact L cross ab dis separate v va vb]
end Conformability.CrossingSelection
