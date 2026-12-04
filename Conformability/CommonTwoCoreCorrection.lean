import Conformability.EarlyTwoCoreBoundary
import Conformability.StarHallBudgets
import Conformability.CompleteUnreservedStars
import Conformability.SwitchPreparedPaths
import Conformability.SwitchedCoreOmissions

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [dv : DecidableEq V] [Fintype C] [dc : DecidableEq C] [Nonempty C] {G : SimpleGraph V}
  [dr : DecidableRel G.Adj] {T : SimpleGraph C} [DecidableRel T.Adj] {A B : Finset V}

omit [Fintype V] [DecidableEq V] in
private theorem restricted_count (W : Finset V) (p : V → Prop) [DecidablePred p]
    [DecidablePred (fun x : W => p x.val)] :
    (univ.filter (fun x : W => p x.val)).card=(W.filter p).card := by
  classical
  apply card_bij (fun w _ => w.val)
  · intro w hw;exact mem_filter.mpr ⟨w.property,(mem_filter.mp hw).2⟩
  · intro _ _ _ _ h;exact Subtype.ext h
  · intro w hw;exact ⟨⟨w,(mem_filter.mp hw).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩,rfl⟩

omit [Nonempty C] in
private theorem core_degree_loss (P : V → Finset C) (W X Y : Finset V) (b : ℕ)
    (cover : W∪X∪Y=univ) (ys : Y.card≤b) (other : ∀ v∈W, (G.neighborFinset v∩X).card≤b)
    (row : ∀ v, (P v).card=G.degree v) (limited : ∀ v∈W, (P v)ᶜ.card≤b) (v : W) :
    Fintype.card C-(G.induce (W : Set V)).degree v≤3*b := by
  classical
  let N := G.neighborFinset v.val
  have sub : N⊆(N∩W)∪(N∩X)∪Y := by
    intro w hw
    have mem := (cover ▸ mem_univ w : w∈W∪X∪Y)
    rcases mem_union.mp mem with wx|hy
    · rcases mem_union.mp wx with wh|xh
      · exact mem_union_left _ (mem_union_left _ (mem_inter.mpr ⟨hw,wh⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_inter.mpr ⟨hw,xh⟩))
    · exact mem_union_right _ hy
  have own : (G.induce (W : Set V)).degree v=(N∩W).card := by
    rw [degreeInto_induce]
    unfold degreeInto
    congr 1;ext w;simp [N,and_comm]
  have total : N.card=(P v.val).card := (G.card_neighborFinset_eq_degree v.val).trans (row _).symm
  have := card_le_card sub
  have := card_union_le (N∩W) (N∩X)
  have := card_union_le ((N∩W)∪(N∩X)) Y
  have cap : (N∩X).card≤b := other _ v.property
  have missing := limited _ v.property
  rw [card_compl] at missing
  rw [own];omega

set_option maxHeartbeats 1300000 in
/-- The common two-core parity correction of Section 4, including every
boundary edge. Both core lists are exact and even and satisfy the stated
row and column loss bounds. -/
theorem common_two_core_correction (c : G.Coloring C) (P : V → Finset C)
    (Y Z : Finset V) (ab : Disjoint A B) (wy : Disjoint (A∪B) Y) (cover : A∪B∪Y=univ)
    (L : PathLabels T) (conn : T.Connected) (cross : T.edgeSet → MarkedCrossing G A B)
    (b : ℕ) (pos : 0<b) (scale : 100*b≤Fintype.card C) (ys : Y.card≤b) (order : A.card+B.card≤3*Fintype.card C)
    (left : ∀ v∈A, (G.neighborFinset v∩B).card≤b) (right : ∀ v∈B, (G.neighborFinset v∩A).card≤b)
    (loads : ∀ v, (univ.filter (fun i => (cross i).path.Touches v)).card≤b) (degree : ∀ i, T.degree i≤3)
    (initial : ∀ i v j, (cross i).path.Touches v → j∈i.val → j∈P v) (avoid : ∀ v i, i∈P v → c v≠i)
    (dis : ∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j)
    (separate : ∀ i j v j', (cross i).path.Touches v → (cross j).path.Touches v → j'∈i.val → j'∈j.val → i=j)
    (indep : ∀ x∈Z, ∀ y∈Z, ¬G.Adj x y)
    (omitC : ∀ v∈A∪B, (P v)ᶜ.card≤b) (omitY : ∀ v∈Y, v∉Z → (P v)ᶜ.card≤b)
    (omitH : ∀ v∈Y, (P v)ᶜ.card≤Fintype.card C/2+b)
    (omitL : ∀ i, ((A∪B).filter (fun v => i∉P v)).card≤b)
    (rows : ∀ v, (P v).card=G.degree v) (even : ∀ i, Even ((univ.filter (fun v => i∈P v)).card)) :
    ∃ Q : PartialTotalColoring G C, Q.vertex=c ∧ (∀ e, Q.edge e=none ↔ internal A e ∨ internal B e) ∧
      (∀ e v i, Q.edge e=some i → v∈e.val → i∈P v) ∧
      (∀ W∈({A,B} : Finset (Finset V)), (∀ v : W, (afterBoundary P Q v.val).card=(G.induce (W : Set V)).degree v ∧
        Fintype.card C-(afterBoundary P Q v.val).card≤3*b) ∧
        ∀ i, Even ((univ.filter (fun v : W => i∈afterBoundary P Q v.val)).card) ∧
          (univ.filter (fun v : W => i∉afterBoundary P Q v.val)).card≤16*b) := by
  classical
  have vertDec : dv=Classical.decEq V := Subsingleton.elim _ _
  subst dv
  have colorDec : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  have standard : dr=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dr
  obtain ⟨E,I,S,g,f,evert,core,path,allowed,located,esafe,source,iLoc,sLoc,il,sl,fl⟩ :=
    early_two_core_boundary c P Y Z ab wy cover L cross b pos scale ys order left right loads degree initial avoid indep omitC omitY omitH
  have ev (v) (i : C) (h : i∈P v) : E.vertex v≠i := by rw [evert];exact avoid v i h
  obtain ⟨rmiss,cmiss,room⟩ := star_hall_budgets E P Y wy L cross b pos scale ys loads degree I S g f iLoc sLoc il sl fl
    omitC omitH omitL ev source
  obtain ⟨exactE,_⟩ := remaining_boundary_requests E P rows even ev esafe
  obtain ⟨R,rvert,_,missing,rsafe,avail,starSource⟩ := complete_unreserved_stars E P Y ab wy L cross dis separate core path
    allowed (fun y _ => exactE y) located esafe (4*b) (9*b+6) (fun w => rmiss w.val w.property) cmiss (fun y => room _ y.property)
  have rv (v) (i : C) (h : i∈P v) : R.vertex v≠i := by rw [rvert];exact ev v i h
  obtain ⟨Q,qvert,_,blank,qsafe,pathSource,rowsA,rowsB,parity⟩ := switch_prepared_paths R P ab L conn cross dis separate
    avail rows even rv rsafe missing
  have finalV : Q.vertex=c := qvert.trans (rvert.trans evert)
  have cb (W : Finset V) (inc : W⊆A∪B) (i : C) : (W.filter (fun v => i∉afterBoundary P Q v)).card≤16*b := by
    apply switched_core_omission_bound Q P W Y inc (wy.mono_left inc) L cross degree S f b pos ys i
      ((card_le_card (filter_subset_filter _ inc)).trans (omitL i)) (fl i)
      (fun v _ j hj => by rw [finalV];exact avoid v j hj)
    intro v vw e ve eq
    rcases pathSource e i eq with old|pathUse
    · rcases starSource e i old with prior|center
      · rcases source e i prior with ⟨hi,_⟩|direct
        · exact (Finset.disjoint_left.mp wy (inc vw) (iLoc ⟨e,hi⟩ v ve)).elim
        · exact .inl direct
      · exact .inr (.inl center)
    · exact .inr (.inr pathUse)
  have finish (W X : Finset V) (inc : W⊆A∪B) (allV : W∪X∪Y=univ) (d : ∀ v∈W, (G.neighborFinset v∩X).card≤b)
      (r : ∀ w : W, (afterBoundary P Q w.val).card=(G.induce (W : Set V)).degree w)
      (p : ∀ i, Even ((univ.filter (fun v : W => i∈afterBoundary P Q v.val)).card)) :
      (∀ v : W, (afterBoundary P Q v.val).card=(G.induce (W : Set V)).degree v ∧
        Fintype.card C-(afterBoundary P Q v.val).card≤3*b) ∧ ∀ i,
      Even ((univ.filter (fun v : W => i∈afterBoundary P Q v.val)).card) ∧
        (univ.filter (fun v : W => i∉afterBoundary P Q v.val)).card≤16*b := by
    refine ⟨fun v => ⟨r v,by rw [r];exact core_degree_loss P W X Y b allV ys d rows (fun v hv => omitC _ (inc hv)) v⟩,
      fun i => ⟨p i,?_⟩⟩
    rw [restricted_count W (fun v => i∉afterBoundary P Q v)]
    exact cb W inc i
  refine ⟨Q,finalV,blank,qsafe,fun W h => ?_⟩
  rcases mem_insert.mp h with hw|h
  · subst W
    exact finish A B subset_union_left cover left rowsA (fun i => (parity i).1)
  · have eq := mem_singleton.mp h
    subst W
    exact finish B A subset_union_right (by rw [union_comm B A];exact cover) right rowsB (fun i => (parity i).2)
end Conformability.CrossingSelection
