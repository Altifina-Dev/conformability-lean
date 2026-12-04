import Conformability.BoundaryStarQuotas
import Conformability.RealizeBoundaryStars
import Conformability.FinishCorePalettes

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] [dc : DecidableEq C] [Nonempty C] {G : SimpleGraph V}
  {T : SimpleGraph C} [DecidableRel T.Adj] {A B : Finset V}

set_option maxHeartbeats 800000 in
/-- Finish the remaining unreserved exceptional stars on the actual graph.
The reversible paths and core edges are exactly the edges left uncolored. -/
theorem complete_unreserved_stars (Q : PartialTotalColoring G C) (P : V → Finset C)
    (Y : Finset V) (ab : Disjoint A B) (wy : Disjoint (A∪B) Y)
    (L : PathLabels T) (cross : T.edgeSet → MarkedCrossing G A B)
    (dis : ∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j)
    (separate : ∀ i j v c, (cross i).path.Touches v → (cross j).path.Touches v → c∈i.val → c∈j.val → i=j)
    (core : ∀ e, internal A e ∨ internal B e → Q.edge e=none)
    (path : ∀ i e, (cross i).path.Uses e → Q.edge e=none)
    (allowed : ∀ i v c, (cross i).path.Touches v → c∈i.val → c∈afterBoundary P Q v)
    (rows : ∀ v∈Y, (afterBoundary P Q v).card=(uncoloredGraph Q).degree v)
    (located : ∀ e, Q.edge e=none → ¬internal A e → ¬internal B e → (∀ i, ¬(cross i).path.Uses e) →
      ∃ (y : Y) (w : ↥(A∪B)), e.val=s(y.val,w.val))
    (safe : ∀ e v i, Q.edge e=some i → v∈e.val → i∈P v)
    (a b : ℕ)
    (rowMiss : ∀ w : ↥(A∪B), ((afterBoundary P Q w.val)ᶜ∪reservations cross w.val).card≤a)
    (colMiss : ∀ i, (univ.filter (fun w : ↥(A∪B) => i∈(afterBoundary P Q w.val)ᶜ∪reservations cross w.val)).card≤b)
    (room : ∀ y : Y, a+b+2*Y.card<((afterBoundary P Q y.val)\reservations cross y.val).card) :
    ∃ R : PartialTotalColoring G C, R.vertex=Q.vertex ∧ (∀ e i, Q.edge e=some i → R.edge e=some i) ∧
      (∀ e, R.edge e=none ↔ (internal A e ∨ internal B e) ∨ ∃ i, (cross i).path.Uses e) ∧
      (∀ e v i, R.edge e=some i → v∈e.val → i∈P v) ∧
      (∀ i v c, (cross i).path.Touches v → c∈i.val → c∈P v ∧ R.Free v c) ∧
      ∀ e i, R.edge e=some i → Q.edge e=some i ∨ ∃ y∈Y, y∈e.val := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  let W := A∪B
  let N (y : Y) := univ.filter (fun w : W => ∃ h : G.Adj y.val w.val, Q.edge ⟨s(y.val,w.val),h⟩=none ∧
      ∀ i, ¬(cross i).path.Uses ⟨s(y.val,w.val),h⟩)
  let U (y : Y) := afterBoundary P Q y.val\reservations cross y.val
  let F (w : W) := (afterBoundary P Q w.val)ᶜ∪reservations cross w.val
  let S := univ.filter (fun e : G.edgeSet => ∃ (y : Y) (w : N y), e.val=s(y.val,w.val.val))
  have va (y : Y) : y.val∉A := fun h => Finset.disjoint_left.mp wy (mem_union_left _ h) y.property
  have vb (y : Y) : y.val∉B := fun h => Finset.disjoint_left.mp wy (mem_union_right _ h) y.property
  have leaves (y : Y) (w : V) (h : G.Adj y.val w) (none : Q.edge ⟨s(y.val,w),h⟩=none)
      (off : ∀ i, ¬(cross i).path.Uses ⟨s(y.val,w),h⟩) : w∈W := by
    obtain ⟨z,u,hp⟩ := located _ none (fun a => va y (a _ (Sym2.mem_mk_left _ _)))
      (fun a => vb y (a _ (Sym2.mem_mk_left _ _))) off
    rcases Sym2.eq_iff.mp hp with g|g
    · exact g.2 ▸ u.property
    · exact (Finset.disjoint_left.mp wy (g.1 ▸ u.property) y.property).elim
  have size (y : Y) : (N y).card=(U y).card := (boundary_star_quota Q P L cross ab dis separate
    path allowed y.val (va y) (vb y) W (rows y.val y.property) (leaves y)).symm
  have edge (e : G.edgeSet) : e∈S ↔ ∃ (y : Y) (w : N y), e.val=s(y.val,w.val.val) := by simp [S]
  have info (y : Y) (w : N y) := (mem_filter.mp w.property).2
  let pair (y : Y) (w : N y) : G.edgeSet := ⟨s(y.val,w.val.val),(info y w).choose⟩
  have pending (e : S) : Q.edge e.val=none := by
    obtain ⟨y,w,eq⟩ := (edge _).mp e.property
    exact (show e.val=pair y w from Subtype.ext eq) ▸ (info y w).choose_spec.1
  obtain ⟨R,g,vert,out,keep,paint,_,free⟩ := color_all_boundary_stars Q Y W wy.symm N S U F
    (fun y w => (info y w).choose) edge pending
    (fun y i hi => (mem_filter.mp (mem_sdiff.mp hi).1).2) (fun w i hi =>
      (mem_filter.mp (not_not.mp (fun h => hi (mem_union_left _ (mem_compl.mpr h))))).2)
    a b size rowMiss colMiss room
  have excluded (e : G.edgeSet) (hs : e∈S) : ¬internal A e ∧ ¬internal B e ∧ ∀ i, ¬(cross i).path.Uses e := by
    obtain ⟨y,w,eq⟩ := (edge _).mp hs
    have mem : y.val∈e.val := eq ▸ Sym2.mem_mk_left _ _
    exact ⟨fun h => va y (h _ mem),fun h => vb y (h _ mem),
      (show e=pair y w from Subtype.ext eq) ▸ (info y w).choose_spec.2⟩
  have source (e : G.edgeSet) (i : C) (he : R.edge e=some i) :
      Q.edge e=some i ∨ ∃ (y : Y) (w : N y), e=pair y w ∧ (g y w).val=i := by
    by_cases h : e∈S
    · obtain ⟨y,w,eq⟩ := (edge _).mp h
      have ep : e=pair y w := Subtype.ext eq
      exact .inr ⟨y,w,ep,Option.some.inj ((paint y w).1.symm.trans ((congrArg R.edge ep).symm.trans he))⟩
    · exact .inl ((out _ h).symm.trans he)
  refine ⟨R,vert,keep,?_,?_,?_,?_⟩
  · intro e
    constructor
    · intro empty
      have no : Q.edge e=none := Option.not_isSome_iff_eq_none.mp (fun h => by
        obtain ⟨i,hi⟩ := Option.isSome_iff_exists.mp h
        have bad := keep _ _ hi
        rw [empty] at bad
        contradiction)
      by_contra fail
      push Not at fail
      obtain ⟨y,w,pairEq⟩ := located e no fail.1.1 fail.1.2 fail.2
      have h := G.mem_edgeSet.mp (pairEq ▸ e.property)
      have eq : (⟨s(y.val,w.val),h⟩ : G.edgeSet)=e := Subtype.ext pairEq.symm
      let z : N y := ⟨w,mem_filter.mpr ⟨mem_univ _,h,eq ▸ no,eq ▸ fail.2⟩⟩
      have bad : R.edge e=some (g y z).val := (congrArg R.edge eq).symm.trans (paint y z).1
      rw [empty] at bad
      contradiction
    · intro h
      have off : e∉S := fun he => by
        obtain ⟨na,nb,np⟩ := excluded _ he
        exact h.elim (fun h => h.elim na nb) (fun ⟨i,hi⟩ => np i hi)
      rw [out _ off]
      exact h.elim (core e) (fun ⟨i,hi⟩ => path i e hi)
  · intro e v i he hv
    rcases source e i he with old|⟨y,w,eq,rfl⟩
    · exact safe _ _ _ old hv
    · change v∈e.val at hv
      rw [eq] at hv
      rcases Sym2.mem_iff.mp hv with h|h
      · exact h ▸ (mem_filter.mp (mem_sdiff.mp (g y w).property).1).1
      · exact h ▸ (mem_filter.mp (not_not.mp (fun no => (paint y w).2 (mem_union_left _ (mem_compl.mpr no))))).1
  · intro j v c touch ic
    obtain ⟨pc,was⟩ := mem_filter.mp (allowed j v c touch ic)
    refine ⟨pc,(free v c).mpr ⟨was,?_⟩⟩
    intro y w hv same
    have res : c∈reservations cross v := mem_filter.mpr ⟨mem_univ _,j,touch,ic⟩
    rcases Sym2.mem_iff.mp hv with h|h
    · exact (mem_sdiff.mp (g y w).property).2 (h ▸ same ▸ res)
    · exact (paint y w).2 (mem_union_right _ (h ▸ same ▸ res))
  · intro e i he
    exact (source e i he).imp_right (fun ⟨y,w,eq,_⟩ => ⟨y.val,y.property,eq ▸ Sym2.mem_mk_left _ _⟩)
end Conformability.CrossingSelection
