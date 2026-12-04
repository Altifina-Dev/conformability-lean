import Conformability.CrossingBoundaryCounts
import Conformability.RemainingBoundaryRequests

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C] [dc : DecidableEq C] {G : SimpleGraph V}
  {T : SimpleGraph C} [DecidableRel T.Adj] {A B : Finset V}

noncomputable def usedAt (S : Finset G.edgeSet) (f : S → C) (v : V) :=
  (univ.filter (fun e : S => v∈e.val.val)).image f

omit [Fintype V] [Fintype C] in
private theorem usedAt_card (S : Finset G.edgeSet) (f : S → C) (v : V) : (usedAt S f v).card≤edgeLoad S v :=
  card_image_le

omit [Fintype V] [Fintype C] in
private theorem mem_usedAt {S : Finset G.edgeSet} {f : S → C} {v i} : i∈usedAt S f v ↔ ∃ e : S, v∈e.val.val ∧ f e=i := by
  simp [usedAt]

set_option maxHeartbeats 600000 in
/-- The non-path internal edges and the balanced direct edges leave enough
colors for every exceptional star, including centers missing half the palette. -/
theorem star_hall_budgets (Q : PartialTotalColoring G C) (P : V → Finset C)
    (Y : Finset V) (wy : Disjoint (A∪B) Y) (L : PathLabels T) (cross : T.edgeSet → MarkedCrossing G A B)
    (b : ℕ) (pos : 0<b) (scale : 100*b≤Fintype.card C) (ys : Y.card≤b)
    (loads : ∀ v, (univ.filter (fun i => (cross i).path.Touches v)).card≤b) (degree : ∀ i, T.degree i≤3)
    (I S : Finset G.edgeSet) (g : I → C) (f : S → C)
    (interior : ∀ (e : I) (v : V), v∈e.val.val → v∈Y)
    (exterior : ∀ (e : S) (v : V), v∈e.val.val → v∈A∪B)
    (iLoad : ∀ v∈Y, edgeLoad I v≤b) (sLoad : ∀ v∈A∪B, edgeLoad S v≤b)
    (fLoad : ∀ i, (univ.filter (fun e => f e=i)).card≤4*b)
    (omitC : ∀ v∈A∪B, (P v)ᶜ.card≤b) (omitY : ∀ v∈Y, (P v)ᶜ.card≤Fintype.card C/2+b)
    (omitL : ∀ i, ((A∪B).filter (fun v => i∉P v)).card≤b)
    (avoid : ∀ v i, i∈P v → Q.vertex v≠i)
    (source : ∀ e i, Q.edge e=some i → (∃ h : e∈I, g ⟨e,h⟩=i) ∨ ∃ h : e∈S, f ⟨e,h⟩=i) :
    (∀ v∈A∪B, ((afterBoundary P Q v)ᶜ∪reservations cross v).card≤4*b) ∧
    (∀ i, (univ.filter (fun w : ↥(A∪B) => i∈(afterBoundary P Q w.val)ᶜ∪reservations cross w.val)).card≤9*b+6) ∧
    ∀ y∈Y, 4*b+(9*b+6)+2*Y.card<((afterBoundary P Q y)\reservations cross y).card := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  obtain ⟨rBound,cBound⟩ := crossing_reservation_bounds L cross b loads degree
  have blocked (v) (i : C) (out : i∉afterBoundary P Q v) (vi : i∈P v) :
      ∃ (e : G.edgeSet), v∈e.val ∧ Q.edge e=some i := by
    have nf : ¬Q.Free v i := fun free => out (mem_filter.mpr ⟨vi,free⟩)
    by_contra miss
    exact nf ⟨avoid v i vi,fun e ve eq => miss ⟨e,ve,eq⟩⟩
  have core (v) (vw : v∈A∪B) : (afterBoundary P Q v)ᶜ⊆(P v)ᶜ∪usedAt S f v := by
    intro i hi
    by_cases vi : i∈P v
    · obtain ⟨e,ve,eq⟩ := blocked _ _ (mem_compl.mp hi) vi
      rcases source e i eq with ⟨h,_⟩|⟨h,ie⟩
      · exact (Finset.disjoint_left.mp wy vw (interior ⟨e,h⟩ v ve)).elim
      · exact mem_union_right _ (mem_usedAt.mpr ⟨⟨e,h⟩,ve,ie⟩)
    · exact mem_union_left _ (mem_compl.mpr vi)
  have exceptional (v) (vy : v∈Y) : (afterBoundary P Q v)ᶜ⊆(P v)ᶜ∪usedAt I g v := by
    intro i hi
    by_cases vi : i∈P v
    · obtain ⟨e,ve,eq⟩ := blocked _ _ (mem_compl.mp hi) vi
      rcases source e i eq with ⟨h,ie⟩|⟨h,_⟩
      · exact mem_union_right _ (mem_usedAt.mpr ⟨⟨e,h⟩,ve,ie⟩)
      · exact (Finset.disjoint_left.mp wy (exterior ⟨e,h⟩ v ve) vy).elim
    · exact mem_union_left _ (mem_compl.mpr vi)
  refine ⟨?_,?_,?_⟩
  · intro v vw
    have h := (card_le_card (core _ vw)).trans (card_union_le ..)
    have := (usedAt_card S f v).trans (sLoad v vw)
    have := omitC v vw;have := rBound v;have := card_union_le (afterBoundary P Q v)ᶜ (reservations cross v)
    omega
  · intro i
    let W := A∪B
    let F := univ.filter (fun w : W => i∈(afterBoundary P Q w.val)ᶜ∪reservations cross w.val)
    let K := W.filter (fun v => i∈reservations cross v)
    let I₀ := W.filter (fun v => i∉P v)
    let H := univ.filter (fun v => ∃ e : S, v∈e.val.val ∧ f e=i)
    have sub : F.map (Function.Embedding.subtype (·∈W))⊆I₀∪H∪K := by
      intro v hv
      obtain ⟨w,hw,rfl⟩ := mem_map.mp hv
      rcases mem_union.mp (mem_filter.mp hw).2 with oc|pc
      · rcases mem_union.mp (core w.val w.property oc) with orig|used
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨w.property,mem_compl.mp orig⟩))
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_usedAt.mp used⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨w.property,pc⟩)
    have bound := card_le_card sub
    rw [card_map] at bound
    have us : H.card≤2*(4*b) := vertices_using_color S f i _ (fLoad i)
    have kc : K.card≤6 := cBound i
    have ic : I₀.card≤b := omitL i
    have := card_union_le I₀ H;have := card_union_le (I₀∪H) K
    change F.card≤_;omega
  · intro y hy
    have h := (card_le_card (exceptional _ hy)).trans (card_union_le ..)
    have := (usedAt_card I g y).trans (iLoad y hy)
    have := omitY y hy;have := rBound y
    have size := card_union_le (afterBoundary P Q y)ᶜ (reservations cross y)
    have eq : ((afterBoundary P Q y)\reservations cross y)ᶜ=(afterBoundary P Q y)ᶜ∪reservations cross y := by
      ext l;simp;tauto
    have diff := congrArg Finset.card eq
    rw [card_compl] at diff
    omega
end Conformability.CrossingSelection
