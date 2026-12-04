import Conformability.BoundaryEdgePartition
import Conformability.DirectBoundaryColoring
import Conformability.RemainingBoundaryRequests

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private repr_pair from Conformability.FinishCorePalettes

variable {V C : Type*} [Fintype V] [Fintype C] [dc : DecidableEq C] [Nonempty C] {G : SimpleGraph V} [DecidableRel G.Adj]
  {T : SimpleGraph C} [DecidableRel T.Adj] {A B : Finset V}

set_option maxHeartbeats 900000 in
/-- Color all unreserved internal exceptional edges and all unreserved
direct core edges, leaving only exceptional stars, paths and internal
core edges. Keep the concrete direct-color charges for later switches. -/
theorem early_two_core_boundary (c : G.Coloring C) (P : V → Finset C)
    (Y Z : Finset V) (ab : Disjoint A B) (wy : Disjoint (A∪B) Y) (cover : A∪B∪Y=univ)
    (L : PathLabels T) (cross : T.edgeSet → MarkedCrossing G A B)
    (b : ℕ) (pos : 0<b) (scale : 100*b≤Fintype.card C) (ys : Y.card≤b) (order : A.card+B.card≤3*Fintype.card C)
    (left : ∀ v∈A, (G.neighborFinset v∩B).card≤b) (right : ∀ v∈B, (G.neighborFinset v∩A).card≤b)
    (loads : ∀ v, (univ.filter (fun i => (cross i).path.Touches v)).card≤b) (degree : ∀ i, T.degree i≤3)
    (initial : ∀ i v j, (cross i).path.Touches v → j∈i.val → j∈P v) (avoid : ∀ v i, i∈P v → c v≠i)
    (indep : ∀ x∈Z, ∀ y∈Z, ¬G.Adj x y)
    (omitC : ∀ v∈A∪B, (P v)ᶜ.card≤b) (omitY : ∀ v∈Y, v∉Z → (P v)ᶜ.card≤b)
    (omitH : ∀ v∈Y, (P v)ᶜ.card≤Fintype.card C/2+b) :
    ∃ (Q : PartialTotalColoring G C) (I S : Finset G.edgeSet) (g : I → C) (f : S → C),
      Q.vertex=c ∧ (∀ e, internal A e ∨ internal B e → Q.edge e=none) ∧
      (∀ i e, (cross i).path.Uses e → Q.edge e=none) ∧
      (∀ i v j, (cross i).path.Touches v → j∈i.val → j∈afterBoundary P Q v) ∧
      (∀ e, Q.edge e=none → ¬internal A e → ¬internal B e → (∀ i, ¬(cross i).path.Uses e) →
        ∃ (y : Y) (w : ↥(A∪B)), e.val=s(y.val,w.val)) ∧
      (∀ e v i, Q.edge e=some i → v∈e.val → i∈P v) ∧
      (∀ e i, Q.edge e=some i → (∃ h : e∈I, g ⟨e,h⟩=i) ∨ ∃ h : e∈S, f ⟨e,h⟩=i) ∧
      (∀ (e : I) (v : V), v∈e.val.val → v∈Y) ∧ (∀ (e : S) (v : V), v∈e.val.val → v∈A∪B) ∧
      (∀ v∈Y, edgeLoad I v≤b) ∧ (∀ v∈A∪B, edgeLoad S v≤b) ∧
      ∀ i, (univ.filter (fun e => f e=i)).card≤4*b := by
  classical
  have standard : dc=Classical.decEq C := Subsingleton.elim _ _
  subst dc
  let F (v : V) := (P v)ᶜ∪reservations cross v
  let selected (e : G.edgeSet) := ∃ i, (cross i).path.Uses e
  let I := univ.filter (fun e : G.edgeSet => internal Y e ∧ ¬selected e)
  let S := univ.filter (fun e : G.edgeSet => between A B e ∧ ¬selected e)
  let Q₀ : PartialTotalColoring G C := ⟨c,fun _ => none,by simp,by simp⟩
  have intLoc (e : I) := (mem_filter.mp e.property).2.1
  have dirLoc (e : S) := (mem_filter.mp e.property).2.1
  have allI (e : I) (v) (hv : v∈e.val.val) : v∈Y := intLoc e v hv
  have allS (e : S) (v) (hv : v∈e.val.val) : v∈A∪B := between_ends (dirLoc e) v hv
  have apart (e : G.edgeSet) (hs : e∈S) : e∉I := by
    obtain ⟨v,hv,w,_,eq⟩ := dirLoc ⟨e,hs⟩
    exact fun hi => Finset.disjoint_left.mp wy (mem_union_left _ hv) (allI ⟨e,hi⟩ v (eq ▸ Sym2.mem_mk_left _ _))
  have lc (v) (h : v∈Y) : edgeLoad I v≤b := (edge_load_neighbor_bound I v Y
    (fun e w eq => allI e w (eq ▸ Sym2.mem_mk_right _ _))).trans ((card_le_card inter_subset_right).trans ys)
  have ds := direct_load_from_degrees S A B ab b dirLoc left right
  have rs := (crossing_reservation_bounds L cross b loads degree).1
  have unionB (v) (d : ℕ) (h : (P v)ᶜ.card≤d) : (F v).card≤d+2*b :=
    (card_union_le ..).trans (Nat.add_le_add h (rs v))
  have available (v) (i : C) (h : i∉F v) : i∈P v ∧ i∉reservations cross v :=
    ⟨not_not.mp (fun o => h (mem_union_left _ (mem_compl.mpr o))),fun t => h (mem_union_right _ t)⟩
  have f₀ (v) (i : C) (h : i∉F v) : Q₀.Free v i := ⟨avoid _ _ (available _ _ h).1,by simp [Q₀]⟩
  obtain ⟨Q₁,g,v₁,inside,o₁,free₁⟩ := color_internal_boundary Q₀ I Y Z F b scale pos ys allI indep
    (fun v vy vz => (unionB _ _ (omitY _ vy vz)).trans (by omega))
    (fun v vy => (unionB _ _ (omitH _ vy)).trans (by omega)) (fun _ => rfl) (fun v _ => f₀ v)
  obtain ⟨Q,f,v₂,direct,o₂,cap,_,free₂⟩ := color_direct_boundary Q₁ S A B F b scale pos order dirLoc ds
    (fun v vw => (unionB _ _ (omitC v vw)).trans (by omega))
    (fun e => o₁ _ (apart e.val e.property)) (fun v vw i hi => (free₁ _ _).mpr ⟨f₀ v i hi,
      fun e hv => (Finset.disjoint_left.mp wy vw (allI e v hv)).elim⟩)
  have filledI (e : I) : Q.edge e.val=some (g e) := (o₂ _ (fun h => apart _ h e.property)).trans (inside e).1
  have source (e : G.edgeSet) (i : C) (he : Q.edge e=some i) :
      (∃ h : e∈I, g ⟨e,h⟩=i) ∨ ∃ h : e∈S, f ⟨e,h⟩=i := by
    by_cases h : e∈S
    · exact .inr ⟨h,Option.some.inj ((direct ⟨e,h⟩).1.symm.trans he)⟩
    by_cases k : e∈I
    · exact .inl ⟨k,Option.some.inj ((filledI ⟨e,k⟩).symm.trans he)⟩
    rw [o₂ _ h,o₁ _ k] at he
    contradiction
  have clear (e : G.edgeSet) (is : e∉I) (ss : e∉S) : Q.edge e=none := (o₂ _ ss).trans (o₁ _ is)
  have notCore (e : G.edgeSet) (h : internal A e ∨ internal B e) : e∉I ∧ e∉S := by
    obtain ⟨x,y,eq⟩ := repr_pair e.val
    have mem : x∈e.val := eq ▸ Sym2.mem_mk_left _ _
    have xw : x∈A∪B := h.elim (fun a => mem_union_left _ (a _ mem)) (fun a => mem_union_right _ (a _ mem))
    refine ⟨fun hi => Finset.disjoint_left.mp wy xw (allI ⟨e,hi⟩ x mem),?_⟩
    intro hs
    obtain ⟨a,ha,b,hb,id⟩ := dirLoc ⟨e,hs⟩
    exact h.elim (fun h => Finset.disjoint_left.mp ab (h _ (id ▸ Sym2.mem_mk_right _ _)) hb)
      (fun h => Finset.disjoint_left.mp ab ha (h _ (id ▸ Sym2.mem_mk_left _ _)))
  refine ⟨Q,I,S,g,f,v₂.trans v₁,fun e h => clear e (notCore e h).1 (notCore e h).2,
    fun i e h => clear e (fun hi => (mem_filter.mp hi).2.2 ⟨i,h⟩) (fun hs => (mem_filter.mp hs).2.2 ⟨i,h⟩),?_,?_,?_,
    source,allI,allS,lc,ds,cap⟩
  · intro j v i touch ij
    have pi := initial j v i touch ij
    have r : i∈reservations cross v := mem_filter.mpr ⟨mem_univ _,j,touch,ij⟩
    apply mem_filter.mpr
    refine ⟨pi,(free₂ _ _).mpr ⟨(free₁ _ _).mpr ⟨⟨avoid _ _ pi,by simp [Q₀]⟩,
      fun e ve eq => (inside e).2 v ve (eq ▸ mem_union_right _ r)⟩,
      fun e ve eq => (direct e).2 v ve (eq ▸ mem_union_right _ r)⟩⟩
  · intro e no na nb off
    rcases boundary_edge_partition A B Y cover e with ha|hb|hu|hd|hs
    · exact (na ha).elim
    · exact (nb hb).elim
    · have h : e∈I := mem_filter.mpr ⟨mem_univ _,hu,not_exists.mpr off⟩
      have bad := filledI ⟨e,h⟩
      rw [no] at bad
      contradiction
    · have h : e∈S := mem_filter.mpr ⟨mem_univ _,hd,not_exists.mpr off⟩
      have bad := (direct ⟨e,h⟩).1
      rw [no] at bad
      contradiction
    · obtain ⟨y,hy,w,hw,eq⟩ := hs
      exact ⟨⟨y,hy⟩,⟨w,hw⟩,eq⟩
  · intro e v i he hv
    rcases source e i he with ⟨h,eq⟩|⟨h,eq⟩
    · exact eq ▸ (available v _ ((inside ⟨e,h⟩).2 v hv)).1
    · exact eq ▸ (available v _ ((direct ⟨e,h⟩).2 v hv)).1
end Conformability.CrossingSelection
