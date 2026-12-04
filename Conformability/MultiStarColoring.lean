import Conformability.RestrictedCenterEdges

/-! The multi-star list-coloring theorem, Lemma 3.3. -/

namespace Conformability

open Finset SimpleGraph ListEdgeColoring
open scoped Classical

variable {V C : Type*} [Fintype V]

/-- Every previously used copy of a fixed color at a leaf can be charged to a
different center, by properness at the centers. -/
private theorem previous_color_at_leaves {K : SimpleGraph V} {P : V → Finset C}
    (p : ListEdgeColoring K P) (U N : Finset V) (neigh : ∀ w ∈ N, K.neighborFinset w ⊆ U)
    (c : C) : (univ.filter (fun w : N => c ∈ p.used w.val)).card ≤ U.card := by
  classical
  let bad := univ.filter (fun w : N => c ∈ p.used w.val)
  have charged (w : bad) : ∃ v, K.Adj w.val.val v ∧ p.label w.val.val v = c := by
    obtain ⟨v,hv,eq⟩ := mem_image.mp (mem_filter.mp w.property).2
    exact ⟨v,(K.mem_neighborFinset _ _).mp hv,eq⟩
  choose dest hd using charged
  let f (w : bad) : U :=
    ⟨dest w,neigh w.val.val w.val.property ((K.mem_neighborFinset _ _).mpr (hd w).1)⟩
  have inj : Function.Injective f := by
    intro a b eq
    have same : dest a = dest b := congrArg Subtype.val eq
    apply Subtype.ext
    apply Subtype.ext
    apply p.proper (dest a) a.val.val b.val.val (hd a).1.symm (same.symm ▸ (hd b).1.symm)
    calc
      p.label (dest a) a.val.val = c := (p.symm _ _).trans (hd a).2
      _ = p.label (dest a) b.val.val := same.symm ▸ ((p.symm _ _).trans (hd b).2).symm
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f inj

private theorem omitted_at_leaves (P : V → Finset C) (N : Finset V) (c : C) :
    (univ.filter (fun w : N => c ∉ P w.val)).card ≤ (univ.filter (fun w : V => c ∉ P w)).card := by
  classical
  apply card_le_card_of_injOn Subtype.val
  · intro w hw
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hw).2⟩
  · exact Subtype.val_injective.injOn

private def stagedCenters (G : SimpleGraph V) (X U A : Finset V) :=
  (touchingCenters G X ⊔ insideCenters G U) ⊔ touchingCenters G A

omit [Fintype V] in
private theorem staged_le {G : SimpleGraph V} {X U A : Finset V} : stagedCenters G X U A ≤ G := by
  intro x y h
  rcases h with (old | both) | prior
  · exact old.1
  · exact both.1
  · exact prior.1

omit [Fintype V] in
private theorem insert_stage (G : SimpleGraph V) (X U A : Finset V) (v : V)
    (N : Finset V) (hn : ∀ w, w ∈ N ↔ G.Adj v w ∧ ¬ (stagedCenters G X U A).Adj v w) :
    stagedCenters G X U A ⊔ starOn v N = stagedCenters G X U (insert v A) := by
  classical
  ext x y
  constructor
  · rintro (old | star)
    · rcases old with init | added
      · exact .inl init
      · exact .inr ⟨added.1,added.2.imp (mem_insert_of_mem ·) (mem_insert_of_mem ·)⟩
    · rcases star.2 with ⟨rfl,mem⟩ | ⟨rfl,mem⟩
      · exact .inr ⟨((hn _).mp mem).1,.inl (mem_insert_self _ _)⟩
      · exact .inr ⟨((hn _).mp mem).1.symm,.inr (mem_insert_self _ _)⟩
  · rintro (init | added)
    · exact .inl (.inl init)
    · by_cases old : (stagedCenters G X U A).Adj x y
      · exact .inl old
      rcases added.2 with left | right
      · rcases mem_insert.mp left with rfl | prior
        · exact .inr ⟨added.1.ne,.inl ⟨rfl,(hn _).mpr ⟨added.1,old⟩⟩⟩
        · exact .inl (.inr ⟨added.1,.inl prior⟩)
      · rcases mem_insert.mp right with rfl | prior
        · exact .inr ⟨added.1.ne,.inr ⟨rfl,(hn _).mpr ⟨added.1.symm,fun a => old a.symm⟩⟩⟩
        · exact .inl (.inr ⟨added.1,.inr prior⟩)

/-- Lemma 3.3. Every graph edge having a specified center as an endpoint receives
a color in both endpoint lists. Incident edges at any vertex have distinct colors. -/
theorem color_edges_touching_centers [Fintype C] {G : SimpleGraph V} {P : V → Finset C} {b : V → ℕ} {U : Finset V}
    (h : StarPaletteHypotheses G P b U) : Nonempty (ListEdgeColoring (touchingCenters G U) P) := by
  classical
  have : Nonempty C := Fintype.card_pos_iff.mp (by have := h.room; omega)
  let X := severeCenters C b
  have xu : X ⊆ U := by
    intro w hw
    have sw : Fintype.card C/2 < b w := (mem_filter.mp hw).2
    exact h.large w (by omega)
  have staged (A : Finset V) (au : A ⊆ U) : Nonempty (ListEdgeColoring (stagedCenters G X U A) P) := by
    induction A using Finset.induction_on with
    | empty =>
      have empty : touchingCenters G (∅ : Finset V) = ⊥ := by ext a z; simp [touchingCenters]
      simpa only [stagedCenters,empty,sup_bot_eq] using color_internal_centers h
    | @insert v A va ih =>
      have vu := au (mem_insert_self v A)
      have au' : A ⊆ U := fun w hw => au (mem_insert_of_mem hw)
      let K := stagedCenters G X U A
      obtain ⟨p⟩ := ih au'
      let N := G.neighborFinset v \ K.neighborFinset v
      have hn (w : V) : w ∈ N ↔ G.Adj v w ∧ ¬K.Adj v w := by simp [N]
      have join := insert_stage G X U A v N hn
      by_cases sv : v ∈ X
      · have ns : N = ∅ := eq_empty_iff_forall_notMem.mpr (by
          intro w hw
          have pair := (hn w).mp hw
          exact pair.2 (.inl (.inl ⟨pair.1,.inl sv⟩)))
        have null : starOn v N = ⊥ := by ext a z; simp [starOn,ns]
        rw [null,sup_bot_eq] at join
        exact join ▸ ⟨p⟩
      have mild : b v ≤ Fintype.card C/2 :=
        Nat.le_of_not_gt (fun too => sv (mem_filter.mpr ⟨mem_univ _,too⟩))
      have outside (w : V) (mem : w ∈ N) : w ∉ U := by
        intro wu
        have pair := (hn w).mp mem
        exact pair.2 (.inl (.inr ⟨pair.1,vu,wu⟩))
      have oldNeighbors (s : V) (sx : s ∉ X) (sa : s ∉ A) : K.neighborFinset s ⊆ U := by
        intro w mem
        rcases (K.mem_neighborFinset _ _).mp mem with (severe | inner) | prior
        · exact xu (severe.2.resolve_left sx)
        · exact inner.2.2
        · exact au' (prior.2.resolve_left sa)
      have leafNeighbors (w : V) (mem : w ∈ N) : K.neighborFinset w ⊆ U :=
        oldNeighbors w (fun z => outside w mem (xu z)) (fun z => outside w mem (au' z))
      let B := p.free v
      let row (w : N) := restrictedRows B (p.free w.val)
      have kc (s : V) : (K.neighborFinset s).card = K.degree s := K.card_neighborFinset_eq_degree s
      have gb : (G.neighborFinset v).card = G.degree v := G.card_neighborFinset_eq_degree v
      have dcenter : K.degree v ≤ U.card := (kc v).symm ▸ card_le_card (oldNeighbors v sv va)
      have freecard : B.card = (P v).card - K.degree v := p.free_card v
      have cardN : N.card = G.degree v - K.degree v := by
        rw [show N = G.neighborFinset v \ K.neighborFinset v from rfl,card_sdiff_of_subset,gb,kc]
        intro w hw
        exact (G.mem_neighborFinset v w).mpr (staged_le ((K.mem_neighborFinset v w).mp hw))
      obtain ⟨f,ok⟩ := hall_of_bounded_omissions row (1+Fintype.card C/8+U.card) (Fintype.card C/8+U.card)
        (by rw [Fintype.card_coe,Fintype.card_coe,freecard,cardN]; exact Nat.sub_le_sub_right (h.enough v) _)
        (by
          intro w
          rw [Fintype.card_coe]
          apply (restricted_rows_missing B (p.free w.val)).trans
          rw [p.free_card]
          change Fintype.card C - ((P w.val).card - K.degree w.val) ≤ _
          have du : K.degree w.val ≤ U.card := (kc w.val).symm ▸ card_le_card (leafNeighbors w.val w.property)
          have low : b w.val ≤ Fintype.card C/8 := Nat.le_of_not_gt (fun z => outside w.val w.property (h.large _ z))
          have := h.missing w.val
          omega)
        (by
          intro c
          let old := univ.filter (fun w : N => c.val ∈ p.used w.val)
          let absent := univ.filter (fun w : N => c.val ∉ P w.val)
          have cover : (univ.filter (fun w : N => c ∉ row w)) ⊆ absent ∪ old := by
            intro w hw
            have no := (mem_filter.mp hw).2
            by_cases allowed : c.val ∈ P w.val
            · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
              by_contra unused
              exact no (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨allowed,unused⟩⟩)
            · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,allowed⟩)
          exact (card_le_card cover).trans ((card_union_le absent old).trans (Nat.add_le_add
            ((omitted_at_leaves P N c.val).trans (h.columns c.val)) (previous_color_at_leaves p U N leafNeighbors c.val))))
        (by
          rw [Fintype.card_coe,freecard]
          have := h.missing v
          have := h.room
          omega)
      let enc : N ↪ C := f.trans ⟨Subtype.val,Subtype.val_injective⟩
      obtain ⟨q,_,_⟩ := p.extend_star v N (fun w hw => ((hn w).mp hw).2) enc
        (fun w => (f w).property) (fun w => (mem_filter.mp (ok w)).2)
      exact join ▸ ⟨q⟩
  have eq : stagedCenters G X U U = touchingCenters G U := by
    ext a z
    constructor
    · rintro ((old | inner) | added)
      · exact ⟨old.1,old.2.imp (@xu _) (@xu _)⟩
      · exact ⟨inner.1,.inl inner.2.1⟩
      · exact added
    · exact Or.inr
  exact eq ▸ staged U Subset.rfl

end Conformability
