import Conformability.Hall
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! The boundary and private edge extension of Lemma 5.1. -/

namespace Conformability

open Finset
open scoped Classical

variable {E C U : Type*} [Fintype E] [Fintype C]

/-- Every prescribed color is used once globally, and no edge receives its inner vertex color. -/
structure BoundaryAssignment (inner : E → C) (I : Finset C) (label : E → C) : Prop where
  inj : Function.Injective label
  mem : ∀ e, label e ∈ I
  onto : ∀ i ∈ I, ∃ e, label e = i
  proper : ∀ e, label e ≠ inner e

private theorem matchBoundary (inner : E → C) (I : Finset C) (size : I.card = Fintype.card E)
    (allows : ∀ i ∈ I, ∃ e, inner e ≠ i) :
    ∃ label, BoundaryAssignment inner I label := by
  classical
  let row (i : I) := univ.filter (fun e => inner e ≠ i.val)
  have hall (T : Finset I) : T.card ≤ (T.biUnion row).card := by
    by_cases small : T.card ≤ 1
    · by_cases emp : T = ∅
      · simp [emp]
      have h := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
      obtain ⟨i,hi⟩ := card_eq_one.mp (by omega : T.card = 1)
      obtain ⟨e,he⟩ := allows i.val i.property
      have hr : (row i).Nonempty := ⟨e, mem_filter.mpr ⟨mem_univ _,he⟩⟩
      simpa [hi] using card_pos.mpr hr
    · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < T.card)
      have full : T.biUnion row = univ := by
        apply eq_univ_of_forall
        intro e
        by_cases h : inner e = i.val
        · exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,
            fun eq => hij (Subtype.ext (h.symm.trans eq))⟩⟩
        · exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      simpa [full, ← size] using (card_le_univ T)
  obtain ⟨f,hf,hr⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  let equiv : I ≃ E := Equiv.ofBijective f
    ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf,by simpa using size⟩)
  refine ⟨fun e => (equiv.symm e).val, Subtype.val_injective.comp equiv.symm.injective,
    fun e => (equiv.symm e).property, ?_, ?_⟩
  · intro i hi
    exact ⟨equiv ⟨i,hi⟩, by simp⟩
  · intro e
    have h := (mem_filter.mp (hr (equiv.symm e))).2
    change inner (equiv (equiv.symm e)) ≠ (equiv.symm e).val at h
    simpa using Ne.symm h

private noncomputable def boundaryFiber (ext : E → Option U) (u : U) : Finset E :=
  univ.filter (fun e => ext e = some u)

private noncomputable def crossingEdges (ext : E → Option U) : Finset E :=
  univ.filter (fun e => (ext e).isSome)

private theorem fiber_mem {ext : E → Option U} {u : U} {e : E} :
    e ∈ boundaryFiber ext u ↔ ext e = some u := by simp [boundaryFiber]

private theorem fiber_cross (ext : E → Option U) (u : U) :
    boundaryFiber ext u ⊆ crossingEdges ext := by
  intro e he
  simp [crossingEdges, fiber_mem.mp he]

private theorem disjointFiber (ext : E → Option U) {u v : U} (h : u ≠ v) :
    Disjoint (boundaryFiber ext u) (boundaryFiber ext v) := by
  refine disjoint_left.mpr fun _ hu hv => ?_
  exact h (Option.some.inj ((fiber_mem.mp hu).symm.trans (fiber_mem.mp hv)))

private noncomputable def exteriorPalette (inner label : E → C)
    (ext : E → Option U) (u : U) : Finset C :=
  univ \ (((boundaryFiber ext u).image inner) ∪ ((boundaryFiber ext u).image label))

private theorem palette_count (inner label : E → C) (ext : E → Option U) (u : U) :
    Fintype.card C ≤ (exteriorPalette inner label ext u).card +
      2 * (boundaryFiber ext u).card := by
  classical
  let F := boundaryFiber ext u
  have h := card_union_le (F.image inner) (F.image label)
  have h₁ : (F.image inner).card ≤ F.card := card_image_le
  have h₂ : (F.image label).card ≤ F.card := card_image_le
  have h₃ := card_le_univ (F.image inner ∪ F.image label)
  change _ ≤ (univ \ (F.image inner ∪ F.image label)).card + 2 * F.card
  rw [card_sdiff_of_subset (subset_univ _), card_univ]
  omega

private theorem colorExterior [Fintype U] (inner label : E → C) (ext : E → Option U)
    (size : Fintype.card U ≤ Fintype.card C)
    (bound : (crossingEdges ext).card + 2 ≤ Fintype.card C)
    (nonempty : ∀ u, (exteriorPalette inner label ext u).Nonempty) :
    ∃ vertex : U ↪ C, ∀ u, vertex u ∈ exteriorPalette inner label ext u := by
  classical
  let row := exteriorPalette inner label ext
  let d (u : U) := (boundaryFiber ext u).card
  have hall (T : Finset U) : T.card ≤ (T.biUnion row).card := by
    by_cases empty : T = ∅
    · simp [empty]
    have ne := nonempty_iff_ne_empty.mpr empty
    obtain ⟨u,hu,hmin⟩ := exists_min_image T d ne
    have sub : row u ⊆ T.biUnion row := fun c hc => mem_biUnion.mpr ⟨u,hu,hc⟩
    apply le_trans _ (card_le_card sub)
    by_cases single : T.card ≤ 1
    · exact single.trans (card_pos.mpr (nonempty u))
    by_cases zero : d u = 0
    · have hF : boundaryFiber ext u = ∅ := card_eq_zero.mp zero
      have hr : row u = univ := by simp [row, exteriorPalette,hF]
      rw [hr,card_univ]
      exact (card_le_univ _).trans size
    have unionBound : T.biUnion (boundaryFiber ext) ⊆ crossingEdges ext := by
      intro e he
      obtain ⟨v,_,hv⟩ := mem_biUnion.mp he
      exact fiber_cross ext v hv
    have dis : (T : Set U).PairwiseDisjoint (boundaryFiber ext) :=
      fun _ _ _ _ h => disjointFiber ext h
    have sumBound := card_le_card unionBound
    rw [card_biUnion dis] at sumBound
    have least : T.card * d u ≤ ∑ v ∈ T, d v := by
      calc _ = ∑ _v ∈ T, d u := by simp
           _ ≤ _ := sum_le_sum (fun v hv => hmin v hv)
    have numeric : 2 * d u + T.card ≤ T.card * d u + 2 := by
      obtain ⟨a,ha⟩ : ∃ a, T.card = a + 2 := ⟨T.card - 2,by omega⟩
      obtain ⟨b,hb⟩ : ∃ b, d u = b + 1 := ⟨d u - 1,by omega⟩
      rw [ha,hb]
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one]
      omega
    have pc := palette_count inner label ext u
    change Fintype.card C ≤ (row u).card + 2 * d u at pc
    change ∑ v ∈ T, d v ≤ _ at sumBound
    omega
  obtain ⟨f,hf,ha⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨⟨f,hf⟩,ha⟩

private theorem matchBoundaryWithFixed (inner : E → C) (I : Finset C)
    (size : I.card = Fintype.card E) (f : E) (c : C) (hc : c ∈ I)
    (hf : inner f ≠ c) (allows : ∀ j ∈ I, j ≠ c → ∃ e, e ≠ f ∧ inner e ≠ j) :
    ∃ label, BoundaryAssignment inner I label ∧ label f = c := by
  classical
  let R := {e : E // e ≠ f}
  have size' : (I.erase c).card = Fintype.card R := by
    change (I.erase c).card = Fintype.card {e : E // ¬ e = f}
    rw [card_erase_of_mem hc,Fintype.card_subtype_compl,size]
    simp
  obtain ⟨rest,hr⟩ := matchBoundary (fun e : R => inner e.val) (I.erase c) size' (by
    intro j hj
    obtain ⟨e,he,hj'⟩ := allows j (mem_erase.mp hj).2 (mem_erase.mp hj).1
    exact ⟨⟨e,he⟩,hj'⟩)
  let label (e : E) := if h : e = f then c else rest ⟨e,h⟩
  have diff (e : R) : rest e ≠ c := (mem_erase.mp (hr.mem e)).1
  refine ⟨label, ⟨?_,?_,?_,?_⟩, by simp [label]⟩
  · intro a b eq
    by_cases ha : a = f <;> by_cases hb : b = f
    · exact ha.trans hb.symm
    · simp [label,ha,hb] at eq
      exact (diff ⟨b,hb⟩ eq.symm).elim
    · simp [label,ha,hb] at eq
      exact (diff ⟨a,ha⟩ eq).elim
    · exact congrArg Subtype.val (hr.inj (by simpa [label,ha,hb] using eq :
        rest ⟨a,ha⟩ = rest ⟨b,hb⟩))
  · intro e
    by_cases he : e = f
    · simpa [label,he] using hc
    · simpa [label,he] using (mem_erase.mp (hr.mem ⟨e,he⟩)).2
  · intro j hj
    by_cases he : j = c
    · exact ⟨f,by simp [label,he]⟩
    obtain ⟨e,hj'⟩ := hr.onto j (mem_erase.mpr ⟨he,hj⟩)
    exact ⟨e.val,by simpa [label,e.property] using hj'⟩
  · intro e
    by_cases he : e = f
    · simpa [label,he] using hf.symm
    · simpa [label,he] using hr.proper ⟨e,he⟩

private theorem palette_mem {inner label : E → C} {ext : E → Option U} {u : U} {c : C} :
    c ∈ exteriorPalette inner label ext u ↔
      ∀ e, ext e = some u → c ≠ inner e ∧ c ≠ label e := by
  classical
  simp only [exteriorPalette,mem_sdiff,mem_univ,true_and,mem_union,mem_image,fiber_mem]
  grind

/-- Lemma 5.1 in incidence form. An edge ending at `none` has its own private leaf.
Every edge between the two original shores is represented once by an edge ending at
its exterior vertex. The injection colors all exterior vertices distinctly. -/
theorem boundary_extension_iff [Fintype U] (inner : E → C) (ext : E → Option U)
    (I : Finset C) (size : I.card = Fintype.card E)
    (exteriorSize : Fintype.card U ≤ Fintype.card C)
    (cut : (univ.filter (fun e => (ext e).isSome)).card + 2 ≤ Fintype.card C)
    (allows : ∀ i ∈ I, ∃ e, inner e ≠ i) :
    (∃ (label : E → C) (vertex : U ↪ C), BoundaryAssignment inner I label ∧
      ∀ e u, ext e = some u → vertex u ≠ inner e ∧ vertex u ≠ label e) ↔
    ∀ u, (∀ e, ext e = some u) → ∃ c, c ∉ I ∧ ∀ e, ext e = some u → c ≠ inner e := by
  classical
  constructor
  · rintro ⟨label,vertex,assignment,proper⟩ u all
    refine ⟨vertex u, ?_, fun e he => (proper e u he).1⟩
    intro hi
    obtain ⟨e,he⟩ := assignment.onto (vertex u) hi
    exact (proper e u (all e)).2 he.symm
  intro stars
  change (crossingEdges ext).card + 2 ≤ Fintype.card C at cut
  have finish (label : E → C) (assignment : BoundaryAssignment inner I label)
      (nonempty : ∀ u, (exteriorPalette inner label ext u).Nonempty) :
      ∃ (label : E → C) (vertex : U ↪ C), BoundaryAssignment inner I label ∧
        ∀ e u, ext e = some u → vertex u ≠ inner e ∧ vertex u ≠ label e := by
    obtain ⟨vert,hv⟩ := colorExterior inner label ext exteriorSize cut nonempty
    exact ⟨label,vert,assignment,fun e u h => palette_mem.mp (hv u) e h⟩
  obtain ⟨label,assignment⟩ := matchBoundary inner I size allows
  by_cases allGood : ∀ u, (exteriorPalette inner label ext u).Nonempty
  · exact finish label assignment allGood
  push Not at allGood
  obtain ⟨u,bad⟩ := allGood
  let F := boundaryFiber ext u
  have blocked (c : C) : c ∈ F.image inner ∪ F.image label := by
    by_contra h
    have hc : c ∈ exteriorPalette inner label ext u := mem_sdiff.mpr ⟨mem_univ _,h⟩
    simp [bad] at hc
  have full : F.image inner ∪ F.image label = univ := eq_univ_of_forall blocked
  have cover := card_union_le (F.image inner) (F.image label)
  rw [full,card_univ] at cover
  have innBound : (F.image inner).card ≤ F.card := card_image_le
  have edgeBound : (F.image label).card ≤ F.card := card_image_le
  have crossBound := card_le_card (fiber_cross ext u)
  change F.card ≤ _ at crossBound
  have outside : ∃ f, ext f ≠ some u := by
    by_contra! h
    obtain ⟨c,hc,free⟩ := stars u h
    obtain ⟨e,_,he⟩ | ⟨e,_,he⟩ := (mem_union.mp (blocked c)).imp mem_image.mp mem_image.mp
    · exact free e (h e) he.symm
    · exact hc (he ▸ assignment.mem e)
  obtain ⟨f,hf⟩ := outside
  have enough : (F.image inner ∪ {inner f}).card < (univ : Finset C).card := by
    have h := card_union_le (F.image inner) ({inner f} : Finset C)
    simp only [card_singleton] at h
    rw [card_univ]
    omega
  obtain ⟨c,_,absent⟩ := exists_mem_notMem_of_card_lt_card enough
  have innerFree : c ∉ F.image inner := fun h => absent (mem_union_left _ h)
  have allowedF : inner f ≠ c := by
    intro h
    exact absent (mem_union_right _ (mem_singleton.mpr h.symm))
  obtain ⟨e,_,he⟩ := mem_image.mp ((mem_union.mp (blocked c)).resolve_left innerFree)
  have inI : c ∈ I := he ▸ assignment.mem e
  have diverse (j : C) : ∃ e ∈ F, inner e ≠ j := by
    by_contra! h
    have sub : F.image inner ⊆ {j} := by
      rintro _ he
      obtain ⟨e,hF,rfl⟩ := mem_image.mp he
      exact mem_singleton.mpr (h e hF)
    have small := card_le_card sub
    simp only [card_singleton] at small
    omega
  obtain ⟨fresh,good,forced⟩ := matchBoundaryWithFixed inner I size f c inI allowedF (by
    intro j _ _
    obtain ⟨e,hF,hj⟩ := diverse j
    exact ⟨e,fun eq => hf (eq ▸ (fiber_mem.mp hF)),hj⟩)
  apply finish fresh good
  intro v
  by_cases same : v = u
  · subst v
    refine ⟨c,palette_mem.mpr fun e hu => ⟨?_,?_⟩⟩
    · intro h
      exact innerFree (mem_image.mpr ⟨e,fiber_mem.mpr hu,h.symm⟩)
    · intro h
      exact hf ((good.inj (forced.trans h)) ▸ hu)
  · have dis := disjointFiber ext same
    have sub : boundaryFiber ext v ∪ F ⊆ crossingEdges ext :=
      union_subset (fiber_cross ext v) (fiber_cross ext u)
    have sum := card_le_card sub
    rw [card_union_of_disjoint dis] at sum
    change (boundaryFiber ext v).card + F.card ≤ _ at sum
    have count := palette_count inner fresh ext v
    apply card_pos.mp
    omega

section Graph

variable {S P : Type*}

/-- Every actual edge between the inner shore and the exterior has a unique orientation. -/
abbrev CrossingAt (G : SimpleGraph (S ⊕ U)) :=
  {p : S × U // G.Adj (Sum.inl p.1) (Sum.inr p.2)}

/-- `P` indexes the private leaves, one edge per leaf. -/
abbrev BoundaryWithLeaves (G : SimpleGraph (S ⊕ U)) (P : Type*) := CrossingAt G ⊕ P

def boundaryInner {G : SimpleGraph (S ⊕ U)} (privateAt : P → S) :
    BoundaryWithLeaves G P → S := Sum.elim (fun p => p.val.1) privateAt

def boundaryOuter {G : SimpleGraph (S ⊕ U)} :
    BoundaryWithLeaves G P → Option U := Sum.elim (fun p => some p.val.2) (fun _ => none)

/-- Lemma 5.1 for a graph on two shores, with any number of private leaves attached at each
inner vertex. The result extends the given proper inner coloring to the actual entire graph,
colors all exterior vertices distinctly, and assigns the prescribed colors bijectively to
the edges of the cut and to the private edges. -/
theorem graph_boundary_extension_iff [Fintype S] [Fintype U] [Fintype P]
    (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (privateAt : P → S)
    (given : (G.comap (Sum.inl : S → S ⊕ U)).Coloring C)
    (I : Finset C) (size : I.card = Fintype.card (BoundaryWithLeaves G P))
    (exteriorSize : Fintype.card U ≤ Fintype.card C)
    (cut : Fintype.card (CrossingAt G) + 2 ≤ Fintype.card C)
    (allows : ∀ i ∈ I, ∃ e : BoundaryWithLeaves G P, given (boundaryInner privateAt e) ≠ i) :
    (∃ (col : G.Coloring C) (label : BoundaryWithLeaves G P → C),
      (∀ s, col (.inl s) = given s) ∧ Function.Injective (fun u => col (.inr u)) ∧
      BoundaryAssignment (fun e => given (boundaryInner privateAt e)) I label ∧
      ∀ p : CrossingAt G, label (.inl p) ≠ col (.inr p.val.2)) ↔
    ∀ u, (univ.filter (fun e : BoundaryWithLeaves G P => boundaryOuter e = some u)).card =
      Fintype.card (BoundaryWithLeaves G P) →
      ∃ c, c ∉ I ∧ ∀ s, G.Adj (.inl s) (.inr u) → c ≠ given s := by
  classical
  let outer : BoundaryWithLeaves G P → Option U := boundaryOuter
  let inner : BoundaryWithLeaves G P → C := fun e => given (boundaryInner privateAt e)
  have hit (u : U) : (univ.filter (fun e => outer e = some u)).card =
      Fintype.card (BoundaryWithLeaves G P) ↔ ∀ e, outer e = some u := by
    rw [card_eq_iff_eq_univ]
    simp
  constructor
  · rintro ⟨col,label,agrees,_,a,proper⟩ u allHit
    refine ⟨col (.inr u),?_,fun s hs => ?_⟩
    · intro hi
      obtain ⟨e,he⟩ := a.onto _ hi
      have hu := (hit u).mp allHit e
      cases e with
      | inl p =>
        have hu' : p.val.2 = u := Option.some.inj hu
        exact proper p (hu' ▸ he)
      | inr p => cases hu
    · rw [← agrees s]
      exact (col.valid hs).symm
  intro stars
  have crossEq : univ.filter (fun e => (outer e).isSome) =
      univ.image (Sum.inl : CrossingAt G → BoundaryWithLeaves G P) := by
    ext e
    cases e <;> simp [outer,boundaryOuter]
  have bound : (univ.filter (fun e => (outer e).isSome)).card + 2 ≤ Fintype.card C := by
    rw [crossEq,card_image_of_injective _ Sum.inl_injective,card_univ]
    exact cut
  obtain ⟨label,vertex,a,proper⟩ := (boundary_extension_iff inner outer I size exteriorSize
    bound allows).mpr (by
      intro u h
      obtain ⟨c,hc,free⟩ := stars u ((hit u).mpr h)
      refine ⟨c,hc,?_⟩
      intro e he
      cases e with
      | inl p =>
        have eq : p.val.2 = u := Option.some.inj he
        exact free p.val.1 (eq ▸ p.property)
      | inr p => cases he)
  have crossing (s : S) (u : U) (h : G.Adj (.inl s) (.inr u)) : given s ≠ vertex u :=
    (proper (.inl ⟨(s,u),h⟩) u rfl).1.symm
  let col : G.Coloring C := SimpleGraph.Coloring.mk (Sum.elim given vertex) (by
    intro x y h
    cases x with
    | inl s =>
      cases y with
      | inl t => exact given.valid h
      | inr u => exact crossing s u h
    | inr u =>
      cases y with
      | inl s => exact (crossing s u h.symm).symm
      | inr v => exact fun he => G.ne_of_adj h (congrArg Sum.inr (vertex.injective he)))
  exact ⟨col,label,fun _ => rfl,vertex.injective,a,fun p => (proper (.inl p) _ rfl).2.symm⟩

end Graph

end Conformability
