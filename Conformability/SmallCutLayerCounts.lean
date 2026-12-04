import Conformability.Hall

/-! Counting the requests remaining after all incomplete crossing stars have been colored. -/

namespace Conformability.BipartiteAuxiliary

open Finset
open scoped Classical

variable {I A C : Type*} [Fintype I] [Fintype A] [Fintype C]
variable (N : I → Finset A) (P : I → Finset C) (B : A → Finset C) (f : ∀ i,N i ≃ P i)

def starHit (a : A) (c : C) : Prop := ∃ i, ∃ h : a∈N i,(f i ⟨a,h⟩).val=c

noncomputable def lastRequests (a : A) : Finset C := (B a ∪ univ.filter (starHit N P f a))ᶜ

omit [Fintype A] in
private theorem row_star_count (a : A)
    (distinct : ∀ i j (x : N i) (y : N j), i≠j → x.val=y.val → (f i x).val ≠ (f j y).val) :
    (univ.filter (starHit N P f a)).card=(univ.filter (fun i => a∈N i)).card := by
  let T := univ.filter (fun i => a∈N i)
  let extract (i : T) : C := (f i.val ⟨a,(mem_filter.mp i.property).2⟩).val
  have inj : Function.Injective extract := by
    rintro ⟨i,hi⟩ ⟨j,hj⟩ eq
    apply Subtype.ext
    by_contra ne
    exact distinct i j _ _ ne rfl eq
  have eq : univ.image extract=univ.filter (starHit N P f a) := by
    ext c
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,i.val,(mem_filter.mp i.property).2,rfl⟩
    · intro h
      obtain ⟨i,hi,e⟩ := (mem_filter.mp h).2
      exact mem_image.mpr ⟨⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩,mem_univ _,e⟩
  rw [← eq,card_image_of_injective _ inj,card_univ,Fintype.card_coe]

omit [Fintype C] in
private theorem column_star_count (c : C)
    (distinct : ∀ i j (x : N i) (y : N j), i≠j → x.val=y.val → (f i x).val ≠ (f j y).val) :
    (univ.filter (fun a => starHit N P f a c)).card=(univ.filter (fun i => c∈P i)).card := by
  let T := univ.filter (fun i => c∈P i)
  let get (i : T) : N i.val := (f i.val).symm ⟨c,(mem_filter.mp i.property).2⟩
  let extract (i : T) : A := (get i).val
  have spec (i : T) : (f i.val (get i)).val=c := congrArg Subtype.val ((f i.val).apply_symm_apply _)
  have inj : Function.Injective extract := by
    intro i j eq
    apply Subtype.ext
    by_contra ne
    exact distinct i.val j.val (get i) (get j) ne eq ((spec i).trans (spec j).symm)
  have eq : univ.image extract=univ.filter (fun a => starHit N P f a c) := by
    ext a
    constructor
    · intro h
      obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact mem_filter.mpr ⟨mem_univ _,i.val,(get i).property,spec i⟩
    · intro h
      obtain ⟨i,hi,e⟩ := (mem_filter.mp h).2
      have ci : c∈P i := e ▸ (f i ⟨a,hi⟩).property
      let t : T := ⟨i,mem_filter.mpr ⟨mem_univ _,ci⟩⟩
      have same : get t=⟨a,hi⟩ := (f i).injective (Subtype.ext ((spec t).trans e.symm))
      exact mem_image.mpr ⟨t,mem_univ _,congrArg Subtype.val same⟩
  rw [← eq,card_image_of_injective _ inj,card_univ,Fintype.card_coe]

/-- Every assigned star removes one request at each of its covered positions
and one from each of its colors. These are exact identities on the physical
positions and color classes. -/
theorem last_request_counts (safe : ∀ i (a : N i),(f i a).val ∉ B a.val)
    (distinct : ∀ i j (x : N i) (y : N j), i≠j → x.val=y.val → (f i x).val ≠ (f j y).val) :
    (∀ a, (lastRequests N P B f a).card+(B a).card+(univ.filter (fun i => a∈N i)).card=Fintype.card C) ∧
      ∀ c,(univ.filter (fun a => c∈lastRequests N P B f a)).card+
        (univ.filter (fun a => c∈B a)).card+(univ.filter (fun i => c∈P i)).card=Fintype.card A := by
  have separate (a c) (h : starHit N P f a c) : c ∉ B a := by
    obtain ⟨i,hi,rfl⟩ := h
    exact safe i ⟨a,hi⟩
  constructor
  · intro a
    let S := univ.filter (starHit N P f a)
    have dis : Disjoint (B a) S := Finset.disjoint_left.mpr (fun c hc h => separate a c (mem_filter.mp h).2 hc)
    have num := card_compl_add_card (B a ∪ S)
    rw [card_union_of_disjoint dis] at num
    have bound := row_star_count N P f a distinct
    change S.card=_ at bound
    change (B a ∪ S)ᶜ.card+_+_ = _
    omega
  · intro c
    let S := univ.filter (fun a => c∈B a)
    let T := univ.filter (fun a => starHit N P f a c)
    have dis : Disjoint S T := Finset.disjoint_left.mpr (fun a h h' =>
      separate a c (mem_filter.mp h').2 (mem_filter.mp h).2)
    have eq : univ.filter (fun a => c∈lastRequests N P B f a)=(S ∪ T)ᶜ := by
      ext a; simp [S,T,lastRequests]
    have num := card_compl_add_card (S ∪ T)
    rw [card_union_of_disjoint dis] at num
    have bound := column_star_count N P f c distinct
    change T.card=_ at bound
    rw [eq]
    change (S ∪ T)ᶜ.card+S.card+_ = _
    omega

end Conformability.BipartiteAuxiliary
