import Conformability.Hall

/-! Applying Hall successively to the incomplete stars of §6 Step 2. -/

namespace Conformability.BipartiteAuxiliary

open Finset
open scoped Classical

private theorem bounded_exclusions {I X : Type*} [Fintype I] [Fintype X] (P : X → Prop)
    (R : I → X → Prop) (one : ∀ i x y, R i x → R i y → x=y) :
    (univ.filter (fun x => P x ∨ ∃ i,R i x)).card ≤ (univ.filter P).card+Fintype.card I := by
  let F (i : I) := univ.filter (R i)
  have eq : univ.filter (fun x => P x ∨ ∃ i,R i x) = univ.filter P ∪ univ.biUnion F := by
    ext x
    simp [F]
  have each (i : I) : (F i).card ≤ 1 := card_le_one.mpr (fun x hx y hy => one i x y (mem_filter.mp hx).2 (mem_filter.mp hy).2)
  have middle := card_biUnion_le (s := (univ : Finset I)) (t := F)
  have total := sum_le_sum (s := (univ : Finset I)) (g := fun _ => 1) (fun i _ => each i)
  simp at total
  rw [eq]
  exact (card_union_le _ _).trans (Nat.add_le_add_left (middle.trans total) _)

private theorem restricted_exclusions {X : Type*} [Fintype X] (S : Finset X) (P : X → Prop) :
    (univ.filter (fun x : S => P x.val)).card ≤ (univ.filter P).card := by
  let inc := Function.Embedding.subtype (fun x => x ∈ S)
  have sub : (univ.filter (fun x : S => P x.val)).map inc ⊆ univ.filter P := by
    rintro x h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
  simpa only [card_map] using card_le_card sub

private theorem compare_filters {X : Type*} [Fintype X] {p q : X → Prop}
    {dp : DecidablePred p} {dq : DecidablePred q} {a b : ℕ}
    (h : a ≤ (@Finset.filter X p dp univ).card) (g : (@Finset.filter X q dq univ).card ≤ b)
    (eq : ∀ x,p x ↔ q x) : a ≤ b := by
  have sets : @Finset.filter X p dp univ = @Finset.filter X q dq univ := by ext x; simp [eq x]
  rw [sets] at h
  exact h.trans g

private structure StarMaps {I A C : Type*} (N : I → Finset A) (P : I → Finset C)
    (B : A → Finset C) (W : Finset I) where
  choose : ∀ i : I, i ∈ W → N i ≃ P i
  safe : ∀ i hi (a : N i), (choose i hi a).val ∉ B a.val
  distinct : ∀ i j hi hj (a : N i) (b : N j), i ≠ j → a.val=b.val →
    (choose i hi a).val ≠ (choose j hj b).val

/-- Every center uses its exact palette bijectively. Different centers that
meet an original position use different colors there, and every position
avoids its previously fixed labels. -/
theorem match_small_stars {I A C : Type*} [Fintype I] [Fintype A] [Fintype C]
    (N : I → Finset A) (P : I → Finset C) (B : A → Finset C) (r s : ℕ)
    (equal : ∀ i,(N i).card=(P i).card) (row : ∀ a,(B a).card ≤ r)
    (col : ∀ c,(univ.filter (fun a => c∈B a)).card ≤ s) (room : ∀ i,r+s+2*Fintype.card I < (N i).card) :
    ∃ assign : ∀ i : I, N i ≃ P i, (∀ i (a : N i),(assign i a).val ∉ B a.val) ∧
      ∀ i j (a : N i) (b : N j), i ≠ j → a.val=b.val → (assign i a).val ≠ (assign j b).val := by
  have build (W : Finset I) : Nonempty (StarMaps N P B W) := by
    induction W using Finset.induction_on with
    | empty => exact ⟨⟨fun i h => (notMem_empty i h).elim,fun i h => (notMem_empty i h).elim,
        fun i _ h => (notMem_empty i h).elim⟩⟩
    | @insert i W fresh ih =>
      obtain ⟨old⟩ := ih
      let R (w : W) (a : A) (c : C) := ∃ h : a∈N w.val,(old.choose w.val w.property ⟨a,h⟩).val=c
      let denied (a : A) (c : C) := c∈B a ∨ ∃ w,R w a c
      let options (a : N i) := univ.filter (fun c : P i => ¬denied a.val c.val)
      have atRow (w : W) (a : A) (c d : C) (hc : R w a c) (hd : R w a d) : c=d := by
        obtain ⟨_,x⟩ := hc
        obtain ⟨_,y⟩ := hd
        exact x.symm.trans y
      have atCol (w : W) (c : C) (a b : A) (hc : R w a c) (hd : R w b c) : a=b := by
        obtain ⟨p,x⟩ := hc
        obtain ⟨q,y⟩ := hd
        exact congrArg Subtype.val ((old.choose w.val w.property).injective (Subtype.ext (x.trans y.symm)))
      have rm (a : N i) : Fintype.card (P i)-(options a).card ≤ r+W.card := by
        have separate := bounded_exclusions (fun c => c∈B a.val) (fun w c => R w a.val c) (fun w => atRow w a.val)
        have h := compare_filters (restricted_exclusions (P i) (denied a.val)) separate (fun _ => Iff.rfl)
        have h' := h.trans (Nat.add_le_add (show _ ≤ r from
          (card_le_card (fun _ hc => by simp only [mem_filter] at hc; exact hc.2 : _ ⊆ B a.val)).trans (row a.val)) (Fintype.card_coe W).le)
        have both := card_filter_add_card_filter_not (s := (univ : Finset (P i))) (fun c => denied a.val c.val)
        change _+(options a).card=_ at both
        rw [card_univ] at both
        have lower : Fintype.card (P i)-(options a).card ≤ (univ.filter (fun c : P i => denied a.val c.val)).card := by omega
        exact compare_filters lower h' (fun _ => Iff.rfl)
      have cm (c : P i) : (univ.filter (fun a => c ∉ options a)).card ≤ s+W.card := by
        have e : univ.filter (fun a => c ∉ options a)=univ.filter (fun a : N i => denied a.val c.val) := by
          ext a; simp [options]
        rw [e]
        have separate := bounded_exclusions (fun a => c.val∈B a) (fun w a => R w a c.val) (fun w => atCol w c.val)
        have bound := compare_filters (restricted_exclusions (N i) (fun a => denied a c.val)) separate (fun _ => Iff.rfl)
        apply compare_filters (le_refl _) (bound.trans (Nat.add_le_add ?_ (Fintype.card_coe W).le)) (fun _ => Iff.rfl)
        exact compare_filters (le_refl _) (col c.val) (fun _ => Iff.rfl)
      have hw := card_le_univ W
      have big := room i
      have size := equal i
      obtain ⟨new,avoid⟩ := hall_of_bounded_omissions options (r+W.card) (s+W.card)
        (by simpa only [Fintype.card_coe] using size.le) rm cm (by rw [Fintype.card_coe]; omega)
      let f : N i ≃ P i := Equiv.ofBijective new ((Fintype.bijective_iff_injective_and_card new).mpr
        ⟨new.injective,by simpa only [Fintype.card_coe] using size⟩)
      have ok (a : N i) : ¬denied a.val (f a).val := (mem_filter.mp (avoid a)).2
      let assign (j : I) (hj : j∈insert i W) : N j ≃ P j := if eq : j=i then eq ▸ f else
        old.choose j ((mem_insert.mp hj).resolve_left eq)
      have newSafe (a : N i) : (f a).val ∉ B a.val := fun h => ok a (Or.inl h)
      have sep (j : I) (hj : j∈W) (a : N i) (b : N j) (eq : a.val=b.val) : (f a).val ≠ (old.choose j hj b).val := by
        intro same
        apply ok a (Or.inr ⟨⟨j,hj⟩,eq ▸ b.property,?_⟩)
        exact (congrArg (fun z => (old.choose j hj z).val) (Subtype.ext eq)).trans same.symm
      refine ⟨⟨assign,?_,?_⟩⟩
      · intro j hj a
        by_cases e : j=i
        · subst j; simpa [assign] using newSafe a
        · simpa [assign,e] using old.safe j ((mem_insert.mp hj).resolve_left e) a
      · intro j k hj hk a b ne ab
        by_cases e : j=i
        · subst j
          have nk := Ne.symm ne
          simpa [assign,nk] using sep k ((mem_insert.mp hk).resolve_left nk) a b ab
        by_cases en : k=i
        · subst k
          simpa [assign,e] using (sep j ((mem_insert.mp hj).resolve_left e) b a ab.symm).symm
        simpa [assign,e,en] using old.distinct j k ((mem_insert.mp hj).resolve_left e)
          ((mem_insert.mp hk).resolve_left en) a b ne ab
  obtain ⟨all⟩ := build univ
  exact ⟨fun i => all.choose i (mem_univ _),fun i => all.safe i (mem_univ _),
    fun i j => all.distinct i j (mem_univ _) (mem_univ _)⟩

end Conformability.BipartiteAuxiliary
