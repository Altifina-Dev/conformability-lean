import Conformability.Hall

/-! The final stars of the small-missing-edge case of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset
open scoped Classical

variable {A Y C : Type*} [Fintype A] [Fintype Y] [Fintype C] [DecidableEq A] [DecidableEq C]

/-- Every last star sees every vertex of A. The table assigns the requested
edges and its spare vertex color to each actual star, preserving all row and
column injectivity and excluding full columns from the spare colors. -/
theorem small_cut_request_table (P : A → Finset C)
    (size : Fintype.card C=Fintype.card A+1) (rows : ∀ a, (P a).card=Fintype.card Y)
    (cols : ∀ c, (univ.filter (fun a => c ∈ P a)).card ≤ Fintype.card Y) :
    ∃ (entry : A → Y → C) (spare : Y → C),
      (∀ a, Function.Injective (entry a)) ∧ (∀ y, Function.Injective (fun a => entry a y)) ∧
      (∀ a y,entry a y ∈ P a) ∧ (∀ a y,entry a y ≠ spare y) ∧
      (∀ y, (univ.filter (fun a => spare y ∈ P a)).card < Fintype.card Y) := by
  let E := (a : A) × (P a)
  let left (e : E) := e.1
  let right (e : E) := e.2.val
  have rowCard (a : A) : Fintype.card {e : E // left e=a} = Fintype.card Y := by
    let eqv : {e : E // left e=a} ≃ (P a) :=
      { toFun := by rintro ⟨⟨b,i⟩,h⟩; change b=a at h; subst b; exact i
        invFun := fun i => ⟨⟨a,i⟩,rfl⟩
        left_inv := by rintro ⟨⟨b,i⟩,h⟩; change b=a at h; subst b; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eqv,Fintype.card_coe,rows]
  have colCard (c : C) : Fintype.card {e : E // right e=c}=(univ.filter (fun a => c ∈ P a)).card := by
    let S := univ.filter (fun a => c ∈ P a)
    let eqv : {e : E // right e=c} ≃ S :=
      { toFun := fun p => ⟨p.val.1,mem_filter.mpr ⟨mem_univ _,by
          exact (congrArg (fun z => z ∈ P p.val.1) (show p.val.2.val=c from p.property)).mp p.val.2.property⟩⟩
        invFun := fun a => ⟨⟨a.val,⟨c,(mem_filter.mp a.property).2⟩⟩,rfl⟩
        left_inv := by rintro ⟨⟨a,⟨i,hi⟩⟩,h⟩; change i=c at h; subst i; rfl
        right_inv := fun _ => rfl }
    rw [Fintype.card_congr eqv,Fintype.card_coe]
  obtain ⟨slot,extra,proper,surj,sep,unused⟩ := complete_requests_with_spare_color left right (Fintype.card Y)
    size rowCard (fun c => (colCard c).trans_le (cols c))
  let t := Fintype.equivFin Y
  let req (a : A) (y : Y) := (surj a (t y)).exists.choose
  have spec (a : A) (y : Y) : left (req a y)=a ∧ slot (req a y)=t y := (surj a (t y)).exists.choose_spec
  let entry (a : A) (y : Y) := right (req a y)
  have extReq (e b : E) (l : left e=left b) (r : right e=right b) : e=b := by
    obtain ⟨a,⟨i,hi⟩⟩ := e
    obtain ⟨v,⟨j,hj⟩⟩ := b
    change a=v at l
    subst v
    change i=j at r
    subst j
    rfl
  refine ⟨entry,fun y => extra (t y),?_,?_,?_,?_,?_⟩
  · intro a y z eq
    have same := extReq (req a y) (req a z) ((spec a y).1.trans (spec a z).1.symm) eq
    exact t.injective ((spec a y).2.symm.trans ((congrArg slot same).trans (spec a z).2))
  · intro y a b eq
    have same := proper _ _ ((spec a y).2.trans (spec b y).2.symm) (Or.inr eq)
    exact (spec a y).1.symm.trans ((congrArg left same).trans (spec b y).1)
  · intro a y
    have h := (req a y).2.property
    change entry a y ∈ P (left (req a y)) at h
    rwa [(spec a y).1] at h
  · intro a y
    have h := sep (req a y)
    rwa [(spec a y).2] at h
  · intro y
    rw [← colCard]
    exact unused (t y)

end Conformability.BipartiteAuxiliary
