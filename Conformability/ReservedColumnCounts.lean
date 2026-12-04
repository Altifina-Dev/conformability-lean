import Conformability.OrdinaryLabelCounts

/-! The two signed vertex-label columns after restoring the reserved pair. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V I J : Type*} [Fintype V] [DecidableEq V] [DecidableEq I] [DecidableEq J]

theorem reserved_column_counts (A U Z : Finset V) (reserved : I ⊕ J) (p : ℕ)
    (label : V → I ⊕ J)
    (left : (Aᶜ \ (U ∪ Z) : Finset V) → I) (right : (A \ (U ∪ Z) : Finset V) → J)
    (fixed : ∀ v ∈ Z,label v=reserved)
    (onLeft : ∀ v : (Aᶜ \ (U ∪ Z) : Finset V), label v.val=Sum.inl (left v))
    (onRight : ∀ v : (A \ (U ∪ Z) : Finset V), label v.val=Sum.inr (right v))
    (aSize : ((A \ U) ∩ Z).card=p) (bSize : ((Aᶜ \ U) ∩ Z).card=p) :
    let S := shore A U
    let T := shore Aᶜ U
    let f := fun v : Ordinary U => firstLabel (label v.val)
    let g := fun v : Ordinary U => secondLabel (label v.val)
    (∀ i, ((S.filter (fun v => f v=some i)).card:ℤ)-(T.filter (fun v => f v=some i)).card =
        -((univ.filter (fun v => left v=i)).card:ℤ) ∧
      (univ.filter (fun v => f v=some i)).card ≤ (univ.filter (fun v => left v=i)).card+2*p) ∧
    (∀ i, ((S.filter (fun v => g v=some i)).card:ℤ)-(T.filter (fun v => g v=some i)).card =
        ((univ.filter (fun v => right v=i)).card:ℤ) ∧
      (univ.filter (fun v => g v=some i)).card ≤ (univ.filter (fun v => right v=i)).card+2*p) := by
  intro S T f g
  let Q := U ∪ Z
  have eq (X : Finset V) : (X \ U) ∩ Q=(X \ U) ∩ Z := by
    ext x
    simp only [Q,mem_inter,mem_union,mem_sdiff]
    tauto
  have prescribed (X : Finset V) (v) (hv : v ∈ (X \ U) ∩ Q) : label v=reserved :=
    fixed v (mem_inter.mp (eq X ▸ hv)).2
  have a (i) := ordinary_label_count A U Q (subset_union_left ..) label reserved right Sum.inr
    (prescribed A) onRight i
  have b (i) := ordinary_label_count Aᶜ U Q (subset_union_left ..) label reserved left Sum.inl
    (prescribed Aᶜ) onLeft i
  have part : S ∪ T=univ := by
    ext v
    simp only [S,T,mem_union,mem_shore,mem_compl,mem_univ,iff_true]
    exact Classical.em _
  have sep : Disjoint S T := Finset.disjoint_left.mpr fun _ h h' =>
    (mem_compl.mp (mem_shore.mp h')) (mem_shore.mp h)
  have size (h : Ordinary U → Prop) [DecidablePred h] :
      (univ.filter h).card=(S.filter h).card+(T.filter h).card := by
    rw [← part,filter_union,card_union_of_disjoint (sep.mono (filter_subset _ _) (filter_subset _ _))]
  constructor
  · intro i
    have ca := a (Sum.inl i)
    have cb := b (Sum.inl i)
    simp only [eq,aSize,Sum.inr_ne_inl,filter_false,card_empty,zero_add] at ca
    have same : (univ.filter (fun v => (Sum.inl (left v) : I ⊕ J)=Sum.inl i)).card =
        (univ.filter (fun v => left v=i)).card := by
      apply congrArg Finset.card
      ext v
      simp
    rw [same,eq,bSize] at cb
    simp only [f,first_label_iff]
    change ((S.filter (fun v => label v.val=Sum.inl i)).card:ℤ)-_ = _ ∧ _
    have n := size (fun v => label v.val=Sum.inl i)
    change (S.filter _).card=_ at ca
    change (T.filter _).card=_ at cb
    split_ifs at ca cb <;> omega
  · intro i
    have ca := a (Sum.inr i)
    have cb := b (Sum.inr i)
    have same : (univ.filter (fun v => (Sum.inr (right v) : I ⊕ J)=Sum.inr i)).card =
        (univ.filter (fun v => right v=i)).card := by
      apply congrArg Finset.card
      ext v
      simp
    rw [same,eq,aSize] at ca
    simp only [eq,bSize,Sum.inl_ne_inr,filter_false,card_empty,zero_add] at cb
    simp only [g,second_label_iff]
    change ((S.filter (fun v => label v.val=Sum.inr i)).card:ℤ)-_ = _ ∧ _
    have n := size (fun v => label v.val=Sum.inr i)
    change (S.filter _).card=_ at ca
    change (T.filter _).card=_ at cb
    split_ifs at ca cb <;> omega

end Conformability.BipartiteAuxiliary
