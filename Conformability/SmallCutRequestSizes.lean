import Conformability.SmallCutTwinAccounting
import Conformability.SmallCutLayerCounts
import Conformability.SmallCutRequestTable

/-! Exact request sizes and actual spare colors for the last stars of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

noncomputable def numberWhere {X : Type*} [Fintype X] (p : X → Prop) : ℕ :=
  (@Finset.filter X p (fun _ => Classical.propDecidable _) univ).card

theorem filter_card_number {X : Type*} [Fintype X] {p : X → Prop} {d : DecidablePred p} :
    (@Finset.filter X p d univ).card=numberWhere p := by
  unfold numberWhere
  congr 1
  ext x
  simp

theorem number_congr {X : Type*} [Fintype X] {p q : X → Prop} (h : ∀ x,p x ↔ q x) :
    numberWhere p=numberWhere q := congrArg numberWhere (funext (fun x => propext (h x)))

theorem number_and_complement {X : Type*} [Fintype X] (p : X → Prop) :
    numberWhere p+numberWhere (fun x => ¬p x)=Fintype.card X := by
  have h := card_filter_add_card_filter_not (s := (univ : Finset X)) p
  simpa only [filter_card_number,card_univ] using h

section FixedColumns

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
variable {A : Finset V} {D m : ℕ}

theorem SmallFamilies.first_columns (p : SmallFamilies G A D m) (i : Fin (m+1)) :
    (BadStars G A).card+1 ≤ numberWhere (fun a => Sum.inl i ∈ p.atA a) +
      numberWhere (fun t => Sum.inl i ∈ p.available t) := by
  have first := occupiedFirst_column G A D (m+1) p.first i
  rw [filter_card_number] at first
  have base : numberWhere (fun a => Sum.inl i∈p.atA a) =
      numberWhere (fun a : A => i∈occupiedFirst G A D (m+1) p.first a.val) :=
    number_congr (fun _ => inl_mem_disjSum)
  have total := number_and_complement (fun t => Sum.inl i∈p.available t)
  rw [Fintype.card_coe] at total
  have cap : numberWhere (fun t => Sum.inl i∉p.available t) ≤ 1 := by
    unfold numberWhere
    apply card_le_one.mpr
    intro x hx y hy
    simp only [mem_filter] at hx hy
    have ex : i=p.names x := by simpa [SmallFamilies.available] using hx.2
    have ey : i=p.names y := by simpa [SmallFamilies.available] using hy.2
    exact p.names.injective (ex.symm.trans ey)
  rw [base,first]
  have h := (p.firstCounts i).1
  omega

theorem SmallFamilies.second_columns (p : SmallFamilies G A D m)
    (blank : ∀ y : TwinStars G A, occupiedSecond G A D (D-m) p.second ⟨y.val,(mem_sdiff.mp y.property).1⟩=∅)
    (j : Fin (D-m)) :
    numberWhere (fun a => Sum.inr j ∈ p.atA a) + numberWhere (fun t => Sum.inr j ∈ p.available t) =
      (BadStars G A).card+1 := by
  have count := p.secondCounts j
  simp only [filter_card_number] at count
  have base : numberWhere (fun a => Sum.inr j∈p.atA a) = numberWhere (fun a => p.left a=j) :=
    number_congr (fun a => by simp [SmallFamilies.atA,eq_comm])
  have off : numberWhere (fun t => Sum.inr j∉p.available t) =
      numberWhere (fun t => j∈occupiedSecond G A D (D-m) p.second (badInB G t)) :=
    number_congr (fun _ => by simp [SmallFamilies.available])
  have used := small_second_on_bad G A D m p blank j
  simp only [filter_card_number] at used
  have total := number_and_complement (fun t => Sum.inr j∈p.available t)
  rw [Fintype.card_coe,off,used] at total
  rw [base,count]
  omega

end FixedColumns

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem row_arithmetic {d x n y k : ℕ} (bound : x≤d)
    (used : n+(d-x+1)+k=d+1) (cross : k+y=x) : n=y := by omega

private theorem column_inequality {n base hits t y d : ℕ} (used : n+base+hits=d)
    (cap : t+1≤base+hits) (shores : y+t+1=d) : n≤y := by omega

private theorem column_equality {n base hits t y d : ℕ} (used : n+base+hits=d)
    (cap : base+hits=t+1) (shores : y+t+1=d) : n=y := by omega

theorem small_request_sizes (A : Finset V) (D m : ℕ) (p : SmallFamilies G A D m)
    (cap : ∀ v,G.degree v ≤ D) (aSize : A.card=D) (bSize : Aᶜ.card+1=D)
    (missing : edgeCutSize G A+m=A.card*Aᶜ.card) (small : 100*(m+1)<D)
    (f : ∀ t : BadStars G A,starNeighbors G A t.val ≃ p.available t)
    (safe : ∀ t (a : starNeighbors G A t.val),(f t a).val ∉ p.atA a.val)
    (distinct : ∀ t v (a : starNeighbors G A t.val) (b : starNeighbors G A v.val),
      t ≠ v → a.val=b.val → (f t a).val ≠ (f v b).val) :
    let req := lastRequests (fun t : BadStars G A => starNeighbors G A t.val) p.available p.atA f
    (∀ a, (req a).card=(TwinStars G A).card) ∧
      (∀ i : Fin (m+1),(univ.filter (fun a => Sum.inl i∈req a)).card ≤ (TwinStars G A).card) ∧
      ∀ j : Fin (D-m),(univ.filter (fun a => Sum.inr j∈req a)).card=(TwinStars G A).card := by
  intro req
  have sizes : (TwinStars G A).card+(BadStars G A).card+1=D := by
    have h : (TwinStars G A).card+(BadStars G A).card=Aᶜ.card := card_sdiff_add_card_eq_card (filter_subset _ _)
    omega
  have props := small_twin_properties G A D m p cap aSize missing
  obtain ⟨rows,cols⟩ := last_request_counts (fun t : BadStars G A => starNeighbors G A t.val) p.available p.atA f safe distinct
  have num : Fintype.card (Fin (m+1) ⊕ Fin (D-m))=D+1 := by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega
  constructor
  · intro a
    have eq := rows a
    rw [SmallFamilies.atA,card_disjSum,card_singleton,occupiedFirst_size,zero_center_degree G A D cap,num,filter_card_number] at eq
    have cross := small_crossing_split G A (fun y => (props y).1) a
    rw [filter_card_number] at cross
    have bound : (crossNeighbors G A a.val).card ≤ D :=
      (card_le_card (filter_subset _ _)).trans ((G.card_neighborFinset_eq_degree _).le.trans (cap _))
    exact row_arithmetic bound eq cross
  constructor
  · intro i
    have eq := cols (Sum.inl i)
    simp only [filter_card_number,Fintype.card_coe,aSize] at eq
    rw [filter_card_number]
    exact column_inequality eq (p.first_columns i) sizes
  · intro j
    have eq := cols (Sum.inr j)
    simp only [filter_card_number,Fintype.card_coe,aSize] at eq
    rw [filter_card_number]
    exact column_equality eq (p.second_columns (fun y => (props y).2) j) sizes

theorem small_last_table (A : Finset V) (D m : ℕ) (p : SmallFamilies G A D m)
    (cap : ∀ v,G.degree v ≤ D) (aSize : A.card=D) (bSize : Aᶜ.card+1=D)
    (missing : edgeCutSize G A+m=A.card*Aᶜ.card) (small : 100*(m+1)<D)
    (f : ∀ t : BadStars G A,starNeighbors G A t.val ≃ p.available t)
    (safe : ∀ t (a : starNeighbors G A t.val),(f t a).val ∉ p.atA a.val)
    (distinct : ∀ t v (a : starNeighbors G A t.val) (b : starNeighbors G A v.val),
      t ≠ v → a.val=b.val → (f t a).val ≠ (f v b).val) :
    let req := lastRequests (fun t : BadStars G A => starNeighbors G A t.val) p.available p.atA f
    ∃ (tab : A → TwinStars G A → Fin (m+1) ⊕ Fin (D-m)) (extra : TwinStars G A → Fin (m+1)),
      (∀ a,Function.Injective (tab a)) ∧ (∀ y,Function.Injective (fun a => tab a y)) ∧
      (∀ a y,tab a y∈req a) ∧ ∀ a y,tab a y ≠ Sum.inl (extra y) := by
  intro req
  obtain ⟨row,left,right⟩ := small_request_sizes G A D m p cap aSize bSize missing small f safe distinct
  obtain ⟨tab,sp,rows,cols,permit,avoid,weak⟩ := small_cut_request_table (Y := TwinStars G A) req
    (by rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin,Fintype.card_coe]; omega)
    (fun a => by rw [Fintype.card_coe]; exact row a) (by
      rintro (i|j)
      · rw [Fintype.card_coe]; exact left i
      · rw [Fintype.card_coe]; exact (right j).le)
  have spare (y : TwinStars G A) : ∃ i, Sum.inl i=sp y := by
    cases h : sp y with
    | inl i => exact ⟨i,rfl⟩
    | inr j =>
      have defic := weak y
      rw [h,Fintype.card_coe] at defic
      exact ((not_lt_of_ge (right j).ge) defic).elim
  choose extra eq using spare
  exact ⟨tab,extra,rows,cols,permit,fun a y => by rw [eq]; exact avoid a y⟩

end Conformability.BipartiteAuxiliary
