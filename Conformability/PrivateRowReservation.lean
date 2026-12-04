import Conformability.IncreaseOddMatchings
import Conformability.EvenExteriorCompletion
import Conformability.ForbiddenLabels

/-! Reserve the private incidences and choose their prescribed multiplicities in §4.3. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private fill_slots from Conformability.IncreaseOddMatchings

/-- Choose q private positions meeting as many different original vertices
as possible, with the original number of available incidences in every row. -/
theorem reserve_private_rows {V : Type*} [Fintype V] (d : V → ℕ) (q : ℕ) (enough : q ≤ ∑ v, d v) :
    ∃ r : V → ℕ, (∀ v, r v ≤ d v) ∧ (∑ v, r v)=q ∧
      min q (univ.filter (fun v => 0<d v)).card ≤ (univ.filter (fun v => 0<r v)).card := by
  classical
  let Z := univ.filter (fun v => 0<d v)
  obtain ⟨A,sub,count⟩ := exists_subset_card_eq (s := Z) (min_le_right q Z.card)
  let a (v : V) := if v ∈ A then 1 else 0
  have asum : (∑ v, a v)=A.card := by simp [a]
  have low (v : V) : a v ≤ d v := by
    by_cases h : v ∈ A
    · have hpos : 0<d v := (mem_filter.mp (sub h)).2
      simp only [a,h,ite_true]; omega
    · simp [a,h]
  have partition : (∑ v, (d v-a v)) + A.card = ∑ v, d v := by
    rw [← asum,← sum_add_distrib]
    exact sum_congr rfl fun v _ => Nat.sub_add_cancel (low v)
  obtain ⟨b,bd,bs⟩ := fill_slots (fun v => d v-a v) (k := q-A.card) (by omega)
  refine ⟨fun v => a v+b v,fun v => by change a v+b v ≤ d v; have := bd v; have := low v; omega,?_,?_⟩
  · rw [sum_add_distrib,asum,bs,count]
    omega
  · rw [←count]
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_univ _,by simp [a,hv]⟩

/-- If the sum of all palette request counts has the parity of the number
of labels, choose one copy of each requested odd label and two copies of
some even labels, for a total of exactly one palette of copies. -/
theorem private_parity_multiplicities {C : Type*} [Fintype C] (n : C → ℕ)
    (parity : (∑ i, n i)%2 = Fintype.card C%2) :
    ∃ m : C → ℕ, (∀ i, m i ≤ 2) ∧ (∑ i, m i) = Fintype.card C ∧ ∀ i, m i%2=n i%2 := by
  classical
  let O := univ.filter (fun i => n i%2=1)
  have paritySum : (∑ i, n i%2) = O.card := by
    rw [show O.card = ∑ i, if n i%2=1 then 1 else 0 by rw [←card_filter]]
    exact sum_congr rfl fun i _ => by split_ifs <;> omega
  have total : O.card+2*(∑ i, n i/2) = ∑ i, n i := by
    rw [← paritySum,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun i _ => by omega
  have oc := O.card_le_univ
  have cc : Oᶜ.card=Fintype.card C-O.card := card_compl _
  obtain ⟨U,sub,sz⟩ := exists_subset_card_eq (s := Oᶜ) (n := (Fintype.card C-O.card)/2) (by omega)
  let m (i : C) := (if i ∈ O then 1 else 0) + 2*(if i ∈ U then 1 else 0)
  have separate (i : C) (h : i ∈ U) : i ∉ O := mem_compl.mp (sub h)
  refine ⟨m,fun i => ?_,?_,fun i => ?_⟩
  · by_cases h : i ∈ U
    · simp [m,h,separate i h]
    · by_cases j : i ∈ O <;> simp [m,h,j]
  · have eq : (∑ i, m i)=O.card+2*U.card := by simp [m,sum_add_distrib,Nat.mul_comm]
    rw [eq,sz]
    omega
  · by_cases h : i ∈ O
    · have p := (mem_filter.mp h).2
      by_cases j : i ∈ U <;> simp [m,h,j,p]
    · have p : n i%2 ≠ 1 := fun e => h (mem_filter.mpr ⟨mem_univ _,e⟩)
      have ee : n i%2=0 := by omega
      by_cases j : i ∈ U <;> simp [m,h,j,ee]

end Conformability
