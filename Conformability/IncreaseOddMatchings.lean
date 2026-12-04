import Conformability.SplitMatchingClasses
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Conformability

open Finset
open scoped Classical

private theorem fill_slots {C : Type*} [Fintype C] (b : C → ℕ) {k : ℕ}
    (cap : k ≤ ∑ i, b i) :
    ∃ t : C → ℕ, (∀ i, t i ≤ b i) ∧ (∑ i, t i) = k := by
  classical
  induction k with
  | zero => exact ⟨fun _ => 0, fun _ => Nat.zero_le _, by simp⟩
  | succ k ih =>
    obtain ⟨t, fits, sum⟩ := ih (by omega)
    have room : ∃ i, t i < b i := by
      by_contra! h
      have hh := sum_le_sum (s := (univ : Finset C)) (fun i _ => h i)
      omega
    obtain ⟨i, hi⟩ := room
    refine ⟨fun j => t j + if i = j then 1 else 0, ?_, ?_⟩
    · intro j
      by_cases eq : i = j
      · subst j; simpa using Nat.succ_le_of_lt hi
      · simpa [eq] using fits j
    · simp [sum_add_distrib, sum]

private theorem choose_increments {C : Type*} [Fintype C] (d : C → ℕ)
    (occupied : ∀ i, 0 < d i) (k : ℕ) (cap : k ≤ ∑ i, d i / 2) :
    ∃ t : C → ℕ, (∀ i, t i ≤ d i / 2) ∧ (∑ i, t i) = k ∧
      ((k ≤ (univ.filter (fun i => d i%2 = 0)).card ∧
        (∑ i, singletonEdges (d i) (t i)) ≤ k) ∨
       ∀ i, (d i - singletonEdges (d i) (t i)) % 2 = 1) := by
  classical
  let B := univ.filter (fun i => d i % 2 = 0)
  let mark (S : Finset C) (i : C) : ℕ := if i ∈ S then 1 else 0
  have count (S : Finset C) : (∑ i, mark S i) = S.card := by
    simp [mark]
  have fits (i : C) : mark B i ≤ d i / 2 := by
    have := occupied i
    by_cases h : d i % 2 = 0
    · simp [mark,B,h]; omega
    · simp [mark,B,h]
  by_cases small : k ≤ B.card
  · obtain ⟨S, sub, hS⟩ := exists_subset_card_eq small
    have row i : mark S i ≤ mark B i := by
      by_cases h : i ∈ S
      · simp [mark,h,sub h]
      · simp [mark,h]
    refine ⟨mark S,fun i => (row i).trans (fits i),(count S).trans hS,.inl ⟨small,?_⟩⟩
    have eq (i : C) : singletonEdges (d i) (mark S i) = mark S i := by
      by_cases h : i ∈ S
      · have even := (mem_filter.mp (sub h)).2
        simp [mark,h,singletonEdges,even]
      · simp [mark,h,singletonEdges]
    rw [sum_congr rfl (fun i _ => eq i), count, hS]
  · have total : (∑ i, mark B i) + (∑ i, (d i / 2 - mark B i)) = ∑ i, d i / 2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.add_sub_of_le (fits i)
    rw [count] at total
    obtain ⟨u, hu, sum⟩ := fill_slots (fun i => d i / 2 - mark B i)
      (k := k - B.card) (by omega)
    let t (i : C) := mark B i + u i
    have bound (i : C) : t i ≤ d i / 2 := by
      have := hu i
      have := fits i
      dsimp [t]
      omega
    refine ⟨t,bound,?_,.inr ?_⟩
    · simp only [t, sum_add_distrib, sum, count]
      omega
    · intro i
      by_cases h : t i = 0
      · have even : d i % 2 ≠ 0 := by
          intro h0
          simp [t,mark,B,h0] at h
        simp [h,singletonEdges]
        omega
      · exact (singletonEdges_count (bound i)).2.2 (by omega)

/-- Increase the number of odd classes by 2k in a coloring with no empty
classes. If some even class survives, at most k new labels have been
used. Otherwise all the occupied labels are odd. -/
theorem increase_odd_matchings {E C L R : Type*} [Fintype E] [Fintype C]
    (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (occupied : ∀ i, 0 < (requestClass c i).card) (k : ℕ)
    (cap : k ≤ ∑ i, (requestClass c i).card / 2) :
    ∃ (take : C → ℕ) (c' : E → C ⊕ (Σ i, Fin (take i))), RequestMatching l r c' ∧
      (∀ i, (requestClass c' (.inl i)).card + take i = (requestClass c i).card) ∧
      (∀ j, (requestClass c' (.inr j)).card = 1) ∧
      (∑ z, (requestClass c' z).card % 2) = (∑ i, (requestClass c i).card % 2) + 2*k ∧
      ((k ≤ (univ.filter (fun i => (requestClass c i).card%2 = 0)).card ∧
        Fintype.card (C ⊕ (Σ i, Fin (take i))) ≤ Fintype.card C + k) ∨
        ∀ z, (requestClass c' z).card % 2 = 1) := by
  classical
  let d (i : C) := (requestClass c i).card
  obtain ⟨t, ht, sum, cases'⟩ := choose_increments d occupied k cap
  let take (i : C) := singletonEdges (d i) (t i)
  obtain ⟨c', hp, old, fresh⟩ := split_request_classes l r c proper take
    (fun i => (singletonEdges_count (ht i)).1)
  have remn (i : C) : (requestClass c' (.inl i)).card = d i - take i :=
    Nat.eq_sub_of_add_eq (old i)
  refine ⟨take,c',hp,old,fresh,?_,?_⟩
  · have row (i : C) : (requestClass c' (.inl i)).card%2 + take i = d i%2 + 2*t i := by
      rw [remn,Nat.add_comm]
      exact (singletonEdges_count (ht i)).2.1
    rw [Fintype.sum_sum_type]
    simp only [fresh, Nat.mod_eq_of_lt (by decide : 1 < 2),
      sum_const,card_univ,nsmul_eq_mul,mul_one,Fintype.card_sigma,Fintype.card_fin]
    change (∑ i, (requestClass c' (.inl i)).card % 2) + (∑ i, take i) = _
    rw [← sum_add_distrib, sum_congr rfl (fun i _ => row i), sum_add_distrib, ← mul_sum, sum]
  · rcases cases' with small | odd
    · left
      refine ⟨small.1,?_⟩
      simpa only [Fintype.card_sum,Fintype.card_sigma,Fintype.card_fin,Nat.add_le_add_iff_left]
        using small.2
    · right
      rintro (i | j)
      · rw [remn]; exact odd i
      · rw [fresh]

end Conformability
