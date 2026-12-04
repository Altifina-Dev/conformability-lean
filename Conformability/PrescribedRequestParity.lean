import Conformability.ReduceOddMatchings
import Conformability.IncreaseOddMatchings
import Conformability.PrescribeOddLabels

namespace Conformability

open Finset
open scoped Classical

private theorem fit_request_labels {E L R C X : Type*} [Fintype E] [Fintype C] [Fintype X]
    (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (O : Finset X) (s H : ℕ) (room : Fintype.card C ≤ Fintype.card X)
    (count : (∑ i, (requestClass c i).card%2) = O.card)
    (bound : ∀ i, s*(requestClass c i).card ≤ H) :
    ∃ f : E → X, RequestMatching l r f ∧
      (∀ j, (requestClass f j).card%2 = 1 ↔ j ∈ O) ∧ ∀ j, s*(requestClass f j).card ≤ H := by
  obtain ⟨h,f,hp,_,ho,used,unused⟩ := prescribe_odd_labels l r c proper O room count
  refine ⟨f,hp,ho,?_⟩
  intro j
  by_cases hh : j ∈ Set.range h
  · obtain ⟨i,rfl⟩ := hh
    simpa only [used] using bound i
  · simp [unused j hh]

/-- Prescribed parity in a bipartite multigraph when labels can be reserved.
Start with s equitable matchings. The two room inequalities allow pairs
of excess odd matchings to share a new color, or allow singleton splits
until exactly the designated labels are odd. -/
theorem prescribed_request_parity {E L R X : Type*}
    [Fintype E] [Fintype L] [Fintype R] [Fintype X]
    (l : E → L) (r : E → R) (s : ℕ) (hs : 0 < s) (O : Finset X)
    (rows : ∀ a, Fintype.card {e // l e = a} ≤ s)
    (cols : ∀ b, Fintype.card {e // r e = b} ≤ s)
    (edges : s ≤ Fintype.card E) (pmax : O.card ≤ Fintype.card E)
    (parity : O.card%2 = Fintype.card E%2)
    (base : 2*s ≤ Fintype.card E + O.card)
    (mergeRoom : 3*s ≤ 2*Fintype.card X)
    (splitRoom : 2*s+O.card ≤ 2*Fintype.card X ∨ 2*s ≤ Fintype.card X) :
    ∃ f : E → X, RequestMatching l r f ∧
      (∀ j, (requestClass f j).card%2 = 1 ↔ j ∈ O) ∧
      ∀ j, s*(requestClass f j).card ≤ Fintype.card E+s := by
  classical
  obtain ⟨c, proper, balanced⟩ := equitable_request_coloring l r s hs rows cols
  let d (i : Fin s) := (requestClass c i).card
  have fiber (i : Fin s) : requestClass c i = univ.filter (fun e => c e = i) := by
    ext e; simp
  have bal (i j : Fin s) : d i ≤ d j + 1 := by
    simpa [d,fiber,Fintype.card_subtype] using balanced i j
  have total : (∑ i, d i) = Fintype.card E := by
    simpa [d,fiber] using sum_card_fiberwise_eq_card_filter univ univ c
  have occupied (i : Fin s) : 0 < d i := by
    by_contra! h
    have low (j : Fin s) : d j ≤ 1 := by have := bal j i; omega
    have less := sum_lt_sum (s := (univ : Finset (Fin s))) (g := fun _ => 1)
      (fun j _ => low j) ⟨i,mem_univ _,by omega⟩
    have lt : (∑ i, d i) < s := by simpa using less
    omega
  have bound (i : Fin s) : s*d i ≤ Fintype.card E+s := by
    have h := sum_le_sum (s := (univ : Finset (Fin s))) (fun j _ => bal i j)
    simpa [sum_add_distrib,total] using h
  let p := ∑ i, d i % 2
  have identity : p + 2*(∑ i, d i/2) = Fintype.card E := by
    calc _ = ∑ i, (d i%2 + 2*(d i/2)) := by rw [sum_add_distrib,← mul_sum]
         _ = ∑ i, d i := sum_congr rfl fun i _ => by omega
         _ = _ := total
  have le : p ≤ s := by
    have h := sum_le_sum (s := (univ : Finset (Fin s))) (g := fun _ => 1)
      (fun i _ => Nat.le_of_lt_succ (Nat.mod_lt (d i) (by decide : 0 < 2)))
    simpa [p] using h
  by_cases high : p ≤ O.card
  · let k := (O.card-p)/2
    have inc : p+2*k = O.card := by dsimp [k]; omega
    have cap : k ≤ ∑ i, d i/2 := by omega
    obtain ⟨take,f,hp,old,fresh,odd,room⟩ := increase_odd_matchings l r c proper occupied k cap
    have count : (∑ z, (requestClass f z).card%2) = O.card := odd.trans inc
    refine fit_request_labels l r f hp O s _ ?_ count ?_
    · rcases room with small | allOdd
      · obtain ⟨hk, small⟩ := small
        have hcap := (univ.filter (fun i : Fin s => (requestClass c i).card%2 = 0)).card_le_univ
        simp only [Fintype.card_fin] at small hcap
        omega
      · have num := O.card_le_univ
        simpa [allOdd] using count.le.trans num
    · rintro (i | j)
      · have h := old i
        exact (Nat.mul_le_mul_left s (Nat.le.intro h)).trans (bound i)
      · rw [fresh,mul_one]; omega
  · let k := (p-O.card)/2
    have dec : O.card+2*k = p := by dsimp [k]; omega
    let B := univ.filter (fun i : Fin s => d i%2 = 1)
    have countB : B.card = p := by
      rw [show B.card = ∑ i, (if d i%2 = 1 then 1 else 0) by rw [← card_filter]]
      exact sum_congr rfl fun i _ => by split_ifs <;> omega
    obtain ⟨K,sub,size⟩ := exists_subset_card_eq (s := B) (n := 2*k) (by omega)
    have large (i : Fin s) (hi : i ∈ K) : 3 ≤ d i := by
      have odd := (mem_filter.mp (sub hi)).2
      by_contra! h
      have small (j : Fin s) : d j ≤ 2 := by have := bal j i; omega
      have eq : Fintype.card E+p = 2*s := by
        calc _ = ∑ j, (d j + d j%2) := by rw [sum_add_distrib,total]
             _ = ∑ _j : Fin s, 2 := sum_congr rfl fun j _ => by
               have := occupied j; have := small j; omega
             _ = _ := by simp [Nat.mul_comm]
      omega
    obtain ⟨f,hp,old,fresh⟩ := reduce_odd_matchings l r c proper K k size large
    have count : (∑ z, (requestClass f z).card%2) = O.card := by
      have row (i : Fin s) : (requestClass f (.inl i)).card%2 + (if i ∈ K then 1 else 0) = d i%2 := by
        have h := old i
        change (requestClass f (.inl i)).card + _ = d i at h
        by_cases hi : i ∈ K
        · have ho := (mem_filter.mp (sub hi)).2
          simp only [hi,ite_true] at h ⊢
          omega
        · simp only [hi,ite_false,add_zero] at h ⊢
          rw [h]
      have h := sum_congr (s₁ := (univ : Finset (Fin s))) rfl (fun i _ => row i)
      simp only [sum_add_distrib] at h
      have mark : (∑ i, if i ∈ K then 1 else 0) = K.card := by simp
      rw [mark,size] at h
      rw [Fintype.sum_sum_type]
      simp only [fresh,Nat.mod_self,sum_const_zero,add_zero]
      change _ + 2*k = p at h
      omega
    refine fit_request_labels l r f hp O s _ ?_ count ?_
    · simp only [Fintype.card_sum,Fintype.card_fin]; omega
    · rintro (i | j)
      · have h := old i
        exact (Nat.mul_le_mul_left s (Nat.le.intro h)).trans (bound i)
      · rw [fresh]; omega

end Conformability
