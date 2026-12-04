import Conformability.EquitableRequests
import Conformability.RepartitionMatchings
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Conformability

open Finset
open scoped Classical

variable {E : Type*} [Fintype E]

/-- Equitable matchings have only the two consecutive sizes permitted by
the edge count. The number of even sizes is determined by the remainder
and the parity of the smaller size. -/
theorem equitable_even_classes (s b : ℕ) (c : E → Fin s)
    (balanced : ∀ i j, (requestClass c i).card ≤ (requestClass c j).card+1)
    (lower : s*b ≤ Fintype.card E) (upper : Fintype.card E ≤ s*(b+1)) :
    (∀ i, b ≤ (requestClass c i).card ∧ (requestClass c i).card ≤ b+1) ∧
      (univ.filter (fun i => (requestClass c i).card%2=0)).card =
        if b%2=0 then s*(b+1)-Fintype.card E else Fintype.card E-s*b := by
  classical
  let d (i : Fin s) := (requestClass c i).card
  have cls (i : Fin s) : requestClass c i = univ.filter (fun e => c e = i) := by ext e; simp
  have total : (∑ i, d i) = Fintype.card E := by
    simpa [d,cls] using sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset (Fin s)) c
  have both (i : Fin s) : b ≤ d i ∧ d i ≤ b+1 := by
    constructor
    · by_contra! h
      have all (j : Fin s) : d j ≤ b := by have a := balanced j i; change d j ≤ d i+1 at a; omega
      have strict := sum_lt_sum (s := (univ : Finset (Fin s))) (g := fun _ => b) (fun j _ => all j) ⟨i,mem_univ _,h⟩
      simp [total] at strict
      omega
    · by_contra! h
      have all (j : Fin s) : b+1 ≤ d j := by have a := balanced i j; change d i ≤ d j+1 at a; omega
      have strict := sum_lt_sum (s := (univ : Finset (Fin s))) (f := fun _ => b+1) (fun j _ => all j) ⟨i,mem_univ _,h⟩
      simp [total] at strict
      omega
  refine ⟨both,?_⟩
  let R := univ.filter (fun i => d i%2=0)
  have size : R.card = ∑ i, (if d i%2=0 then 1 else 0) := by rw [← card_filter]
  change R.card = _
  by_cases even : b%2=0
  · rw [ite_eq_left even]
    have term (i : Fin s) : d i + (if d i%2=0 then 1 else 0) = b+1 := by
      have := both i; split <;> omega
    have sum := sum_congr (s₁ := (univ : Finset (Fin s))) rfl (fun i _ => term i)
    rw [sum_add_distrib,←size,total] at sum
    simp at sum
    omega
  · rw [ite_eq_right even]
    have term (i : Fin s) : d i = b+(if d i%2=0 then 1 else 0) := by
      have := both i; split <;> omega
    have sum := sum_congr (s₁ := (univ : Finset (Fin s))) rfl (fun i _ => term i)
    rw [sum_add_distrib,←size,total] at sum
    simp at sum
    omega

end Conformability
