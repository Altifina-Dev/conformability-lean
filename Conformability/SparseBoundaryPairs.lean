import Conformability.EquitableRequests
import Conformability.PrescribeOddLabels

namespace Conformability

open Finset
open scoped Classical

/-- When the boundary has fewer than Δ edges, take exactly (e+p)/2
equitable classes. Every nonempty class is now a singleton or a pair.
All odd labels are singletons and exactly q-(e+p)/2 labels remain unused. -/
theorem sparse_boundary_pairs {E L R C : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype C]
    (l : E → L) (r : E → R) (O : Finset C)
    (room : Fintype.card E ≤ Fintype.card C) (bound : O.card ≤ Fintype.card E)
    (parity : O.card%2 = Fintype.card E%2)
    (rows : ∀ a, 2*Fintype.card {e // l e = a} ≤ Fintype.card E+O.card)
    (cols : ∀ a, 2*Fintype.card {e // r e = a} ≤ Fintype.card E+O.card) :
    ∃ (f : E → C) (B : Finset C), RequestMatching l r f ∧
      (∀ j, (requestClass f j).card = 1 ↔ j ∈ O) ∧ (∀ j, (requestClass f j).card ≤ 2) ∧
      (∀ j, j ∈ B ↔ requestClass f j = ∅) ∧ 2*B.card+Fintype.card E+O.card=2*Fintype.card C := by
  classical
  by_cases zero : Fintype.card E = 0
  · have : IsEmpty E := Fintype.card_eq_zero_iff.mp zero
    have empty : O = ∅ := card_eq_zero.mp (by omega)
    exact ⟨isEmptyElim,univ,fun e => isEmptyElim e,by simp [requestClass,empty],
      by simp [requestClass],by simp [requestClass],by simp [empty]⟩
  let s := (Fintype.card E+O.card)/2
  have pos : 0 < s := by dsimp [s]; omega
  have ne : s ≤ Fintype.card E := by dsimp [s]; omega
  have double : Fintype.card E+O.card = 2*s := by dsimp [s]; omega
  obtain ⟨c,proper,bal⟩ := equitable_request_coloring l r s pos
    (fun a => by have := rows a; omega) (fun a => by have := cols a; omega)
  let d (i : Fin s) := (requestClass c i).card
  have eq (i : Fin s) : requestClass c i = univ.filter (fun e => c e = i) := by ext; simp
  have near (i j : Fin s) : d i ≤ d j+1 := by simpa [d,eq,Fintype.card_subtype] using bal i j
  have total : (∑ i, d i) = Fintype.card E := by
    simpa [d,eq] using sum_card_fiberwise_eq_card_filter univ univ c
  have sizes (i : Fin s) : 1 ≤ d i ∧ d i ≤ 2 := by
    constructor
    · by_contra! h
      have low (j : Fin s) : d j ≤ 1 := by have := near j i; omega
      have hh := sum_lt_sum (s := (univ : Finset (Fin s))) (g := fun _ => 1)
        (fun j _ => low j) ⟨i,mem_univ _,h⟩
      have strict : Fintype.card E < s := by simpa [total] using hh
      omega
    · by_contra! h
      have high (j : Fin s) : 2 ≤ d j := by have := near i j; omega
      have hh := sum_lt_sum (s := (univ : Finset (Fin s))) (f := fun _ => 2)
        (fun j _ => high j) ⟨i,mem_univ _,h⟩
      have strict : s*2 < Fintype.card E := by simpa [total] using hh
      omega
  have count : (∑ i, d i%2) = O.card := by
    have h : (∑ i, (d i%2+d i)) = 2*s := by
      calc _ = ∑ _i : Fin s, 2 := sum_congr rfl fun i _ => by have := sizes i; omega
           _ = _ := by simp [Nat.mul_comm]
    rw [sum_add_distrib,total] at h
    omega
  obtain ⟨h,f,hp,_,odd,used,unused⟩ := prescribe_odd_labels l r c proper O
    (by simpa only [Fintype.card_fin] using ne.trans room) count
  let B := (univ.map h)ᶜ
  have small (j : C) : (requestClass f j).card ≤ 2 := by
    by_cases hj : j ∈ Set.range h
    · obtain ⟨i,rfl⟩ := hj
      rw [used]; exact (sizes i).2
    · simp [unused j hj]
  refine ⟨f,B,hp,fun j => ?_,small,fun j => ?_,?_⟩
  · rw [← odd]
    have := small j
    omega
  · have mem : j ∈ B ↔ j ∉ Set.range h := by simp [B,Set.mem_range]
    rw [mem]
    refine ⟨unused j,?_⟩
    rintro empty ⟨i,rfl⟩
    have z := congrArg Finset.card (empty.symm.trans (used i))
    have p := (sizes i).1
    change 1 ≤ (requestClass c i).card at p
    simp only [card_empty] at z
    omega
  · have cardB : B.card = Fintype.card C-s := by simp [B,card_compl]
    omega

end Conformability
