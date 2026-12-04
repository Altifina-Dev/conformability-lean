import Conformability.SmallClassTransfers
import Conformability.SeparatorSwap

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz aug from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

noncomputable def classNeighbors (c : G.Coloring (Fin (D+1))) (x : V) (l : Fin (D+1)) :=
  (G.neighborFinset x).filter (fun r => c r = l)

/-- Source neighbors whose incidence with the representative's color
prevents an exchange because another neighbor already has that color. -/
noncomputable def repeatedNeighbors (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) (r : V) :=
  (cls c i).filter (fun x => G.Adj x r ∧ 2 ≤ (classNeighbors c x (c r)).card)

theorem repeated_neighbor_budget {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (i : Fin (D+1)) (large : 7 ≤ sz c i)
    (cap : ∀ x, G.degree x ≤ D) (order : D ≤ Fintype.card V) :
    (∑ r, (repeatedNeighbors c i r).card) ≤ 8 * Fintype.card V := by
  classical
  let I := cls c i
  let L := univ.erase i
  let f (x : V) (l : Fin (D+1)) := (classNeighbors c x l).card
  let z (x : V) (l : Fin (D+1)) := if f x l = 0 then 1 else 0
  let k (x : V) (l : Fin (D+1)) := if 2 ≤ f x l then f x l else 0
  have nL : L.card=D := by simp [L]
  have zeros (j : Fin (D+1)) (hj : j ∈ L) :
      ∑ x ∈ I, z x j ≤ 2 + 2*sz c j := by
    have ij : i ≠ j := (mem_erase.mp hj).1.symm
    rw [show (∑ x ∈ I, z x j) = (I.filter (fun x => f x j = 0)).card from
      (card_filter _ _).symm]
    by_cases small : 2*sz c j ≤ sz c i
    · have gap : aug c j + 2 < aug c i := by
        dsimp [aug,evenClassIndicator]
        omega
      have few := nonneighbors_in_smaller_class c hc ij gap
      have subset : I.filter (fun x => f x j = 0) ⊆
          univ.filter (fun x => c x = i ∧ ∀ w, c w = j → ¬G.Adj x w) := by
        intro x hx
        obtain ⟨hs,hn⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hs).2,?_⟩
        intro w cw h
        have pos : 0 < f x j := card_pos.mpr
          ⟨w,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr h,cw⟩⟩
        omega
      exact (card_le_card subset).trans (few.trans (by omega))
    · have b := card_le_card (filter_subset (fun x => f x j = 0) I)
      change _ ≤ sz c i at b
      omega
  have ztot : (∑ x ∈ I, ∑ j ∈ L, z x j) ≤ 4 * Fintype.card V := by
    rw [sum_comm]
    have sup := sum_le_sum zeros
    have total : (∑ j ∈ L, sz c j) ≤ Fintype.card V := by
      rw [← sum_colorClassSize (fun v => c v)]
      exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    rw [sum_add_distrib,← mul_sum] at sup
    simp only [Finset.sum_const,nL,smul_eq_mul] at sup
    omega
  have rowsum (x : V) : (∑ j ∈ L, f x j) ≤ D := by
    change (∑ j ∈ L, ((G.neighborFinset x).filter (fun w => c w = j)).card) ≤ D
    rw [sum_card_fiberwise_eq_card_filter]
    exact (card_le_card (filter_subset _ _)).trans ((G.card_neighborFinset_eq_degree x) ▸ cap x)
  have each (x : V) : (∑ j ∈ L, k x j) ≤ 2 * ∑ j ∈ L, z x j := by
    have p (j : Fin (D+1)) (_ : j ∈ L) :
        k x j + 2 ≤ 2*f x j + 2*z x j := by
      dsimp [k,z]
      split_ifs <;> omega
    have add := sum_le_sum p
    have deg := rowsum x
    simp only [sum_add_distrib,← mul_sum,Finset.sum_const,nL,smul_eq_mul] at add
    omega
  have rowcount (x : V) (hx : x ∈ I) :
      (univ.filter (fun r => G.Adj x r ∧ 2 ≤ f x (c r))).card = ∑ j ∈ L, k x j := by
    let J := L.filter (fun l => 2 ≤ f x l)
    have h := sum_card_fiberwise_eq_card_filter (G.neighborFinset x) J (fun r => c r)
    have eq : (univ.filter (fun r => G.Adj x r ∧ 2 ≤ f x (c r))) =
        (G.neighborFinset x).filter (fun r => c r ∈ J) := by
      ext r
      simp only [mem_filter,mem_univ,true_and,G.mem_neighborFinset,J,L,mem_erase]
      have hxi := (mem_filter.mp hx).2
      constructor
      · rintro ⟨a,b⟩
        exact ⟨a,⟨fun h => c.valid a (hxi.trans h.symm),trivial⟩,b⟩
      · exact fun h => ⟨h.1,h.2.2⟩
    rw [eq,← h]
    change (∑ j ∈ L.filter (fun l => 2 ≤ f x l), f x j) = ∑ j ∈ L, k x j
    rw [sum_filter]
  have count : (∑ r, (repeatedNeighbors c i r).card) = ∑ x ∈ I, ∑ j ∈ L, k x j := by
    calc
      _ = ∑ r : V, ∑ x ∈ I, (if G.Adj x r ∧ 2 ≤ f x (c r) then 1 else 0) := by
        apply sum_congr rfl
        intro r _
        exact card_filter _ _
      _ = ∑ x ∈ I, (univ.filter (fun r => G.Adj x r ∧ 2 ≤ f x (c r))).card := by
        rw [sum_comm]
        apply sum_congr rfl
        intro x _
        exact (card_filter _ _).symm
      _ = _ := sum_congr rfl rowcount
  rw [count]
  have b := sum_le_sum (s := I) (fun x _ => each x)
  rw [← mul_sum] at b
  omega
end Conformability
