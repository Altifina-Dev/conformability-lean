import Conformability.Pairs
import Conformability.VizingLowPairs

/-! Counting edges from free vertices to a matching in §4.3. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private insert_pair rotate_pair from Conformability.Pairs

/-- If every matching with fewer than K edges would have more incidences
from its free vertices than its matched pairs can support, R contains K
independent edges. Each pair can absorb at most max(2,Δ(R)) incidences
in the absence of an augmenting path of length one or three. -/
theorem matching_from_free_incidence {V : Type*} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj]
    (b M K : ℕ) (floor : ∀ v, b ≤ R.degree v) (ceil : ∀ v, R.degree v ≤ M) (two : 2 ≤ M)
    (room : ∀ k<K, k*M < (Fintype.card V-2*k)*b) : HasMatchingOfSize R K := by
  classical
  have build (k : ℕ) (hk : k≤K) : HasMatchingOfSize R k := by
    induction k with
    | zero => exact ⟨⟨fun p => p.1.elim0,fun p => p.1.elim0⟩,fun i => i.elim0⟩
    | succ k ih =>
      obtain ⟨e,adj⟩ := ih (by omega)
      let E := univ.map e
      let F := Eᶜ
      have unused (v) (fv : v ∈ F) (z) : e z ≠ v :=
        fun eq => (mem_compl.mp fv) (mem_map.mpr ⟨z,mem_univ _,eq⟩)
      by_contra fail
      have cover (v : V) (fv : v ∈ F) (w : V) (h : R.Adj v w) : w ∈ E := by
        by_contra hx
        exact fail (insert_pair e adj h (unused v fv) (unused w (mem_compl.mpr hx)))
      have row (v : V) (fv : v ∈ F) :
          b ≤ ∑ j : Fin k, ((if R.Adj v (e (j,false)) then 1 else 0)+(if R.Adj v (e (j,true)) then 1 else 0)) := by
        have subset : R.neighborFinset v ⊆ E := fun w hw => cover v fv w ((R.mem_neighborFinset v w).mp hw)
        have eq : E.filter (R.Adj v) = R.neighborFinset v := by
          ext w; simp only [mem_filter,mem_neighborFinset]
          exact ⟨And.right,fun h => ⟨cover v fv w h,h⟩⟩
        calc b ≤ R.degree v := floor v
             _ = (E.filter (R.Adj v)).card := by rw [eq,R.card_neighborFinset_eq_degree]
             _ = _ := by
               simp only [E,filter_map,card_map,card_filter]
               rw [Fintype.sum_prod_type]
               apply sum_congr rfl
               intro j _
               rw [Fintype.sum_bool]
               by_cases h : R.Adj v (e (j,false)) <;> by_cases g : R.Adj v (e (j,true)) <;>
                 simp [Function.comp_apply,h,g]
      let N (v : V) := F.filter (R.Adj v)
      have deg (v) : (N v).card ≤ M :=
        (card_le_card (fun w hw => (R.mem_neighborFinset v w).mpr (mem_filter.mp hw).2)).trans (ceil v)
      have column (j : Fin k) : (N (e (j,false))).card+(N (e (j,true))).card ≤ M := by
        by_cases h : (N (e (j,false))).Nonempty
        · by_cases h' : (N (e (j,true))).Nonempty
          · obtain ⟨x,hx⟩ := h
            obtain ⟨y,hy⟩ := h'
            have same {u v} (hu : u ∈ N (e (j,false))) (hv : v ∈ N (e (j,true))) : u=v := by
              by_contra diff
              exact fail (rotate_pair e adj diff (unused u (mem_filter.mp hu).1) (unused v (mem_filter.mp hv).1)
                (j,false) (mem_filter.mp hu).2.symm (mem_filter.mp hv).2.symm)
            have one := card_le_one.mpr (fun z hz w hw => (same hz hy).trans (same hw hy).symm)
            have other := card_le_one.mpr (fun z hz w hw => (same hx hz).symm.trans (same hx hw))
            omega
          · rw [not_nonempty_iff_eq_empty.mp h',card_empty,add_zero]
            exact deg _
        · rw [not_nonempty_iff_eq_empty.mp h,card_empty,zero_add]
          exact deg _
      have double : F.card*b ≤ ∑ j : Fin k, ((N (e (j,false))).card+(N (e (j,true))).card) := by
        have cost := sum_le_sum row
        simp only [sum_const,nsmul_eq_mul] at cost
        apply cost.trans
        rw [sum_comm]
        apply sum_le_sum
        intro j _
        simp only [N,card_filter,sum_add_distrib]
        apply le_of_eq
        have swap (v w : V) : (if R.Adj v w then 1 else 0 : ℕ) = if R.Adj w v then 1 else 0 := by
          by_cases h : R.Adj v w
          · simp [h,h.symm]
          · have no : ¬R.Adj w v := fun ha => h ha.symm
            rw [ite_eq_right h,ite_eq_right no]
        congr 1 <;> apply sum_congr rfl <;> intro v _ <;> exact swap _ _
      have upper := sum_le_sum (s := (univ : Finset (Fin k))) (fun j _ => column j)
      simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at upper
      have free : F.card=Fintype.card V-2*k := by
        simp [F,E,card_compl,Fintype.card_prod,Nat.mul_comm]
      have contra := room k (by omega)
      have bound : F.card*b ≤ k*M := double.trans upper
      rw [free] at bound
      exact (Nat.not_lt_of_ge bound) contra
  exact build K le_rfl

end Conformability
