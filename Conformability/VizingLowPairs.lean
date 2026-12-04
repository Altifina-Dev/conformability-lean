import Conformability.Pairs
import LeanPool.Vizing.Main

/-! The matching of low nonedges in Corollary 3.11(2). -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

private theorem pair_exists {V : Type*} (e : Sym2 V) : ∃ x y, e=s(x,y) := by
  induction e using Sym2.inductionOn with
  | _ x y => exact ⟨x,y,rfl⟩

/-- A largest class in Vizing's coloring gives an indexed matching with
at least the average class size, including for the empty graph. -/
theorem vizing_large_matching {V : Type*} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj] :
    ∃ k, HasMatchingOfSize R k ∧ R.edgeFinset.card ≤ (R.maxDegree+1)*k := by
  classical
  obtain ⟨c⟩ := LeanPool.Vizing.lineGraph_colorable R
  let classes (i : Fin (R.maxDegree+1)) := univ.filter (fun e : R.edgeSet => c e = i)
  obtain ⟨i,_,maxi⟩ := exists_max_image (univ : Finset (Fin (R.maxDegree+1))) (fun j => (classes j).card) univ_nonempty
  let M := classes i
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset R.edgeSet) (univ : Finset (Fin (R.maxDegree+1))) c
  simp only [mem_univ,filter_true,card_univ] at count
  have bd : R.edgeFinset.card ≤ (R.maxDegree+1)*M.card := calc
    _ = Fintype.card R.edgeSet := R.edgeFinset_card
    _ = ∑ j, (classes j).card := count.symm
    _ ≤ ∑ _j : Fin (R.maxDegree+1), M.card := sum_le_sum (fun j _ => maxi j (mem_univ _))
    _ = _ := by simp
  let t := (Fintype.equivFin M).symm
  let edge (a : Fin M.card) : R.edgeSet := (t (Fin.cast (Fintype.card_coe M).symm a)).val
  have edgeInj : Function.Injective edge :=
    Subtype.val_injective.comp (t.injective.comp (Fin.cast_injective _))
  have same (a : Fin M.card) : c (edge a) = i := (mem_filter.mp (t (Fin.cast _ a)).property).2
  choose x y pair using fun a => pair_exists (edge a).val
  have adj (a : Fin M.card) : R.Adj (x a) (y a) := by
    change s(x a,y a) ∈ R.edgeSet
    rw [← pair]
    exact (edge a).property
  let endpt (a : Fin M.card × Bool) := if a.2 then y a.1 else x a.1
  have belongs (a : Fin M.card × Bool) : endpt a ∈ (edge a.1).val := by
    rw [pair]
    rcases a with ⟨z,flag⟩
    cases flag <;> simp [endpt]
  have inj : Function.Injective endpt := by
    rintro ⟨a,p⟩ ⟨d,q⟩ eq
    by_cases ad : a = d
    · subst d
      cases p <;> cases q <;> simp_all [endpt,(adj a).ne,(adj a).ne.symm]
    · have h : R.lineGraph.Adj (edge a) (edge d) := lineGraph_adj_iff_exists.mpr
        ⟨fun h => ad (edgeInj h),endpt (a,p),belongs (a,p),eq ▸ belongs (d,q)⟩
      exact False.elim (c.valid h ((same a).trans (same d).symm))
  exact ⟨M.card,⟨⟨endpt,inj⟩,fun a => by simpa [endpt] using adj a⟩,bd⟩

/-- The source's minimum and maximum degree bounds for the low complement
already give the needed number of disjoint independent pairs. -/
theorem numerous_low_pairs {V : Type*} [Fintype V] (R : SimpleGraph V) [DecidableRel R.Adj]
    (m z t need : ℕ) (lower : ∀ v, m-z ≤ R.degree v) (upper : ∀ v, R.degree v ≤ m+t)
    (room : 2*(m+t+1)*need < Fintype.card V*(m-z)) :
    ∃ k, need < k ∧ HasMatchingOfSize R k := by
  obtain ⟨k,matching,edges⟩ := vizing_large_matching R
  have lowerEdges : Fintype.card V*(m-z) ≤ 2*R.edgeFinset.card := calc
    _ = ∑ _v : V,(m-z) := by simp
    _ ≤ ∑ v,R.degree v := sum_le_sum (fun v _ => lower v)
    _ = _ := R.sum_degrees_eq_twice_card_edges
  have Δ := R.maxDegree_le_of_forall_degree_le _ upper
  refine ⟨k,?_,matching⟩
  by_contra! h
  have bound := Nat.mul_le_mul (Nat.add_le_add_right Δ 1) h
  have hit := Nat.mul_le_mul_left 2 (edges.trans bound)
  rw [← Nat.mul_assoc] at hit
  omega

end Conformability
