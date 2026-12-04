import Conformability.SignedBalance
import Conformability.BipartiteIncidences
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Signed request totals, signs of balanced demands, and per-color edge counts in §6. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {J : SimpleGraph V} [DecidableRel J.Adj] {r : ℕ}

noncomputable def demand (f : J.lineGraph.Coloring (Fin r)) (A B : Finset V) (i : Fin r) : ℤ :=
  ((A.card : ℤ) - B.card) -
    (((endpoints f i ∩ A).card : ℤ) - (endpoints f i ∩ B).card)

def sideSign (A B : Finset V) (v : V) : ℤ :=
  (if v ∈ A then 1 else 0) - (if v ∈ B then 1 else 0)

private theorem sum_endpoints (f : J.lineGraph.Coloring (Fin r)) (S : Finset V) :
    ∑ i, (endpoints f i ∩ S).card = ∑ v ∈ S, J.degree v := by
  have convert (i : Fin r) : endpoints f i ∩ S = S.filter (fun v => v ∈ endpoints f i) := by
    ext v
    simp [and_comm]
  simp_rw [convert, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [← card_filter]
  have eq : univ.filter (fun c : Fin r => v ∈ endpoints f c) = (missingColors J f v)ᶜ := by
    ext c
    simp [mem_endpoints]
  rw [eq,card_compl,Fintype.card_fin,card_missingColors]
  have bound : J.degree v ≤ r := by
    simpa only [card_incidenceSet_eq_degree, Fintype.card_fin] using
      Fintype.card_le_of_injective _ (incidentColor_injective J f v)
  omega

theorem sum_demand (f : J.lineGraph.Coloring (Fin r)) (A B : Finset V) :
    (∑ i, demand f A B i) = r*((A.card : ℤ)-B.card) -
      ∑ e ∈ J.edgeFinset, ExceptionalEdges.signedEdge (sideSign A B) e := by
  rw [BipartiteAuxiliary.sum_edge_weights]
  have cov (S : Finset V) :
      (∑ i, ((endpoints f i ∩ S).card : ℤ)) = ∑ v ∈ S, (J.degree v : ℤ) := by
    exact_mod_cast sum_endpoints f S
  have row (S : Finset V) : (∑ v, (J.degree v : ℤ) * (if v ∈ S then 1 else 0)) =
      ∑ v ∈ S, (J.degree v : ℤ) := by simp [mul_ite]
  simp only [demand, sideSign, mul_sub, sum_sub_distrib, cov, row, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul]

theorem demand_spread (f : J.lineGraph.Coloring (Fin r)) (A B : Finset V)
    (balanced : ∀ i j, |(((endpoints f i ∩ A).card : ℤ) - (endpoints f i ∩ B).card) -
        (((endpoints f j ∩ A).card : ℤ) - (endpoints f j ∩ B).card)| ≤ 2) (i j : Fin r) :
    |demand f A B i - demand f A B j| ≤ 2 := by
  obtain ⟨hl,hh⟩ := abs_le.mp (balanced i j)
  unfold demand
  exact abs_le.mpr ⟨by omega,by omega⟩

/-- A mean below minus one and a spread of two force all integer demands to be nonpositive. -/
theorem demands_nonpositive (t : Fin r → ℤ) (spread : ∀ i j, |t i - t j| ≤ 2)
    (mean : ∑ i, t i < -(r : ℤ)) (i : Fin r) : t i ≤ 0 := by
  by_contra! h
  have each (j : Fin r) : -1 ≤ t j := by
    have := (abs_le.mp (spread i j)).2
    omega
  have tot := sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => each j)
  simp at tot
  omega

theorem demands_nonnegative (t : Fin r → ℤ) (spread : ∀ i j, |t i - t j| ≤ 2)
    (mean : (r : ℤ) < ∑ i, t i) (i : Fin r) : 0 ≤ t i := by
  by_contra! h
  have each (j : Fin r) : t j ≤ 1 := by
    have := (abs_le.mp (spread j i)).2
    omega
  have tot := sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => each j)
  simp at tot
  omega

omit [DecidableEq V] in
/-- The size spread from Lemma 6.1 bounds the edge count of every single color
in terms of the total edge count in that allocation side. -/
theorem color_class_cap (f : J.lineGraph.Coloring (Fin r))
    (spread : ∀ i j, |((colorClass f i).card : ℤ) - (colorClass f j).card| ≤ 3) (i : Fin r) :
    r*(colorClass f i).card ≤ J.edgeFinset.card + 3*r := by
  have total : (∑ j, (colorClass f j).card) = J.edgeFinset.card := by
    classical
    rw [← J.edgeSet_univ_card]
    exact (card_eq_sum_card_fiberwise (s := (univ : Finset J.edgeSet)) (t := univ)
      (f := fun e => f e) (fun _ _ => mem_univ _)).symm
  have all (j : Fin r) : (colorClass f i).card ≤ (colorClass f j).card + 3 := by
    have := (abs_le.mp (spread i j)).2
    omega
  have h := sum_le_sum (s := (univ : Finset (Fin r))) (fun j _ => all j)
  simpa [sum_add_distrib, total, Nat.mul_comm] using h

end Conformability.SignedRequests
