import Conformability.MatchingShore
import Conformability.BlockedCut
import Mathlib.Tactic.Linarith

/-! The exact maximum-cut case of Theorem 2.6, with its degree and order hypotheses. -/

namespace Conformability.MatchingShore

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem product_bound (A : Finset V) : edgeCutSize G A ≤ A.card*Aᶜ.card := by
  have row (x : V) : G.neighborFinset x \ A ⊆ Aᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  simpa [edgeCutSize] using (sum_le_sum (s := A) (g := fun _ => Aᶜ.card)
    (fun x _ => card_le_card (row x)))

private theorem degree_bound (A : Finset V) : edgeCutSize G A ≤ A.card*G.maxDegree := by
  have row (x : V) : (G.neighborFinset x \ A).card ≤ G.maxDegree :=
    (card_le_card sdiff_subset).trans ((G.card_neighborFinset_eq_degree x).le.trans (G.degree_le_maxDegree x))
  simpa [edgeCutSize] using (sum_le_sum (s := A) (g := fun _ => G.maxDegree) (fun x _ => row x))

private theorem complete_of_full_cut (A : Finset V) (size : A.card*Aᶜ.card ≤ edgeCutSize G A) :
    ∀ x ∈ A, ∀ y ∉ A, G.Adj x y := by
  have row (x : V) : G.neighborFinset x \ A ⊆ Aᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp h).2
  intro x hx y hy
  have same : G.neighborFinset x \ A = Aᶜ := by
    apply eq_of_subset_of_card_le (row x)
    by_contra! h
    have strict := sum_lt_sum (s := A) (g := fun _ => Aᶜ.card)
      (fun z _ => card_le_card (row z)) ⟨x,hx,h⟩
    have lt : edgeCutSize G A < A.card*Aᶜ.card := by simpa [edgeCutSize] using strict
    omega
  exact (G.mem_neighborFinset x y).mp (mem_sdiff.mp (same ▸ mem_compl.mpr hy)).1

/-- Every graph at the conjectured degree threshold with a cut of at least
`D(D-1)` edges has an actual total `(D+1)`-coloring, at every order with `D≥2`. -/
theorem extremal_cut_total_coloring (order : Fintype.card V+1 ≤ 2*G.maxDegree)
    (nontrivial : 2 ≤ G.maxDegree) (S : Finset V)
    (cut : G.maxDegree*(G.maxDegree-1) ≤ edgeCutSize G S) :
    Nonempty (TotalColoring G (G.maxDegree+1)) := by
  let D := G.maxDegree
  have cap (u) : G.degree u ≤ D := G.degree_le_maxDegree u
  have pos : 0 < D := by dsimp [D]; omega
  have product := product_bound G S
  have boundS := degree_bound G S
  have boundC := degree_bound G Sᶜ
  rw [edgeCutSize_compl] at boundC
  have left : D-1 ≤ S.card := Nat.le_of_mul_le_mul_right (by
    change (G.maxDegree-1)*G.maxDegree ≤ S.card*G.maxDegree
    rw [Nat.mul_comm (G.maxDegree-1)]
    exact cut.trans boundS) pos
  have right : D-1 ≤ Sᶜ.card := Nat.le_of_mul_le_mul_right (by
    change (G.maxDegree-1)*G.maxDegree ≤ Sᶜ.card*G.maxDegree
    rw [Nat.mul_comm (G.maxDegree-1)]
    exact cut.trans boundC) pos
  have count : S.card + Sᶜ.card = Fintype.card V := by simp
  have notBoth : ¬(S.card = D-1 ∧ Sᶜ.card = D-1) := by
    rintro ⟨a,b⟩
    have product' : D*(D-1) ≤ (D-1)*(D-1) := by
      simpa only [a,b] using cut.trans product
    have small : D ≤ D-1 := Nat.le_of_mul_le_mul_right product' (by dsimp [D]; omega)
    omega
  change Fintype.card V+1 ≤ 2*D at order
  have sizes : (S.card = D ∧ Sᶜ.card+1 = D) ∨ (Sᶜ.card = D ∧ S.card+1 = D) := by omega
  rcases sizes with ⟨a,b⟩ | ⟨a,b⟩
  · apply complete_crossing_cut G S D a b cap (complete_of_full_cut G S ?_)
    have s : Sᶜ.card = D-1 := by omega
    simpa only [a,s] using cut
  · apply complete_crossing_cut G Sᶜ D a (by simpa using b) cap (complete_of_full_cut G Sᶜ ?_)
    rw [edgeCutSize_compl,compl_compl,a,show S.card = D-1 by omega]
    exact cut

end Conformability.MatchingShore
