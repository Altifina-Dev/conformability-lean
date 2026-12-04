import Conformability.NoCenterTotal
import Conformability.MaximumCompleteCut

/-! A total coloring at a balanced-shore cut with uniformly small crossing deficits. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical
open private product_bound from Conformability.MaximumCompleteCut

/-- At every sufficiently large maximum degree, a balanced-shore graph has a total
`(D+1)`-coloring when all crossing degrees are at least `(1-δ)D` and at least
`D/2` crossing edges are missing. Edges inside both shores are unrestricted
apart from the maximum-degree bound. The proof needs no conformability assumption. -/
theorem balanced_cut_total_coloring :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (A : Finset (Fin n)), let D := G.maxDegree
      N ≤ D → A.card=D → Aᶜ.card+1=D →
      D ≤ 2*(A.card*Aᶜ.card-edgeCutSize G A) →
      (∀ v, ((D-(crossNeighbors G A v).card : ℕ):ℝ) ≤ δ*D) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η,hη,N,finish⟩ := total_without_centers
  let δ : ℝ := min (1/100) (η/64)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have h₁ : δ ≤ 1/100 := min_le_left _ _
  have h₂ : δ ≤ η/64 := min_le_right _ _
  obtain ⟨p,hp⟩ := exists_nat_ge (max (64/η) (1/δ))
  refine ⟨δ,hδ,max N (max 100 p),?_⟩
  intro n G _ A D large a b missing minimum
  let k := D/2
  let t := ⌊δ*D⌋₊
  let m := A.card*Aᶜ.card-edgeCutSize G A
  have cap (u) : G.degree u ≤ D := G.degree_le_maxDegree u
  have nonneg : 0 ≤ δ*(D:ℝ) := mul_nonneg hδ.le (by positivity)
  have ttop : (t:ℝ) ≤ δ*D := Nat.floor_le nonneg
  have pp : (p:ℝ) ≤ D := by exact_mod_cast (show p≤D by omega)
  have etaD : (64:ℝ) ≤ D*η := (div_le_iff₀ hη).mp ((le_max_left _ _).trans (hp.trans pp))
  have deltaD : (1:ℝ) ≤ D*δ := (div_le_iff₀ hδ).mp ((le_max_right _ _).trans (hp.trans pp))
  have positive : 0 < t := Nat.le_floor (by simpa [mul_comm] using deltaD)
  have low (v : Fin n) : D-(crossNeighbors G A v).card ≤ t := Nat.le_floor (minimum v)
  have tfrac := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ (D:ℝ) by positivity)
  have ts : 100*t ≤ D := by exact_mod_cast (show 100*(t:ℝ) ≤ D by linarith only [ttop,tfrac])
  have teta := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ (D:ℝ) by positivity)
  have Dlarge : 100 ≤ D := by omega
  have ncard : A.card+Aᶜ.card=n := by simp
  have mm : edgeCutSize G A + m = A.card*Aᶜ.card := by
    have := product_bound G A
    dsimp [m]
    omega
  have hi : max A.card Aᶜ.card = D := by omega
  have bound : n*D-2*edgeCutSize G A ≤ (k-1)*(8*t+3-3) := by
    have identity := total_cross_deficit G A D cap
    rw [Fintype.card_fin] at identity
    have sum := sum_le_sum (s := (univ : Finset (Fin n))) (g := fun _ => t) (fun v _ => low v)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at sum
    have mult : n*t ≤ (8*(k-1))*t := Nat.mul_le_mul_right _ (show n ≤ 8*(k-1) by dsimp [k]; omega)
    rw [show (8*(k-1))*t = (k-1)*(8*t+3-3) by rw [Nat.add_sub_cancel]; ring] at mult
    omega
  have n0 : N ≤ max A.card Aᶜ.card := by omega
  have rows : (t:ℝ)+1 ≤ η*(max A.card Aᶜ.card:ℕ) := by rw [hi]; linarith only [ttop,teta,etaD]
  have cols : ((2*(8*t+3)+8:ℕ):ℝ) ≤ η*(max A.card Aᶜ.card:ℕ) := by
    rw [hi]
    push_cast
    linarith only [ttop,teta,etaD]
  exact finish G A D k 1 m t 8 (8*t+3) cap (by decide) (by omega) b mm
    (by dsimp [k]; omega) (by dsimp [k,m]; omega) positive low (by dsimp [k]; omega)
    (by dsimp [k]; omega) (by dsimp [k]; omega) (by decide) (by omega) (by dsimp [k]; omega)
    bound (by omega) n0 (by omega) rows cols

end Conformability.BipartiteAuxiliary
