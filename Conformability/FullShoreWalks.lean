import Conformability.CliqueReduction
import Conformability.SparseNeighborhoods

/-! Three-edge walks from a full vertex with few neighbors in the deficient clique. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

open private count_across transpose_count from Conformability.SparseNeighborhoods

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem three_walks_from_full_vertex {D : ℕ} (order : Fintype.card V + 1 = 2*D)
    (cap : ∀ v, G.degree v ≤ D)
    (clique : ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v)
    {γ : ℝ} (large : 1 ≤ γ*D) (mass : 8*γ*(D : ℝ)^2 ≤ deficiency G D)
    (u v : V) (hu : G.degree u = D) (hv : G.degree v = D)
    (low : ((G.neighborFinset u ∩ deficientSet G D).card : ℝ) ≤ γ*D) :
    γ*(D : ℝ)^2 ≤ ((G.finsetWalkLength 3 u v).card : ℝ) := by
  let X := deficientSet G D
  let N := G.neighborFinset
  let d (w : V) := (N w ∩ X).card
  obtain ⟨xcap, identity, _⟩ := deficient_clique_cut_identity G cap clique
  change X.card ≤ D at xcap
  change deficiency G D + edgeCutSize G X = X.card * (D + 1 - X.card) at identity
  have split (w : V) : d w + (N w \ X).card = G.degree w := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_inter_add_card_sdiff _ _
  have hdle (w : V) : d w ≤ X.card := card_le_card inter_subset_right
  obtain ⟨T, sub, hcount⟩ := exists_subset_card_eq
    (show D - X.card ≤ (N v \ X).card by have := split v; have := hdle v; omega)
  let common (w : V) := (N w ∩ N u).card
  have pair (w : V) (hw : w ∈ T) : X.card ≤ d u + d w + common w := by
    have out := (mem_sdiff.mp (sub hw)).2
    have full : G.degree w = D := by
      have h : ¬ G.degree w < D := by simpa [X, deficientSet] using out
      exact Nat.le_antisymm (cap w) (Nat.le_of_not_gt h)
    let A := N w \ X
    let B := N u \ X
    have hs : A ∪ B ⊆ Xᶜ := by
      intro z hz
      exact mem_compl.mpr ((mem_union.mp hz).elim (fun h => (mem_sdiff.mp h).2)
        (fun h => (mem_sdiff.mp h).2))
    have hi : A ∩ B ⊆ N w ∩ N u := by
      intro z hz
      exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hz).1).1, (mem_sdiff.mp (mem_inter.mp hz).2).1⟩
    have h₁ := card_le_card hs
    have h₂ : (A ∩ B).card ≤ common w := card_le_card hi
    have h₃ := card_union_add_card_inter A B
    have h₄ : d w + A.card = D := (split w).trans full
    have h₅ : d u + B.card = D := (split u).trans hu
    have h₆ := card_compl_add_card X
    omega
  have hsum : T.card * X.card ≤ T.card * d u + (∑ w ∈ T, d w) + ∑ w ∈ T, common w := by
    simpa [sum_add_distrib] using sum_le_sum pair
  have cut : ∑ w ∈ T, d w ≤ edgeCutSize G X := by
    rw [← edgeCutSize_compl G X]
    have hs : T ⊆ Xᶜ := fun _ h => mem_compl.mpr (mem_sdiff.mp (sub h)).2
    unfold edgeCutSize
    have hrow (w : V) : N w \ Xᶜ = N w ∩ X := by ext z; simp
    change _ ≤ ∑ z ∈ Xᶜ, (N z \ Xᶜ).card
    simp_rw [hrow]
    exact sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)
  have walks : ∑ w ∈ T, common w ≤ (G.finsetWalkLength 3 u v).card := by
    rw [count_across, transpose_count G (N u) (N v)]
    apply sum_le_sum_of_subset_of_nonneg (sub.trans sdiff_subset)
    exact fun _ _ _ => Nat.zero_le _
  rw [hcount] at hsum
  have rearr : deficiency G D ≤ X.card + (D-X.card)*d u + (G.finsetWalkLength 3 u v).card := by
    have hi : D+1-X.card = D-X.card+1 := by omega
    rw [hi, Nat.mul_add, Nat.mul_one, Nat.mul_comm X.card (D-X.card)] at identity
    omega
  have term : ((D-X.card : ℕ) : ℝ)*(d u : ℝ) ≤ γ*(D : ℝ)^2 := by
    have hn : ((D-X.card : ℕ) : ℝ) ≤ D := by exact_mod_cast Nat.sub_le D X.card
    change (d u : ℝ) ≤ γ*D at low
    have h := mul_le_mul hn low (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    nlinarith only [h]
  have mass' := Nat.cast_le (α := ℝ).mpr rearr
  push_cast [Nat.cast_sub xcap] at mass' term
  have hd : (X.card : ℝ) ≤ D := by exact_mod_cast xcap
  have hg : (D : ℝ) ≤ γ*D^2 := by
    calc
      _ = 1*(D : ℝ) := (one_mul _).symm
      _ ≤ (γ*D)*D := mul_le_mul_of_nonneg_right large (Nat.cast_nonneg D)
      _ = _ := by ring
  have hn : (0 : ℝ) ≤ γ*D^2 := (Nat.cast_nonneg D).trans hg
  linarith only [mass, mass', term, hd, hg, hn]

end Conformability
