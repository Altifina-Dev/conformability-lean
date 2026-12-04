import Conformability.ExceptionalNeighborCounts
import Conformability.MaximumCutDeficits

/-! A physical assignment below the §6 target, valid for every fixed exceptional-edge set. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem slots_from_gap (D t k c : ℕ) (ht : t ≤ D) (hc : c ≤ k)
    (margin : (D+1)*c ≤ k*(t+1)) : k*(D-t) ≤ (D+1)*(k-c) := by
  rw [Nat.mul_sub, Nat.mul_sub]
  have h₁ := Nat.mul_le_mul_left k ht
  have h₂ := Nat.mul_le_mul_left (D+1) hc
  rw [Nat.mul_add,Nat.mul_one] at margin
  have eq : (D+1)*k = k*D+k := by ring
  rw [eq] at h₂
  rw [eq]
  omega

/-- For every fixed choice of exceptional-exceptional edges the genuine auxiliary graph
has a feasible assignment strictly below the target, even after reserving one vertex
per ordinary shore. The two margins compare exceptional load with each color family. -/
theorem exists_lower_cut_allocation (A U : Finset V) (D t k : ℕ)
    (cap : ∀ u, G.degree u ≤ D) (best : ∀ S, edgeCutSize G S ≤ edgeCutSize G A)
    (half : 2*t ≤ D) (high : ∀ u ∈ U, t < D-(crossNeighbors G A u).card)
    (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ D+1)
    (margin₁ : (D+1)*U.card ≤ k*(t+1)) (margin₂ : (D+1)*U.card ≤ (D+1-k)*(t+1))
    (largeA : 1 < (A \ U).card) (largeB : 1 < (Aᶜ \ U).card)
    (S : Finset (Sym2 (Vertex G D)))
    (chosen : S ⊆ inner (graph G A U D) (exceptional G U D)) :
    let J := graph G A U D
    let C := exceptional G U D
    let w := signedEdge (sign G A U D)
    ∃ F ⊆ J.edgeFinset, F ∩ inner J C = S ∧
      (∀ u ∈ C, (J.incidenceFinset u ∩ F).card = k) ∧
      (∑ e ∈ F, w e) < ((Aᶜ \ U).card : ℤ) - 1 + k*(((A \ U).card:ℤ)-(Aᶜ \ U).card) := by
  intro J C w
  let sg := sign G A U D
  have h₁ : C.card ≤ k := by simpa [C] using cap₁
  have h₂ : k+C.card ≤ D+1 := by simpa [C] using cap₂
  let st := exceptionalStar J C S chosen sg (sign_bounds G A U D) (exceptional_sign G A U D)
    (D+1) k (exceptional_degree G A U D cap) h₁ h₂ (neutral_edges G A U D)
  let L : ℤ := (∑ u : C, (st u).lower) - (bucket J C sg (-1)).card
  let H : ℤ := (∑ u : C, (st u).upper) + (bucket J C sg 1).card
  let l := L - 2*(bucket J C sg (-2)).card
  have ordered : L ≤ H := by
    have h := sum_le_sum (s := (univ : Finset C)) (fun u _ => (st u).lower_le_upper)
    dsimp only [L,H]
    omega
  have range : l ≤ l ∧ l ≤ H + 2*(bucket J C sg 2).card ∧ (L < H ∨ (l-L)%2 = 0) := by
    dsimp only [l]
    omega
  obtain ⟨F,sub,fixed,quota,weight⟩ := allocate_signed_edges J C S chosen sg
    (sign_bounds G A U D) (exceptional_sign G A U D) (D+1) k (exceptional_degree G A U D cap)
    h₁ h₂ (neutral_edges G A U D) l range
  refine ⟨F,sub,fixed,quota,?_⟩
  have base := physical_lower_share G A U D k (D-t) cap cap₁ cap₂
    (fun u hu => maximum_cut_neighbor_cap G A D t cap best half (high u hu))
    (slots_from_gap D t k U.card (by omega) cap₁ margin₁)
    (slots_from_gap D t (D+1-k) U.card (by omega) (by omega) margin₂) S chosen
  let a : ℤ := (A \ U).card
  let b : ℤ := (Aᶜ \ U).card
  change ((D:ℤ)+1)*l ≤ (k:ℤ)*(D*a-D*b) at base
  have above := SignedAllocation.target_above_mean (D:ℤ) (k:ℤ) a b (by omega) (by omega)
    (by omega) (by dsimp only [a]; exact_mod_cast largeA) (by dsimp only [b]; exact_mod_cast largeB)
  change (∑ e ∈ F, signedEdge sg e) < b-1+k*(a-b)
  rw [weight]
  by_contra! contra
  have rev := mul_le_mul_of_nonneg_left contra (show 0 ≤ (D:ℤ)+1 by omega)
  nlinarith only [base,above,rev]

end Conformability.BipartiteAuxiliary
