import Conformability.MeasuredAllocation
import Conformability.AllocationLowerBound

/-! The lower attainable weight is at most the proportional share of the actual graph weight. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical
open private sum_split_centers signed_sum from Conformability.MeasuredAllocation
open private value_at_exceptional from Conformability.ExceptionalEdges

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

theorem decomposition_total (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0) :
    let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
    (∑ e ∈ J.edgeFinset, signedEdge sign e) = (∑ u : U, (((s u).pos.card : ℤ)-(s u).neg.card)) +
      (bucket J U sign 1).card - (bucket J U sign (-1)).card + 2*(bucket J U sign 2).card -
      2*(bucket J U sign (-2)).card := by
  let w := signedEdge sign
  let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
  have localWeight (u : U) : (∑ e ∈ J.edgeFinset ∩ free J U u.val, w e) =
      ((s u).pos.card : ℤ)-(s u).neg.card := by
    let T := free J U u.val
    have vals := value_at_exceptional J sign bounds (zeroU _ u.property) (U := U)
    have sub : T ⊆ J.edgeFinset := sdiff_subset.trans (J.incidenceFinset_subset u.val)
    rw [inter_eq_right.mpr sub]
    have sum := signed_sum T w (fun e he => by dsimp only [w]; have := vals e he; omega)
    have no (a : ℤ) (ha : a < -1 ∨ 1 < a) : T.filter (fun e => w e = a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he
      have := vals e he
      unfold w
      omega
    change (∑ e ∈ T, w e) = ((T.filter fun e => w e = 1).card : ℤ) - (T.filter fun e => w e = -1).card
    simpa [no 2 (by decide), no (-2) (by decide)] using sum
  have vals (e : Sym2 V) : -2 ≤ w e ∧ w e ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ a b => have := bounds a; have := bounds b; simp only [w, signedEdge, Sym2.lift_mk]; omega
  have ord := signed_sum (ordinary J U) w (fun e _ => vals e)
  have split := sum_split_centers J U J.edgeFinset (fun _ h => h) sign zeroU
  have osub : ordinary J U ⊆ J.edgeFinset := filter_subset _ _
  rw [inter_eq_right.mpr osub] at split
  change (∑ e ∈ J.edgeFinset, w e) = (∑ u : U, ∑ e ∈ J.edgeFinset ∩ free J U u.val, w e) +
    ∑ e ∈ ordinary J U, w e at split
  rw [sum_congr rfl (fun u _ => localWeight u), ord] at split
  change (∑ e ∈ J.edgeFinset, w e) = (∑ u : U, (((s u).pos.card : ℤ)-(s u).neg.card)) +
    (bucket J U sign 1).card - (bucket J U sign (-1)).card + 2*(bucket J U sign 2).card -
    2*(bucket J U sign (-2)).card
  unfold bucket
  dsimp only [w] at split ⊢
  omega

theorem lower_share_of_graph (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0)
    (slots : let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
             ∀ u : U, (k : ℤ)*(s u).neg.card ≤ q*(s u).quota ∧
               ((q : ℤ)-k)*(s u).pos.card ≤ q*(((s u).neg.card : ℤ)+(s u).zero.card+
                   (s u).pos.card-(s u).quota)) :
    let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
    (q : ℤ)*((∑ u : U, (s u).lower) - (bucket J U sign (-1)).card - 2*(bucket J U sign (-2)).card) ≤
      k*(∑ e ∈ J.edgeFinset, signedEdge sign e) := by
  let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
  have lower := SignedAllocation.weighted_lower (univ : Finset U) s q k (by omega) (by omega)
    (bucket J U sign (-1)).card (bucket J U sign 1).card (bucket J U sign (-2)).card
    (bucket J U sign 2).card (fun u _ => (slots u).1) (fun u _ => (slots u).2)
  rw [decomposition_total J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral]
  exact lower

end Conformability.ExceptionalEdges
