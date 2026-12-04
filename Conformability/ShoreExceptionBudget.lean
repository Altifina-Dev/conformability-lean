import Conformability.ExceptionalShoreLabels

/-! Counting nonneighbors, low-degree positions, and incidence exclusions in §6 Step 5. -/

namespace Conformability.ExceptionalLabels

open Finset SimpleGraph
open scoped Classical

variable {V I : Type*} [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- A special color may have nearly a whole shore forbidden by its exceptional
owner. Its placements are chosen first in the remaining low-degree positions.
The usual small row and column bounds suffice for all other colors. -/
theorem color_away_from_centers (X : Finset I) (neighbors : I → Finset V) (m : I → ℕ)
    (B : V → Finset I) (k h e d g heavy seen : ℕ) (total : ∑ i,m i=Fintype.card V)
    (mult : ∀ i, m i ≤ k) (row : ∀ v, (B v).card ≤ h)
    (col : ∀ i, (univ.filter (fun v => i ∈ B v)).card ≤ e) (degree : ∀ v, G.degree v ≤ d)
    (few : (univ.filter (fun v => g < G.degree v)).card ≤ heavy)
    (size : ∀ i ∈ X, (neighbors i).card ≤ seen)
    (choices : seen+heavy+e+X.card*k+k*g ≤ Fintype.card V)
    (room : X.card*k+h*k+e+2*d*k < Fintype.card V) :
    ∃ c : G.Coloring I, (∀ i, (univ.filter (fun v => c v=i)).card=m i) ∧
      (∀ v, c v ∉ B v) ∧ ∀ i ∈ X, ∀ v, c v=i → v ∉ neighbors i := by
  let bad := univ.filter (fun v => g < G.degree v)
  let denied (i : I) := univ.filter (fun v => i ∈ B v)
  let T (i : I) := (neighbors i ∪ bad ∪ denied i)ᶜ
  have info {v i} (hv : v ∈ T i) : v ∉ neighbors i ∧ G.degree v ≤ g ∧ i ∉ B v := by
    simpa [T,bad,denied,not_or] using hv
  have sumBound (S : Finset I) : ∑ i ∈ S,m i ≤ S.card*k :=
    (sum_le_sum (s := S) (g := fun _ => k) (fun i _ => mult i)).trans_eq (by simp)
  have give (i) (hi : i ∈ X) : (∑ j ∈ X,m j)+m i*g ≤ (T i).card := by
    have unions := (card_union_le (neighbors i ∪ bad) (denied i)).trans (Nat.add_le_add_right
      (card_union_le (neighbors i) bad) _)
    have bd : (neighbors i ∪ bad ∪ denied i).card ≤ seen+heavy+e :=
      unions.trans (Nat.add_le_add (Nat.add_le_add (size i hi) few) (col i))
    have enough := Nat.add_le_add (sumBound X) (Nat.mul_le_mul_right g (mult i))
    dsimp only [T]
    rw [card_compl]
    omega
  obtain ⟨c,counts,safe,special⟩ := color_shore_with_candidates G X T m B k (h*k) e d g total mult
    (fun v => (sumBound _).trans (Nat.mul_le_mul_right k (row v))) (fun i _ => col i) degree
    (fun _ _ _ h => (info h).2.2)
    (fun _ _ v h => (card_le_card inter_subset_left).trans ((G.card_neighborFinset_eq_degree v).le.trans (info h).2.1))
    give (by have := sumBound X; omega)
  exact ⟨c,counts,safe,fun i hi v eq => (info (special i hi v eq)).1⟩

end Conformability.ExceptionalLabels
