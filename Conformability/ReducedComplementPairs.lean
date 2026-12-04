import Conformability.AugmentedMatchingBound
import Mathlib.Tactic.Linarith

/-! Independent pairs with at most one high endpoint on the two shores of §4.3. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

def reducedComplement {V : Type*} (J : SimpleGraph V) (Z : Finset V) : SimpleGraph V where
  Adj u v := Jᶜ.Adj u v ∧ (u ∉ Z ∨ v ∉ Z)
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun v h => Jᶜ.loopless.irrefl v h.1⟩

private theorem reduced_degrees {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (D b : ℕ) (size : Fintype.card V=D+1+b)
    (cap : ∀ v, J.degree v ≤ D) (high : ∀ v ∈ Z, J.degree v + Z.card ≤ D) :
    ∀ v, b ≤ (reducedComplement J Z).degree v ∧ (reducedComplement J Z).degree v ≤ Jᶜ.degree v := by
  classical
  let R := reducedComplement J Z
  intro v
  have count := J.degree_compl v
  rw [size] at count
  have lower : (R.neighborFinset v) ⊆ Jᶜ.neighborFinset v := fun w hw =>
    (Jᶜ.mem_neighborFinset v w).mpr ((R.mem_neighborFinset v w).mp hw).1
  refine ⟨?_,card_le_card lower⟩
  by_cases hv : v ∈ Z
  · have cover : Jᶜ.neighborFinset v ⊆ R.neighborFinset v ∪ Z := by
      intro w hw
      by_cases marked : w ∈ Z
      · exact mem_union_right _ marked
      · exact mem_union_left _ ((R.mem_neighborFinset v w).mpr ⟨(Jᶜ.mem_neighborFinset v w).mp hw,.inr marked⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    change Jᶜ.degree v ≤ R.degree v+Z.card at bound
    have := high v hv
    change b ≤ R.degree v
    omega
  · have all : Jᶜ.neighborFinset v ⊆ R.neighborFinset v := fun w hw =>
      (R.mem_neighborFinset v w).mpr ⟨(Jᶜ.mem_neighborFinset v w).mp hw,.inl hv⟩
    have bd : Jᶜ.degree v ≤ R.degree v := card_le_card all
    have := cap v
    change b ≤ R.degree v
    omega

/-- On either shore, the surplus b over Δ+1 can be paired off by independent
pairs with at most one high endpoint. -/
theorem reduced_nonedge_matching {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (Z : Finset V)
    (D b : ℕ) (size : Fintype.card V=D+1+b) (half : b ≤ D+1) (cap : ∀ v, J.degree v ≤ D)
    (high : ∀ v ∈ Z, J.degree v+Z.card ≤ D) : HasMatchingOfSize (reducedComplement J Z) b := by
  classical
  exact hasMatchingOfSize_of_degree b (fun v => (reduced_degrees J Z D b size cap high v).1) (by omega)

private theorem spare_pair_room (D b k : ℕ) (pos : 0<b) (tiny : 24*b ≤ D) (sm : k<b+min b 2) :
    k*(b+D/2) < ((D+1+b)-2*k)*b := by
  have twice : 2*k ≤ 3*b := by omega
  have half := Nat.div_mul_le_self D 2
  have order : 2*k ≤ D+1+b := by omega
  have recover := Nat.sub_add_cancel order
  have gap : b*(D/2)*3 + 7*b*b < 2*b*D := by
    nlinarith only [Nat.mul_le_mul_left b tiny,Nat.mul_le_mul_left b half,pos,
      Nat.mul_pos pos pos]
  have upper := Nat.mul_le_mul_right (b+D/2) twice
  have lower := Nat.mul_le_mul_left b twice
  nlinarith only [recover,congrArg (fun x : ℕ => x*b) recover,upper,lower,gap,pos]

/-- On the inner shore enough additional pairs survive to skip the one or
two positions forbidden by each rare prescribed pair label. -/
theorem reduced_nonedge_candidates {V : Type*} [Fintype V] (J : SimpleGraph V) [DecidableRel J.Adj] (Z : Finset V)
    (D b : ℕ) (size : Fintype.card V=D+1+b) (pos : 0<b) (tiny : 24*b ≤ D)
    (cap : ∀ v, J.degree v ≤ D) (high : ∀ v ∈ Z, J.degree v+Z.card ≤ D)
    (inner : ∀ v, 2*(D-J.degree v) ≤ D) : HasMatchingOfSize (reducedComplement J Z) (b+min b 2) := by
  classical
  have bounds := reduced_degrees J Z D b size cap high
  have ceil (v : V) : (reducedComplement J Z).degree v ≤ b+D/2 := by
    have c := J.degree_compl v
    rw [size] at c
    have := cap v
    have := inner v
    exact (bounds v).2.trans (by omega)
  apply matching_from_free_incidence _ b (b+D/2) _ (fun v => (bounds v).1) ceil (by omega)
  · rw [size]
    exact fun k hk => spare_pair_room D b k pos tiny hk

end Conformability
