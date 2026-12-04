import Conformability.OneCoreBoundaryChoice
import Conformability.PhysicalBoundaryData

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {S : Type*} [Fintype S]

/-- At small deficiency fewer than k+1 vertices exceed the threshold D/k. -/
theorem core_high_budget (J : SimpleGraph S) [DecidableRel J.Adj] (D k : ℕ) (pos : 0 < k)
    (budget : deficiency J D < D) :
    (univ.filter (fun v => D/k < D-J.degree v)).card ≤ k := by
  classical
  let Z := univ.filter (fun v => D/k < D-J.degree v)
  have short : Z.card*(D/k+1) ≤ deficiency J D := by
    calc _ = ∑ _v ∈ Z, (D/k+1) := by simp
         _ ≤ ∑ v ∈ Z, (D-J.degree v) := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
         _ ≤ ∑ v, (D-J.degree v) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by simp)
  have part := Nat.mod_add_div D k
  have rest := Nat.mod_lt D pos
  change Z.card ≤ k
  by_contra! h
  have exceed := Nat.mul_le_mul_right (D/k+1) (show k ≤ Z.card from by omega)
  nlinarith

/-- Choose the singleton labels and the odd boundary labels simultaneously.
Their sizes and the parity of the residual request count follow from the
order of the shore and the handshaking identity. -/
theorem physical_boundary_labels (J : SimpleGraph S) [DecidableRel J.Adj] (D : ℕ)
    (cap : ∀ s, J.degree s ≤ D) (large : D+1 ≤ Fintype.card S) (order : Fintype.card S ≤ 2*D) :
    ∃ I O : Finset (Fin (D+1)), I.card + (Fintype.card S-(D+1)) = D+1 ∧
      O.card = boundaryParityTarget D (Fintype.card S) ∧ O.card%2 = deficiency J D%2 ∧
      ∀ i, ((if i ∈ I then 1 else 2)+(if i ∈ O then 1 else 0))%2 = Fintype.card S%2 := by
  classical
  let s := Fintype.card S
  let t := 2*(D+1)-s
  obtain ⟨I,_,size⟩ := exists_subset_card_eq (s := (univ : Finset (Fin (D+1))))
    (n := t) (by simp only [card_univ,Fintype.card_fin]; dsimp [t,s]; omega)
  have total := deficiency_add_sum_degrees J cap
  rw [J.sum_degrees_eq_twice_card_edges] at total
  have par : (s*D)%2 = deficiency J D%2 := by dsimp [s]; omega
  rw [Nat.mul_mod] at par
  have siz : I.card+(s-(D+1)) = D+1 := by rw [size]; dsimp [t,s]; omega
  by_cases odd : s%2 = 1
  · have count : Iᶜ.card = s-(D+1) := by rw [card_compl,size,Fintype.card_fin]; dsimp [t,s]; omega
    refine ⟨I,Iᶜ,siz,?_,?_,?_⟩
    · simpa only [boundaryParityTarget,show Fintype.card S = s from rfl,odd,ite_true] using count
    · rw [count]
      rw [odd,one_mul,Nat.mod_mod] at par
      change D+1 ≤ s at large
      omega
    · intro i
      change _ = s%2
      by_cases h : i ∈ I <;> simp [h,odd]
  · have even : s%2 = 0 := by omega
    refine ⟨I,I,siz,?_,?_,?_⟩
    · simpa only [boundaryParityTarget,show Fintype.card S = s from rfl,ite_eq_right odd] using size
    · rw [size]
      rw [even,zero_mul,Nat.zero_mod] at par
      dsimp [t]; omega
    · intro i
      change _ = s%2
      by_cases h : i ∈ I <;> simp [h,even]

end Conformability
