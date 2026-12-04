import Conformability.OneCoreBoundaryChoice
import Conformability.EvenExteriorCompletion

/-! Quantitative nearby-core selection in §5.5 Step 2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

private theorem size_change {V : Type*} [DecidableEq V] (S W : Finset V) :
    W.card ≤ S.card + (S \ W ∪ (W \ S)).card := by
  have sub : W ⊆ S ∪ (S \ W ∪ (W \ S)) := by
    intro v hv
    by_cases inside : v ∈ S
    · exact mem_union_left _ inside
    · exact mem_union_right _ (mem_union_right _ (mem_sdiff.mpr ⟨hv,inside⟩))
  exact (card_le_card sub).trans (card_union_le _ _)

theorem selected_one_core {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (W : Finset V) (c α κ : ℝ) (kp : 0 < κ) (Dpos : 0 < D)
    (kcap : 6*κ ≤ 1) (kα : 4*κ ≤ α) (kc : 8*κ ≤ c)
    (rootRoom : 2*(1+(D.sqrt:ℝ)) ≤ α*D) (sizeRoom : 16 ≤ c*D)
    (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card V+1 ≤ 2*D)
    (large : (1+c)*D ≤ (W.card:ℝ)) (budget : (deficiency (G.induce (W : Set V)) D:ℝ) ≤ κ^2*(D:ℝ)^2) :
    ∃ S : Finset V, ((S \ W ∪ (W \ S)).card:ℝ)+D.sqrt ≤ α*D ∧
      ((S \ W ∪ (W \ S)).card:ℝ) ≤ 2*κ*D+1 ∧ (1+c/2)*D ≤ (S.card:ℝ) ∧ D+4 ≤ S.card ∧
      (deficiency (G.induce (S : Set V)) D < boundaryParityTarget D S.card ∨
        (deficiency (G.induce (S : Set V)) D ≤ deficiency (G.induce (W : Set V)) D ∧
         (∀ v, 2*boundaryLoad G D S v ≤ D) ∧
         (boundaryParityTarget D S.card < deficiency (G.induce (S : Set V)) D →
           ∀ v, 2*boundaryLoad G D S v ≤ deficiency (G.induce (S : Set V)) D + boundaryParityTarget D S.card))) := by
  have dpos : 0 < (D:ℝ) := by exact_mod_cast Dpos
  have kt : 0 < κ*D := mul_pos kp dpos
  have upper (m : ℕ) (bound : (m:ℝ)*(κ*D) ≤ 2*deficiency (G.induce (W : Set V)) D) : (m:ℝ) ≤ 2*κ*D := by
    apply (mul_le_mul_iff_left₀ kt).mp
    nlinarith
  have fit (m : ℕ) (bound : (m:ℝ)*(κ*D) ≤ 2*deficiency (G.induce (W : Set V)) D) : 2*(κ*D+m) ≤ D := by
    nlinarith [upper m bound,mul_le_mul_of_nonneg_right kcap dpos.le]
  obtain ⟨S,change,spent,light⟩ := nearby_core_with_bounded_boundary G D cap W (κ*D) fit
  have first := upper _ change
  have cprod := mul_le_mul_of_nonneg_right kc dpos.le
  have αprod := mul_le_mul_of_nonneg_right kα dpos.le
  have sw : (W.card:ℝ) ≤ S.card + ((S \ W ∪ (W \ S)).card:ℝ) := by exact_mod_cast size_change S W
  have size : D+2 ≤ S.card := by exact_mod_cast (show (D:ℝ)+2 ≤ S.card by nlinarith)
  have orderS : S.card+1 ≤ 2*D := by have := S.card_le_univ; omega
  obtain ⟨T,close,alternative⟩ := final_core_move G D W S cap size orderS spent light
  have bound : ((T \ W ∪ (W \ T)).card:ℝ) ≤ 2*κ*D+1 :=
    le_trans (show _ ≤ ((S \ W ∪ (W \ S)).card:ℝ)+1 by exact_mod_cast close) (by linarith)
  have tw : (W.card:ℝ) ≤ T.card + ((T \ W ∪ (W \ T)).card:ℝ) := by exact_mod_cast size_change T W
  refine ⟨T,by linarith,bound,by nlinarith,?_,alternative⟩
  exact_mod_cast (show (D:ℝ)+4 ≤ T.card by nlinarith)

/-- In the large-boundary case integer parity is the congruence needed to
prescribe exactly the indicated number of odd boundary classes. -/
theorem deficiency_boundary_parity {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (S : Finset V) (cap : ∀ v, G.degree v ≤ D) (large : D+1 ≤ S.card) (order : S.card ≤ 2*D) :
    deficiency (G.induce (S : Set V)) D % 2 = boundaryParityTarget D S.card % 2 := by
  classical
  let H := G.induce (S : Set V)
  have hcap (s : S) : H.degree s ≤ D := by
    rw [show H.degree s = degreeInto G S s.val from degreeInto_induce G S s]
    apply le_trans _ (cap s.val)
    exact card_le_card (fun v hv => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2)
  have total := deficiency_add_sum_degrees H hcap
  rw [H.sum_degrees_eq_twice_card_edges] at total
  have size : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  rw [size] at total
  have parity : deficiency H D%2 =(S.card*D)%2 := by omega
  rw [Nat.mul_mod] at parity
  change deficiency H D%2 = _
  unfold boundaryParityTarget
  split
  · rename_i h
    rw [h,one_mul,Nat.mod_mod] at parity
    omega
  · rename_i h
    have zero : S.card%2=0 := by omega
    rw [zero,zero_mul,Nat.zero_mod] at parity
    omega

end Conformability
