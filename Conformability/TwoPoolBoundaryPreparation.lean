import Conformability.LargeExteriorResidual
import Conformability.PhysicalReservedBoundary
import Conformability.SparsePreparationParameters
import Conformability.MarkedBoundaryThresholds
import Conformability.LargeBoundaryMargins

/-! Uniform boundary preparation when both inner label pools have linear order. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

theorem two_pool_boundary_preparation (γ : ℝ) (pos : 0 < γ) (small : γ ≤ 1/4) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {S X : Type*} [Fintype S] [Fintype X] [Nonempty S],
      ∀ D ≥ N, ∀ (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj],
      let m := Fintype.card S-(D+1)
      let E := deficiency (shoreGraph G) D
      let p := boundaryParityTarget D (Fintype.card S)
      (∀ v, G.degree v ≤ D) → D+1 ≤ Fintype.card S → Fintype.card S ≤ 2*D →
      γ*D ≤ m → γ*D ≤ (D:ℝ)+1-m → (Fintype.card X:ℝ) ≤ (1-γ)*(D+1:ℕ) →
      (E:ℝ) ≤ η*(D:ℝ)^2 → p < E →
      (∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (E+p)) →
      (∀ x, 2*(crossingAtOuter G x).card ≤ min D (E+p)) →
      ∃ (A : Finset S) (t : ℕ) (L : ↥Aᶜ → Finset (Fin (D+1))),
        (A.card:ℝ) ≤ γ*D/100 ∧ 2*(t+A.card) ≤ D ∧ (∀ s ∉ A, D-(shoreGraph G).degree s ≤ t) ∧
        (∀ v, (L v).card=(afterStars (shoreGraph G) A).degree v) ∧
        (∀ i, Even ((univ.filter (fun v => i ∈ L v)).card)) ∧
        (∀ v, ((D+1-(L v).card:ℕ):ℝ) ≤ γ*D/100) ∧
        (∀ i, ((univ.filter (fun v => i ∉ L v)).card:ℝ) ≤ γ*D/100) ∧
        (ListEdgeColoring (afterStars (shoreGraph G) A) L → Nonempty (TotalColoring G (D+1))) := by
  let τ := γ^2/1000
  have tp : 0<τ := by dsimp [τ]; positivity
  obtain ⟨η,hη,N,sparse⟩ := boundary_sparsity_tolerance τ τ tp tp
  obtain ⟨N',bigD⟩ := exists_nat_ge (16/γ^2)
  refine ⟨η,hη,max 2 (max N N'),?_⟩
  intro S X _ _ _ D big G _ m E p cap large order inside single ext budget above left right
  classical
  have dp : 0 < D := by omega
  have dreal : 0 < (D:ℝ) := by exact_mod_cast dp
  let t := ⌈τ*D⌉₊
  have tlo : τ*D ≤ t := Nat.le_ceil _
  have thi : (t:ℝ) ≤ γ^2*D/1000+1 := by
    have h : (t:ℝ) < τ*D+1 := Nat.ceil_lt_add_one (mul_nonneg tp.le dreal.le)
    dsimp [τ] at h; linarith
  obtain ⟨A,B,_,lo,_,lo',ab⟩ := marked_boundary_thresholds G D t cap
  let z := A.card+B.card
  let k := 4+4*E/D
  have zz : (z:ℝ)*(τ*D) ≤ 2*E := (mul_le_mul_of_nonneg_left tlo (Nat.cast_nonneg z)).trans (by exact_mod_cast ab)
  have tiny : ((z+k+4:ℕ):ℝ) ≤ γ^2*D/1000 := by
    have h := sparse D (by omega) E z budget zz
    change _ ≤ (γ^2/1000)*D at h
    linarith
  have size : Fintype.card S=D+1+m := by dsimp [m]; omega
  obtain ⟨ratio,few,partners,pairRm,singleRm,space,extra⟩ :=
    large_exterior_room D m z k t γ pos small dp (by omega) inside single
      (by nlinarith [mul_nonneg (sq_nonneg γ) dreal.le]) tiny
  obtain ⟨extRoom,stars,thin,cols,room⟩ := large_boundary_margins D (Fintype.card X) A.card z k t γ
    pos small dp (by dsimp [z]; omega) ext thi tiny
  obtain ⟨I,O,isz,osz,oe,odd⟩ := physical_boundary_labels (shoreGraph G) D
    (fun s => by have := splitDegree G s; have := cap (.inl s); omega) large order
  let P := Iᶜ
  have psize : P.card=m := by change Iᶜ.card=m; rw [card_compl,Fintype.card_fin]; omega
  have ospace : O.card+2*(z+1) ≤ D+1 := by
    rw [osz]
    dsimp [m] at extra
    unfold boundaryParityTarget
    split <;> omega
  have e2 : 2 ≤ E+p := by
    change O.card=p at osz
    change O.card%2=E%2 at oe
    omega
  obtain ⟨phy⟩ := physical_reserved_boundary G D A B O cap (by omega) (by rwa [osz])
    (by simpa only [osz] using left) (by simpa only [osz] using right) (by omega) oe space ospace
  have pairOdd (i) : ((if i ∈ P then 2 else 1)+(if i ∈ O then 1 else 0))%2=Fintype.card S%2 := by
    by_cases h : i ∈ I <;> simpa [P,h] using odd i
  have R : 2*(P.card+t+1)*(max P.card (D/2)+k+2*z) < (Fintype.card S-A.card)*(P.card-A.card) := by
    rw [psize,size]
    apply lt_of_lt_of_le ratio
    exact Nat.mul_le_mul (Nat.sub_le_sub_left (by dsimp [z]; omega) _) (Nat.sub_le_sub_left (by dsimp [z]; omega) _)
  have nlarge : 16/γ^2 ≤ (D+1:ℕ) := bigD.trans (by exact_mod_cast (show N'≤D+1 by omega))
  obtain ⟨L,_,_,rows,even,rm,cm,glue⟩ := phy.large_exterior_residual P t cap (by rwa [psize])
    (fun s => (left s).trans (min_le_left ..)) (fun x => (right x).trans (min_le_left ..)) lo lo'
    few (by dsimp [z] at extRoom; omega) R (by rwa [psize])
    (by simpa only [psize,z,k,E,Nat.add_assoc] using pairRm)
    (by simpa only [psize,z,k,E,Nat.add_assoc] using singleRm)
    stars pairOdd γ pos
    (by linarith) nlarge ext (by
      apply le_trans _ thin
      exact_mod_cast (show 2*(1+t+B.card) ≤ 2*(1+t+z) by dsimp [z]; omega))
  have amax : A.card ≤ max (1+t+A.card) (2+k+A.card) := (by omega : A.card ≤ 1+t+A.card).trans (le_max_left ..)
  refine ⟨A,t,L, (Nat.cast_le.mpr amax).trans cols,room,lo,rows,even,?_,?_,glue⟩
  · intro v
    exact (Nat.cast_le.mpr ((rm v).trans (le_max_left ..))).trans cols
  · intro i
    exact (Nat.cast_le.mpr ((cm i).trans (le_max_right ..))).trans cols

end Conformability
