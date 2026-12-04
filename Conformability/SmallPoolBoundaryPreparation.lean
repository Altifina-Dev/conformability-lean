import Conformability.WholeExteriorCompletion
import Conformability.SparsePreparationParameters
import Conformability.MarkedBoundaryThresholds
import Conformability.SmallPoolBoundaryMargins

/-! Uniform small-singleton preparation from the physical coloring of the marked boundary. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

theorem small_pool_boundary_preparation_of_physical (γ : ℝ) (pos : 0 < γ) (small : γ ≤ 1/4) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {S X : Type*} [Fintype S] [Fintype X],
      ∀ D ≥ N, ∀ (G : SimpleGraph (S ⊕ X)) [DecidableRel G.Adj],
      let m := Fintype.card S-(D+1)
      let E := deficiency (shoreGraph G) D
      let p := boundaryParityTarget D (Fintype.card S)
      (∀ v, G.degree v ≤ D) → D+1 ≤ Fintype.card S → Fintype.card S+Fintype.card X+1 ≤ 2*D →
      (D:ℝ)+1-m ≤ γ*D/10000 → (E:ℝ) ≤ η*(D:ℝ)^2 → p < E →
      (∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (E+p)) →
      (∀ x, 2*(crossingAtOuter G x).card ≤ min D (E+p)) →
      (∀ (A : Finset S) (O : Finset (Fin (D+1))), O.card=p → O.card%2=E%2 →
        100*(A.card+Fintype.card X+1) ≤ D → 100*E ≤ (D/2)*D →
        Nonempty (PhysicalBoundaryData G D A univ O (4+4*E/D))) →
      ∃ (A : Finset S) (t : ℕ) (L : ↥Aᶜ → Finset (Fin (D+1))),
        (A.card:ℝ) ≤ γ*D/100 ∧ 2*(t+A.card) ≤ D ∧ (∀ s ∉ A, D-(shoreGraph G).degree s ≤ t) ∧
        (∀ v, (L v).card=(afterStars (shoreGraph G) A).degree v) ∧
        (∀ i, Even ((univ.filter (fun v => i ∈ L v)).card)) ∧
        (∀ v, ((D+1-(L v).card:ℕ):ℝ) ≤ γ*D/100) ∧
        (∀ i, ((univ.filter (fun v => i ∉ L v)).card:ℝ) ≤ γ*D/100) ∧
        (ListEdgeColoring (afterStars (shoreGraph G) A) L → Nonempty (TotalColoring G (D+1))) := by
  let τ := γ/1000
  have tp : 0<τ := by dsimp [τ]; positivity
  obtain ⟨η,hη,N,sparse⟩ := boundary_sparsity_tolerance τ (γ/20000) tp (by positivity)
  obtain ⟨N',bigD⟩ := exists_nat_ge (120000/γ)
  refine ⟨min η (1/1000),lt_min hη (by norm_num),max 2 (max N N'),?_⟩
  intro S X _ _ D big G _ m E p cap large order singles budget above left right make
  classical
  have dreal : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have constant : 120000 ≤ γ*D := by
    have bigR : (N':ℝ) ≤ D := by exact_mod_cast (show N'≤D by omega)
    have h := (div_le_iff₀ pos).mp (bigD.trans bigR)
    linarith
  let t := ⌈τ*D⌉₊
  have tlo : γ*D/1000 ≤ t := by
    have hh : τ*D ≤ t := Nat.le_ceil _
    dsimp [τ] at hh
    linarith
  have thi : (t:ℝ) ≤ γ*D/1000+1 := by
    have h : (t:ℝ) < τ*D+1 := Nat.ceil_lt_add_one (mul_nonneg tp.le dreal.le)
    dsimp [τ] at h; linarith
  obtain ⟨A,B,hi,lo,_,_,ab⟩ := marked_boundary_thresholds G D t cap
  let k := 4+4*E/D
  have zz : ((A.card+B.card:ℕ):ℝ)*(τ*D) ≤ 2*E := (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (Nat.cast_nonneg _)).trans
    (by exact_mod_cast ab)
  have tiny : ((A.card+k+10:ℕ):ℝ) ≤ γ*D/10000 := by
    have h := sparse D (by omega) E (A.card+B.card)
      (budget.trans (mul_le_mul_of_nonneg_right (min_le_left ..) (sq_nonneg _))) zz
    change ((A.card+B.card+k+4:ℕ):ℝ) ≤ γ/20000*D at h
    push_cast at h ⊢
    linarith
  obtain ⟨I,O,isz,osz,oe,odd⟩ := physical_boundary_labels (shoreGraph G) D
    (fun s => by have := splitDegree G s; have := cap (.inl s); omega) large (by omega)
  have siz : Fintype.card S=D+1+m := by dsimp [m]; omega
  change I.card+m=D+1 at isz
  have ui : (I.card:ℝ) ≤ γ*D/10000 := by
    have pp : (I.card:ℝ)+m=D+1 := by exact_mod_cast isz
    linarith
  have eb : (E:ℝ) ≤ (D:ℝ)^2/1000 := by
    calc (E:ℝ) ≤ (1/1000:ℝ)*(D:ℝ)^2 := budget.trans (mul_le_mul_of_nonneg_right (min_le_right ..) (sq_nonneg _))
         _ = _ := by ring
  obtain ⟨high,scarce,attach,room,stars,zt,et,columns,rt⟩ := small_pool_boundary_margins D m I.card (Fintype.card X)
    A.card k t E γ pos small (by omega) (by omega) (by omega) ui tlo thi tiny eb
  obtain ⟨phy⟩ := make A O osz oe zt et
  obtain ⟨L,_,_,rows,even,rm,cm,glue⟩ := phy.small_exterior_residual I m (D/2) t cap siz isz
    (fun s => by have h := (left s).trans (min_le_left ..); omega)
    (fun x => by have h := (right x).trans (min_le_left ..); omega)
    (fun s hs => high.trans (hi s hs)) lo scarce attach room stars odd
  have amax : A.card ≤ max (1+t+A.card) (2+k+A.card) := (by omega : A.card ≤ 1+t+A.card).trans (le_max_left ..)
  refine ⟨A,t,L, (Nat.cast_le.mpr amax).trans columns,rt,lo,rows,even,?_,?_,glue⟩
  · intro v
    exact (Nat.cast_le.mpr ((rm v).trans (le_max_left ..))).trans columns
  · intro i
    exact (Nat.cast_le.mpr ((cm i).trans (le_max_right ..))).trans columns

end Conformability
