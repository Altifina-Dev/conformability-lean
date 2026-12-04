import Conformability.SoleDeficientColoring
import Conformability.OddCoreCompletion
import Conformability.Components

/-! Unconditional preparation of an admissible odd core, Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private even_tally opposite_tally parity_finite_labels from Conformability.OddCoreSaturation
open private splitDegree from Conformability.OddCorePreparation

private theorem fullDegree_of_deficiency_lt {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (cap : ∀ v, G.degree v ≤ D)
    (room : deficiency G D < Fintype.card V) : G.maxDegree = D := by
  apply Nat.le_antisymm (G.maxDegree_le_of_forall_degree_le D cap)
  by_contra! less
  have sum : (∑ _v : V, 1) ≤ deficiency G D := by
    apply sum_le_sum
    intro v _
    have := G.degree_le_maxDegree v
    omega
  simp at sum
  omega

/-- Every odd core in the numerical range of Lemma 5.2 that belongs to an admissible graph
has a supported extremal coloring. Admissibility is used on the core and, in the sole-deficient
case, on its deletion. -/
theorem odd_core_extremal_of_admissible {V W : Type*} [Fintype V] (G : SimpleGraph V)
    (host : SimpleGraph W) {D : ℕ} (admissible : Admissible host D) (sub : Occurs G host)
    (cap : ∀ v, G.degree v ≤ D) (odd : Odd (Fintype.card V))
    (room : D+1+deficiency G D ≤ Fintype.card V) (order : Fintype.card V+1 ≤ 2*D) :
    ∃ c : G.Coloring (Fin (D+1)), ExtremalSaturated (univ.filter (fun v => G.degree v < D)) c := by
  classical
  let Y := univ.filter (fun v => G.degree v < D)
  have conf := admissible.conformable_of_occurs sub (fullDegree_of_deficiency_lt G cap (by omega))
  by_cases two : ∃ x ∈ Y, ∃ y ∈ Y, x ≠ y
  · obtain ⟨x,hx,y,hy,xy⟩ := two
    exact extremal_saturation_two_deficient G D cap odd room order conf Y xy hx hy
      (mem_filter.mp hx).2 (mem_filter.mp hy).2
  by_cases ne : Y.Nonempty
  · obtain ⟨x,hx⟩ := ne
    have dx : G.degree x < D := (mem_filter.mp hx).2
    have full (v : V) (vx : v ≠ x) : G.degree v = D := by
      have no : ¬ G.degree v < D := fun h =>
        two ⟨x,hx,v,mem_filter.mpr ⟨mem_univ _,h⟩,vx.symm⟩
      exact Nat.le_antisymm (cap v) (Nat.le_of_not_gt no)
    have Hcap (v : Away x) : (awayGraph G x).degree v ≤ D := by
      have h := away_degree G x v
      rw [full _ v.property] at h
      omega
    have Hd := away_deficiency_of_sole G x full
    have Hsize : Fintype.card (Away x) + 1 = Fintype.card V := by
      simpa using (card_after_deleting_vertex x (fun _ => True)).symm
    have Hroom : deficiency (awayGraph G x) D < Fintype.card (Away x) := by omega
    have Hmax := fullDegree_of_deficiency_lt (awayGraph G x) Hcap Hroom
    obtain ⟨f,hf⟩ := sub
    have Hsub : Occurs (awayGraph G x) host :=
      ⟨(⟨Subtype.val,Subtype.val_injective⟩ : Away x ↪ V).trans f,fun {_ _} a => hf a⟩
    exact extremal_saturation_sole_deficient G D cap odd room order x dx full conf
      (admissible.conformable_of_occurs Hsub Hmax) Y hx
  · have full (v : V) : G.degree v = D := Nat.le_antisymm (cap v)
      (Nat.le_of_not_gt (fun h => ne ⟨v,mem_filter.mpr ⟨mem_univ _,h⟩⟩))
    have zero : deficiency G D = 0 := by simp [deficiency,full]
    obtain ⟨c,small⟩ := conf
    rw [opposite_tally odd,zero] at small
    change (parityClasses c 0).card ≤ 0 at small
    apply extremal_of_saturation c
    refine ⟨(even_tally c).symm.trans ((Nat.eq_zero_of_le_zero small).trans zero.symm),?_⟩
    intro i hi
    have mem : i ∈ parityClasses c 0 := by
      rw [parity_finite_labels]
      exact mem_filter.mpr ⟨mem_univ _,hi⟩
    have pos := card_pos.mpr (show (parityClasses c 0).Nonempty from ⟨i,mem⟩)
    omega

/-- The boundary, exterior, and exact even inner palettes of Lemma 5.2, from graph
admissibility with no assumed input coloring. -/
theorem odd_core_preparation_of_admissible {S U : Type*} [Fintype S] [Fintype U]
    (G : SimpleGraph (S ⊕ U)) (D : ℕ) (admissible : Admissible G D)
    (cap : ∀ v, G.degree v ≤ D) (odd : Odd (Fintype.card S))
    (room : D+1+deficiency (shoreGraph G) D ≤ Fintype.card S)
    (order : Fintype.card S + Fintype.card U + 1 ≤ 2*D) :
    ∃ p : OddCorePreparation G D,
      (∀ i, 0 < colorClassSize (fun s => p.inner s) i) ∧
      (∀ s, (p.palette s).card = (shoreGraph G).degree s) ∧
      ∀ i, Even ((univ.filter (fun s => i ∈ p.palette s)).card) := by
  classical
  let J := shoreGraph G
  have Jsub : Occurs J G := ⟨⟨Sum.inl,Sum.inl_injective⟩,fun {_ _} h => h⟩
  have Jcap (s : S) : J.degree s ≤ D := by
    have h := splitDegree G s
    have bound := cap (.inl s)
    change (shoreGraph G).degree s ≤ D
    omega
  obtain ⟨c,hc⟩ := odd_core_extremal_of_admissible J G admissible Jsub Jcap odd room (by omega)
  obtain ⟨p,_⟩ := odd_core_preparation_of_extremal G cap room order c hc
  exact ⟨p,fun i => (extremal_class_sizes _ _ p.extremal room i).1,p.palette_counts Jcap odd⟩

end Conformability
