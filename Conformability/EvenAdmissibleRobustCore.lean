import Conformability.EvenRobustCore
import Conformability.AdmissibleOddCore

/-! Small deficiency on an admissible even core in one-core Step 3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private fullDegree_of_deficiency_lt from Conformability.AdmissibleOddCore
open private splitDegree from Conformability.OddCorePreparation

theorem coreBoundary_total_card {S U : Type*} [Fintype S] [Fintype U]
    (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] {D : ℕ} (cap : ∀ v, G.degree v ≤ D) :
    Fintype.card (CoreBoundaryEdge G D) = deficiency (shoreGraph G) D := by
  have count := sum_card_fiberwise_eq_card_filter (univ : Finset (CoreBoundaryEdge G D)) (univ : Finset S) coreBoundaryInner
  simp only [mem_univ,filter_true,card_univ] at count
  rw [← count]
  exact sum_congr rfl fun s _ => coreBoundary_fiber_card G cap s

theorem coreBoundary_outer_card {S U : Type*} [Fintype S] [Fintype U]
    (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ) (u : U) :
    (univ.filter (fun e : CoreBoundaryEdge G D => boundaryOuter e = some u)).card =
      (univ.filter (fun s : S => G.Adj (.inr u) (.inl s))).card := by
  classical
  let e : ↥(univ.filter (fun e : CoreBoundaryEdge G D => boundaryOuter e = some u)) ≃
      ↥(univ.filter (fun s : S => G.Adj (.inr u) (.inl s))) := {
    toFun := by
      rintro ⟨p,hp⟩
      rcases p with ⟨⟨s,w⟩,ad⟩ | leaf
      · have wu : some w = some u := (mem_filter.mp hp).2
        exact ⟨s,mem_filter.mpr ⟨mem_univ _,Option.some.inj wu ▸ ad.symm⟩⟩
      · exact nomatch (show none = some u from (mem_filter.mp hp).2)
    invFun := fun s => ⟨.inl ⟨(s.val,u),(mem_filter.mp s.property).2.symm⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
    left_inv := by
      rintro ⟨p,hp⟩
      rcases p with ⟨⟨s,w⟩,ad⟩ | leaf
      · have wu : w = u := Option.some.inj ((mem_filter.mp hp).2 : some w = some u)
        subst w
        rfl
      · exact nomatch (show none = some u from (mem_filter.mp hp).2)
    right_inv := fun _ => rfl }
  simpa only [Fintype.card_coe] using Fintype.card_congr e

/-- In the even small-deficiency branch the only exceptional exterior star is
excluded either by strict parity slack or by the degree bound at exterior vertices. -/
theorem even_admissible_core_total (b γ : ℝ) (pos : 0 < b) (pos' : 0 < γ) (small : γ < 1)
    (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ D₀ : ℕ, ∀ {S U : Type*} [Fintype S] [Fintype U], ∀ D ≥ D₀, ∀ (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj],
      Admissible G D → (∀ v, G.degree v ≤ D) → Fintype.card S + Fintype.card U + 1 ≤ 2*D →
      D+4 ≤ Fintype.card S → Even (Fintype.card S) →
      Fintype.card S + deficiency (shoreGraph G) D ≤ 2*(D+1) →
      (Fintype.card S + deficiency (shoreGraph G) D < 2*(D+1) ∨
        ∀ u : U, 2*(univ.filter (fun s : S => G.Adj (.inr u) (.inl s))).card ≤ D) →
      (Fintype.card U:ℝ) ≤ (1-γ)*D →
      (let L := lowCoreVertices (shoreGraph G) D
       ∀ x y : ↥Lᶜ, b*(Fintype.card ↥Lᶜ:ℝ)^(ℓ-1) ≤ (((afterStars (shoreGraph G) L).finsetWalkLength ℓ x y).card:ℝ)) →
      Nonempty (TotalColoring G (D+1)) := by
  classical
  obtain ⟨N,finish⟩ := even_core_total_of_residual_walks b γ pos pos' small ℓ odd len
  refine ⟨N,?_⟩
  intro S U _ _ D big G _ adm cap order large even room alternative extGap walks
  let J := shoreGraph G
  have sub : Occurs J G := ⟨⟨Sum.inl,Sum.inl_injective⟩,fun {_ _} h => h⟩
  have jcap (s : S) : J.degree s ≤ D := by
    have a := splitDegree G s
    have c := cap (.inl s)
    change (shoreGraph G).degree s ≤ D
    omega
  have conf := adm.conformable_of_occurs sub (fullDegree_of_deficiency_lt J jcap (by
    change deficiency (shoreGraph G) D < Fintype.card S; omega))
  have total := coreBoundary_total_card G cap
  have cut : Fintype.card (CrossingAt G) ≤ Fintype.card (CoreBoundaryEdge G D) :=
    Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  apply finish D big G cap order (by omega) even conf room (by omega) (by omega) _ _ extGap walks
  · intro equality largeE u same
    rcases alternative with slack | light
    · omega
    · rw [coreBoundary_outer_card] at same
      have := light u
      omega
  · intro parity a z az occurs
    obtain ⟨j,hj⟩ := occurs
    exact adm.2 parity a z az ⟨j.trans ⟨Sum.inl,Sum.inl_injective⟩,fun {_ _} h => hj h⟩

end Conformability
