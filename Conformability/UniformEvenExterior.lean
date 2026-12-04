import Conformability.EvenExteriorCompletion

/-! Uniformity of the exterior degree threshold across both vertex types. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

/-- For every fixed positive exterior order gap, every even-core boundary preparation
extends over all exterior edges for sufficiently large `D`. -/
theorem uniform_even_core_exterior_of_gap (γ : ℝ) (pos : 0 < γ) (small : γ < 1) :
    ∃ D₀ : ℕ, ∀ {S U : Type*} [Fintype S] [Fintype U], ∀ D ≥ D₀, ∀ (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj]
      (p : EvenCorePreparation G D), (∀ v, G.degree v ≤ D) → Fintype.card (CrossingAt G)+2 ≤ D →
      (Fintype.card U:ℝ) ≤ (1-γ)*D → Nonempty (ListEdgeColoring (exteriorGraph G) p.exteriorPalette) := by
  classical
  obtain ⟨D₀,threshold⟩ := sqrt_sparse_threshold γ pos
  refine ⟨D₀,?_⟩
  intro S U _ _ D hd G _ p cap cut order
  obtain ⟨room,mild,large,thin⟩ := threshold D hd
  let b (u : U) := (crossingAtOuter G u).card
  let Z := univ.filter (fun u => D.sqrt < b u)
  have few : Z.card ≤ D.sqrt := heavy_square_root_count b D (by
    change (∑ u, (crossingAtOuter G u).card) ≤ D
    rw [sum_crossingAtOuter_card]; omega)
  obtain ⟨stars⟩ := p.color_exterior_stars cap cut Z
    (fun u big => mem_filter.mpr ⟨mem_univ _,mild.trans_lt big⟩) (by omega)
  have orig (u : ↥Zᶜ) : D+1-(p.exteriorPalette u.val).card ≤ 1+D.sqrt := by
    have load : b u.val ≤ D.sqrt := Nat.le_of_not_gt (fun excess =>
      (mem_compl.mp u.property) (mem_filter.mpr ⟨mem_univ _,excess⟩))
    rw [p.exteriorPalette_card]
    change D+1-(D-b u.val) ≤ _
    omega
  have residual (u : ↥Zᶜ) : D+1-(stars.free u.val).card ≤ 1+2*D.sqrt := by
    have h := (residual_star_omissions stars).1 u
    rw [Fintype.card_fin] at h
    have := orig u
    omega
  have n : Fintype.card ↥Zᶜ ≤ Fintype.card U := by simpa only [Fintype.card_coe] using card_le_univ Zᶜ
  have nR : (Fintype.card ↥Zᶜ:ℝ) ≤ (1-γ)*(D+1:ℕ) := by
    push_cast
    have this : (Fintype.card ↥Zᶜ:ℝ) ≤ Fintype.card U := by exact_mod_cast n
    linarith
  obtain ⟨q⟩ := sparse_vertex_lists (afterStars (exteriorGraph G) Z) γ (D+1) (1+2*D.sqrt)
    (fun u => stars.free u.val) pos small large nR residual thin
  obtain ⟨f,_⟩ := stars.glue_stars q
  exact ⟨f⟩

end Conformability
