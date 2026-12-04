import Conformability.MainReduction
import Conformability.RegularAugment
import Conformability.WalkShores
import Conformability.FullShoreWalks
import Conformability.JoinedWalks
import Conformability.Transport

/-! Complete the large-deficiency large-cut branch of §2.3. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

theorem dense_clique_finish : DenseCliqueFinish := by
  intro γ β hγ hβ
  let t := min γ 1
  let s := min β t
  have ht : 0 < t := lt_min hγ zero_lt_one
  have hs : 0 < s := lt_min hβ ht
  have tγ : t ≤ γ := min_le_left _ _
  have t₁ : t ≤ 1 := min_le_right _ _
  have sβ : s ≤ β := min_le_left _ _
  have st : s ≤ t := min_le_right _ _
  let b := t^4*s^2/5^6
  have hb : 0 < b := by dsimp [b]; positivity
  obtain ⟨N, complete⟩ := regular_host_colors b hb 7 (by decide) (by decide)
  obtain ⟨k, hk⟩ := exists_nat_ge (2/t)
  refine ⟨max 10 (max N k), ?_⟩
  intro n hn G _ D order _ clique mass cut
  have h₁₀ := (le_max_left 10 _).trans hn
  have hNk := (le_max_right 10 _).trans hn
  have hD₅ : 5 ≤ D := by omega
  have hD : 0 < (D : ℝ) := by exact_mod_cast (show 0 < D by omega)
  have large : 1 ≤ t*(D : ℝ) := by
    have hkn := (le_max_right N k).trans hNk
    have d := (div_le_iff₀ ht).mp (hk.trans (by exact_mod_cast hkn : (k : ℝ) ≤ n))
    have le : (n : ℝ) ≤ 2*D := by exact_mod_cast (show n ≤ 2*D by omega)
    nlinarith only [d, mul_le_mul_of_nonneg_right le ht.le]
  have m' : 8*t*(D : ℝ)^2 ≤ deficiency G D :=
    le_trans (mul_le_mul_of_nonneg_right (by linarith only [tγ]) (sq_nonneg _)) mass
  have cut' : s^2*(D : ℝ)^2 ≤ edgeCutSize G (deficientSet G D) :=
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.le sβ 2) (sq_nonneg _)).trans cut.le
  have order' : Fintype.card (Fin n) + 1 = 2*D := by simpa only [Fintype.card_fin] using order
  obtain ⟨H, induced, reg, _, newNeighbors⟩ :=
    regular_augmentation_for_walks G hD₅ order' G.degree_le_maxDegree large m'
  let X := deficientSet G D
  let Y := Fin (2*D+5)
  let W := Fin n ⊕ Y
  let j : G.Copy H := ⟨⟨Sum.inl, fun {_ _} a => (induced _ _).mpr a⟩, Sum.inl_injective⟩
  have full (x : Fin n) (hx : x ∈ Xᶜ) : G.degree x = D := by
    have out := mem_compl.mp hx
    have h : ¬ G.degree x < D := by simpa [X, deficientSet] using out
    exact Nat.le_antisymm (G.degree_le_maxDegree x) (Nat.le_of_not_gt h)
  have shore (u : W) : ∃ T : Finset (Fin n), (T = X ∨ T = Xᶜ) ∧
      ∀ p ∈ T.map Function.Embedding.inl, t^2*(D : ℝ)^2 ≤ ((H.finsetWalkLength 3 u p).card : ℝ) := by
    rcases augmented_walk_shore_alternative G H G.degree_le_maxDegree clique order' large m'
      induced newNeighbors u with scarce | high
    · obtain ⟨x,hx,rfl,low⟩ := scarce
      refine ⟨Xᶜ, Or.inr rfl, ?_⟩
      intro p hp
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hp
      have he : G.neighborFinset x ∩ X = X.filter (G.Adj x) := by ext w; simp [and_comm]
      change ((X.filter (G.Adj x)).card : ℝ) ≤ t*D at low
      have w := three_walks_from_full_vertex G order' G.degree_le_maxDegree clique large m' x v
        (full x hx) (full v hv) (by change ((G.neighborFinset x ∩ X).card : ℝ) ≤ t*D; rwa [he])
      have small : t^2*(D : ℝ)^2 ≤ t*D^2 :=
        mul_le_mul_of_nonneg_right (by nlinarith only [mul_le_mul_of_nonneg_right t₁ ht.le]) (sq_nonneg _)
      exact (small.trans w).trans (by exact_mod_cast walk_count_copy_le j 3 x v)
    · refine ⟨X, Or.inl rfl, ?_⟩
      intro p hp
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hp
      exact high v hv
  have countW : Fintype.card W = 4*(D+1) := by simp only [W,Y,Fintype.card_sum,Fintype.card_fin]; omega
  have hsizen : n ≤ Fintype.card W := by rw [countW]; omega
  apply complete G H (((le_max_left N k).trans hNk).trans hsizen) countW
    (by rw [Fintype.card_fin]; omega) G.degree_le_maxDegree j reg
  intro u v
  obtain ⟨A, hA, ar⟩ := shore u
  obtain ⟨B, hB, br⟩ := shore v
  have edges := augmented_shore_edges G H G.degree_le_maxDegree clique order' large m' hs.le st
    cut' induced A B hA hB
  have joined := seven_walks_join_across_edges H (A.map Function.Embedding.inl)
    (B.map Function.Embedding.inl) u v (by positivity) ar br edges
  have cap : (Fintype.card W : ℝ) ≤ 5*D := by
    exact_mod_cast (show Fintype.card W ≤ 5*D by rw [countW]; omega)
  have p := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) cap 6) hb.le
  change b*(Fintype.card W : ℝ)^6 ≤ _
  apply (p.trans ?_).trans joined
  change b*(5*(D : ℝ))^6 ≤ (t^2*D^2)^2*(s^2*D^2)
  exact le_of_eq (by dsimp [b]; ring)

/-- Sufficiency and necessity at the full degree threshold follow exactly from
the two-core, one-core and bipartite-core completion theorems. -/
theorem characterization_from_three_core_theorems (two : TwoCores) (one : OneCore) (bip : BipartiteCore) :
    LargeOrderConjecture := characterization_of_completions two one bip dense_clique_finish

end Conformability
