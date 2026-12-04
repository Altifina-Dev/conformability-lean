import Conformability.CompletionStatements
import Conformability.Walks
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-! The small-cut branch for a clique of deficient vertices in Section 2.3, Step 3. -/

open Finset SimpleGraph
open scoped Classical

namespace Conformability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The vertices of degree strictly below the ambient bound. -/
def deficientSet (D : ℕ) : Finset V := univ.filter fun v => G.degree v < D

private theorem induced_degree (S : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x = (G.neighborFinset x.val ∩ S).card := by
  have hmap : ((G.induce (S : Set V)).neighborFinset x).map
      (.subtype fun z => z ∈ (S : Set V)) = G.neighborFinset x.val ∩ S := by
    ext z
    simp
  simpa only [card_map, SimpleGraph.card_neighborFinset_eq_degree] using congrArg Finset.card hmap

private theorem induced_deficiency_sum (S : Finset V) (D : ℕ) :
    deficiency (G.induce (S : Set V)) D = ∑ z ∈ S, (D - (G.neighborFinset z ∩ S).card) := by
  unfold deficiency
  simp_rw [induced_degree G S]
  exact (sum_subtype (p := fun z => z ∈ (S : Set V)) (F := inferInstanceAs (Fintype (S : Set V)))
    S (fun _ => Iff.rfl) (fun z => D - (G.neighborFinset z ∩ S).card)).symm

/-- The deficient clique carries the entire deficiency. Its size bounds both factors
in the exact deficiency-plus-cut identity, and its complement has deficiency equal to the cut. -/
theorem deficient_clique_cut_identity {D : ℕ} (hcap : ∀ z, G.degree z ≤ D)
    (clique : ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v) :
    let X := deficientSet G D
    X.card ≤ D ∧ deficiency G D + edgeCutSize G X = X.card * (D + 1 - X.card) ∧
      deficiency (G.induce ((Xᶜ : Finset V) : Set V)) D = edgeCutSize G X := by
  let X := deficientSet G D
  have hdef (x : V) : x ∈ X ↔ G.degree x < D := by simp [X, deficientSet]
  have row (x : V) (hx : x ∈ X) :
      G.degree x = (X.card - 1) + (G.neighborFinset x \ X).card := by
    have inter : G.neighborFinset x ∩ X = X.erase x := by
      ext y
      simp only [mem_inter, mem_neighborFinset, mem_erase]
      exact ⟨fun h => ⟨h.1.ne.symm, h.2⟩, fun h => ⟨clique x y h.1.symm (hdef x |>.mp hx)
        ((hdef y).mp h.2), h.2⟩⟩
    have h := card_inter_add_card_sdiff (G.neighborFinset x) X
    rwa [inter, card_erase_of_mem hx, G.card_neighborFinset_eq_degree, eq_comm] at h
  have hX : X.card ≤ D := by
    rcases X.eq_empty_or_nonempty with emp | ⟨z, hz⟩
    · simp [emp]
    · have h := row z hz
      have h' := (hdef z).mp hz
      omega
  have all_def : ∑ z ∈ X, (D - G.degree z) = deficiency G D := by
    apply sum_subset (subset_univ X)
    intro z _ hout
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => hout ((hdef z).mpr h)))
  refine ⟨hX, ?_, ?_⟩
  · change deficiency G D + edgeCutSize G X = X.card * (D+1-X.card)
    rw [← all_def, edgeCutSize, ← sum_add_distrib]
    rcases X.eq_empty_or_nonempty with emp | nonempty
    · simp [emp]
    · apply sum_const_nat
      intro z hz
      have := row z hz
      have := hcap z
      have := card_pos.mpr nonempty
      omega
  · rw [deficiency_induce_eq_cut_add G _ hcap, edgeCutSize_compl]
    suffices ∑ z ∈ Xᶜ, (D - G.degree z) = 0 by simpa [X] using this
    apply sum_eq_zero
    intro z hz
    exact Nat.sub_eq_zero_of_le (le_of_not_gt (fun h => (mem_compl.mp hz) ((hdef z).mpr h)))

/-- Remove vertices with deficiency above `aD` inside the given induced graph.
The conclusion retains its vertex set in the original host. -/
theorem trim_deficient_vertices (S : Finset V) {D : ℕ} {a : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hcap : ∀ z, G.degree z ≤ D)
    (budget : (deficiency (G.induce (S : Set V)) D : ℝ) ≤ a ^ 2 * D ^ 2) :
    ∃ W ⊆ S, (S.card : ℝ) - a * D ≤ W.card ∧
      (∀ w : W, (1 - 2 * a) * D ≤ ((G.induce (W : Set V)).degree w : ℝ)) ∧
      (deficiency (G.induce (W : Set V)) D : ℝ) ≤ W.card * (2 * a * D) := by
  let loss (z : V) := D - (G.neighborFinset z ∩ S).card
  let Z := S.filter fun z => a * D < (loss z : ℝ)
  let W := S \ Z
  have hZS : Z ⊆ S := filter_subset _ _
  have hWS : W ⊆ S := sdiff_subset
  have pos : 0 < a * D := mul_pos ha (by exact_mod_cast hD)
  have hsum : ∑ z ∈ Z, loss z ≤ deficiency (G.induce (S : Set V)) D := by
    rw [induced_deficiency_sum]
    exact sum_le_sum_of_subset_of_nonneg hZS (fun _ _ _ => Nat.zero_le _)
  have hsumR : ∑ z ∈ Z, (loss z : ℝ) ≤ (deficiency (G.induce (S : Set V)) D : ℝ) := by
    exact_mod_cast hsum
  have zcard : (Z.card : ℝ) ≤ a * D := by
    apply le_of_mul_le_mul_right _ pos
    calc
      _ = ∑ _z ∈ Z, a * D := by simp
      _ ≤ ∑ z ∈ Z, (loss z : ℝ) := sum_le_sum fun z hz => (mem_filter.mp hz).2.le
      _ ≤ _ := hsumR.trans budget
      _ = _ := by ring
  have lossW (z : V) (hz : z ∈ W) :
      (D : ℝ) - ((G.neighborFinset z ∩ W).card : ℝ) ≤ 2 * a * D := by
    have hkeep : (loss z : ℝ) ≤ a * D := by
      by_contra! h
      exact (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨hWS hz, h⟩)
    have capS : (G.neighborFinset z ∩ S).card ≤ D :=
      (card_le_card inter_subset_left).trans (hcap z)
    have hsplit : G.neighborFinset z ∩ S ⊆ (G.neighborFinset z ∩ W) ∪ Z := by
      intro t ht
      by_cases h : t ∈ Z
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp ht).1,
          mem_sdiff.mpr ⟨(mem_inter.mp ht).2, h⟩⟩)
    have hcount : ((G.neighborFinset z ∩ S).card : ℝ) ≤ (G.neighborFinset z ∩ W).card + Z.card := by
      exact_mod_cast (card_le_card hsplit).trans (card_union_le _ _)
    simp only [loss, Nat.cast_sub capS] at hkeep
    linarith
  have eqsize : (W.card : ℝ) + Z.card = S.card := by
    exact_mod_cast card_sdiff_add_card_eq_card hZS
  refine ⟨W, hWS, by linarith, ?_, ?_⟩
  · intro w
    rw [induced_degree]
    linarith [lossW w.val w.property]
  · rw [induced_deficiency_sum, Nat.cast_sum]
    calc
      _ ≤ ∑ _z ∈ W, (2 * a * D) := by
        apply sum_le_sum
        intro z hz
        have capW : (G.neighborFinset z ∩ W).card ≤ D :=
          (card_le_card inter_subset_left).trans (hcap z)
        simpa [Nat.cast_sub capW] using lossW z hz
      _ = _ := by simp

/-- Deleting a set of vertices increases the induced deficiency by at most
the sum of their degree bounds. -/
theorem deficiency_induce_subset_le {S W : Finset V} (hWS : W ⊆ S) {D : ℕ}
    (hcap : ∀ z, G.degree z ≤ D) :
    deficiency (G.induce (W : Set V)) D ≤ deficiency (G.induce (S : Set V)) D + (S \ W).card * D := by
  let Z := S \ W
  have row (z : V) : D - (G.neighborFinset z ∩ W).card =
      D - (G.neighborFinset z ∩ S).card + (G.neighborFinset z ∩ Z).card := by
    have hsplit : (G.neighborFinset z ∩ S) \ (G.neighborFinset z ∩ W) = G.neighborFinset z ∩ Z := by
      ext t
      simp only [mem_sdiff, mem_inter, Z]
      tauto
    have hsub : G.neighborFinset z ∩ W ⊆ G.neighborFinset z ∩ S :=
      inter_subset_inter_left hWS
    have hsplitCard := card_sdiff_add_card_eq_card hsub
    rw [hsplit] at hsplitCard
    have hcapS : (G.neighborFinset z ∩ S).card ≤ D :=
      (card_le_card inter_subset_left).trans (hcap z)
    omega
  have rowSum (T : Finset V) (x : V) :
      (G.neighborFinset x ∩ T).card = ∑ z ∈ T, (if G.Adj x z then 1 else 0) := by
    rw [← card_filter]
    congr 1
    ext z
    simp [and_comm]
  have symm : ∑ w ∈ W, (G.neighborFinset w ∩ Z).card = ∑ z ∈ Z, (G.neighborFinset z ∩ W).card := by
    simp only [rowSum]
    rw [sum_comm]
    apply sum_congr rfl
    intro z _
    apply sum_congr rfl
    intro w _
    by_cases h : G.Adj w z
    · simp [h, h.symm]
    · simp [h, show ¬ G.Adj z w from fun a => h a.symm]
  rw [induced_deficiency_sum, induced_deficiency_sum]
  simp_rw [row, sum_add_distrib, symm]
  apply Nat.add_le_add (sum_le_sum_of_subset_of_nonneg hWS (fun _ _ _ => Nat.zero_le _))
  calc
    _ ≤ ∑ _z ∈ Z, D := sum_le_sum fun z _ => (card_le_card inter_subset_left).trans (hcap z)
    _ = _ := by simp [Z]

/-- The deletion estimate used in Steps 1 and 3, with the manuscript's
`(a²+a)D²` deficiency bound. -/
theorem trim_deficient_vertices_sharp (S : Finset V) {D : ℕ} {a : ℝ} (ha : 0 < a) (hD : 0 < D)
    (hcap : ∀ z, G.degree z ≤ D)
    (budget : (deficiency (G.induce (S : Set V)) D : ℝ) ≤ a ^ 2 * D ^ 2) :
    ∃ W ⊆ S, (S.card : ℝ) - a * D ≤ W.card ∧
      (∀ w : W, (1 - 2 * a) * D ≤ ((G.induce (W : Set V)).degree w : ℝ)) ∧
      (deficiency (G.induce (W : Set V)) D : ℝ) ≤ (a ^ 2 + a) * D ^ 2 := by
  obtain ⟨W, sub, keep, deg, _⟩ := trim_deficient_vertices G S ha hD hcap budget
  refine ⟨W, sub, keep, deg, ?_⟩
  have hs : ((S \ W).card : ℝ) + W.card = S.card := by exact_mod_cast card_sdiff_add_card_eq_card sub
  have cut : ((S \ W).card : ℝ) ≤ a * D := by linarith
  have bound : (deficiency (G.induce (W : Set V)) D : ℝ) ≤
      deficiency (G.induce (S : Set V)) D + ((S \ W).card : ℝ) * D := by
    exact_mod_cast deficiency_induce_subset_le G sub hcap
  nlinarith only [budget, bound, mul_le_mul_of_nonneg_right cut (Nat.cast_nonneg D : (0 : ℝ) ≤ D)]

/-- A large deficiency supported on a clique and a small cut out of that clique
give the three quantitative hypotheses for single-core completion. -/
theorem one_core_witness_of_small_clique_cut {D : ℕ} (hcap : ∀ z, G.degree z ≤ D)
    (clique : ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v)
    (hn : Fintype.card V + 1 = 2 * D) {γ β : ℝ} (hγ : 0 < γ) (hβ : 0 < β)
    (hβγ : 4 * β ≤ γ) (hβsmall : 8 * β ≤ 1) (hlarge : 1 ≤ γ * D)
    (mass : 8 * γ * (D : ℝ)^2 ≤ deficiency G D)
    (cut : (edgeCutSize G (deficientSet G D) : ℝ) ≤ β^2 * D^2) :
    ∃ W : Finset V, (1 + γ) * D ≤ W.card ∧
      (deficiency (G.induce (W : Set V)) D : ℝ) ≤ 2 * β * D^2 ∧
      ∀ u v : W, γ * (D : ℝ)^2 ≤ (((G.induce (W : Set V)).finsetWalkLength 3 u v).card : ℝ) := by
  let X := deficientSet G D
  have hD : 0 < D := by omega
  have dpos : 0 < (D : ℝ) := by exact_mod_cast hD
  obtain ⟨hX, hidentity, hS⟩ := deficient_clique_cut_identity G hcap clique
  change X.card ≤ D at hX
  change deficiency G D + edgeCutSize G X = X.card * (D + 1 - X.card) at hidentity
  have hprod : deficiency G D ≤ X.card * (D + 1 - X.card) := by omega
  have hdiv (k : ℕ) (hk : deficiency G D ≤ k * D) : 8 * γ * D ≤ k := by
    have hkr : (deficiency G D : ℝ) ≤ (k : ℝ) * D := by exact_mod_cast hk
    apply le_of_mul_le_mul_right _ dpos
    nlinarith only [mass, hkr]
  have xlarge : 8 * γ * D ≤ X.card := by
    apply hdiv
    rcases Nat.eq_zero_or_pos X.card with hx | hx
    · simpa [hx] using hprod
    · exact hprod.trans (Nat.mul_le_mul_left _ (by omega))
  have gap := hdiv (D + 1 - X.card) (hprod.trans (by
    rw [Nat.mul_comm (D + 1 - X.card)]
    exact Nat.mul_le_mul_right _ hX))
  rw [Nat.cast_sub (by omega : X.card ≤ D + 1), Nat.cast_add, Nat.cast_one] at gap
  have hbudget : (deficiency (G.induce ((Xᶜ : Finset V) : Set V)) D : ℝ) ≤ β^2 * D^2 := by
    rw [hS]
    exact cut
  obtain ⟨W, hWX, keep, mindeg, defW⟩ := trim_deficient_vertices_sharp G Xᶜ hβ hD hcap hbudget
  have hparts : ((Xᶜ).card : ℝ) + X.card = Fintype.card V := by exact_mod_cast card_compl_add_card X
  have horder : (Fintype.card V : ℝ) + 1 = 2 * D := by exact_mod_cast hn
  have bγ := mul_le_mul_of_nonneg_right hβγ dpos.le
  have bsmall := mul_le_mul_of_nonneg_right hβsmall dpos.le
  have wupper : (W.card : ℝ) ≤ ((Xᶜ).card : ℝ) := by exact_mod_cast card_le_card hWX
  have wlow : (1 + γ) * D ≤ W.card := by linarith
  have worder : (W.card : ℝ) ≤ (2 - 4 * γ) * D := by linarith
  refine ⟨W, wlow, ?_, ?_⟩
  · apply defW.trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
    nlinarith only [mul_nonneg hβ.le (show 0 ≤ 1 - β by linarith)]
  · intro u v
    let J := G.induce (W : Set V)
    have : Nonempty (W : Set V) := ⟨u⟩
    obtain ⟨w, hw⟩ := J.exists_minimal_degree_vertex
    have delta : (1 - 2*β) * D ≤ (J.minDegree : ℝ) := by rw [hw]; exact mindeg w
    have halfD : (D : ℝ) / 2 ≤ J.minDegree := by linarith
    have deltaGap : 3 * γ * D ≤ 2 * (J.minDegree : ℝ) - W.card := by linarith
    have hsub : W.card ≤ 2 * J.minDegree := by
      have h : (W.card : ℝ) ≤ 2 * (J.minDegree : ℝ) := by linarith
      exact_mod_cast h
    have hcount := three_walks_lower_bound J u v
    have hcard : Fintype.card (W : Set V) = W.card := Fintype.card_coe W
    rw [hcard] at hcount
    have countR : ((J.minDegree * (2 * J.minDegree - W.card) : ℕ) : ℝ) ≤
        ((J.finsetWalkLength 3 u v).card : ℝ) := by exact_mod_cast hcount
    push_cast [Nat.cast_sub hsub] at countR
    have prodBound := mul_le_mul halfD deltaGap (by positivity) (Nat.cast_nonneg J.minDegree)
    nlinarith only [countR, prodBound, mul_nonneg hγ.le (sq_nonneg (D : ℝ))]

/-- The small-cut branch of Step 3 follows from the one-core completion theorem. -/
theorem small_cut_clique_coloring_of_oneCore (one : OneCore) {γ : ℝ} (hγ : 0 < γ) :
    ∃ β : ℝ, 0 < β ∧ ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        let D := G.maxDegree
        n + 1 = 2 * D → Admissible G D →
        (∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v) →
        8 * γ * (D : ℝ)^2 ≤ deficiency G D →
        (edgeCutSize G (deficientSet G D) : ℝ) ≤ β^2 * D^2 →
        Nonempty (TotalColoring G (D + 1)) := by
  obtain ⟨η, hη, N, complete⟩ := one γ γ hγ hγ 3 (by decide) (by decide)
  let β := min (min γ η) 1 / 8
  have hβ : 0 < β := by dsimp [β]; positivity
  have bγ : 4 * β ≤ γ := by
    dsimp [β]
    linarith [show min (min γ η) 1 ≤ γ from (min_le_left _ _).trans (min_le_left _ _)]
  have bη : 4 * β ≤ η := by
    dsimp [β]
    linarith [show min (min γ η) 1 ≤ η from (min_le_left _ _).trans (min_le_right _ _)]
  have bsmall : 8 * β ≤ 1 := by dsimp [β]; linarith [min_le_right (min γ η) (1 : ℝ)]
  obtain ⟨k, hk⟩ := exists_nat_ge (2 / γ)
  refine ⟨β, hβ, max N k, ?_⟩
  intro n hN G _ D hn adm clique mass cut
  have hnR : (n : ℝ) + 1 = 2 * D := by exact_mod_cast hn
  have largeγ : 1 ≤ γ * D := by
    have hnk : (k : ℝ) ≤ n := by exact_mod_cast (le_max_right N k).trans hN
    have hn' := (div_le_iff₀ hγ).mp (hk.trans hnk)
    have hnle : (n : ℝ) ≤ 2 * D := by linarith
    nlinarith only [hn', mul_le_mul_of_nonneg_right hnle hγ.le]
  obtain ⟨W, wsize, wdef, walks⟩ := one_core_witness_of_small_clique_cut G G.degree_le_maxDegree clique
    (by simpa only [Fintype.card_fin] using hn) hγ hβ bγ bsmall largeγ mass cut
  apply complete ((le_max_left N k).trans hN) G W hn.le adm wsize
  · have two : 2 * β ≤ η := by linarith only [bη, hβ]
    exact wdef.trans (mul_le_mul_of_nonneg_right two (sq_nonneg (D : ℝ)))
  · exact walks

end Conformability
