import Conformability.OddCoreTolerances
import Conformability.OddCoreWalkSupply
import Conformability.CompleteStarPalettes
import Conformability.OddMatchingStars
import Conformability.RobustCoreOmissions
import Conformability.LargeClassMatchingTheorem
import Conformability.DenseMatchingBounds
import Conformability.SpliceRequestMatchings

namespace Conformability

open SimpleGraph Finset Overfull
open scoped Classical

set_option maxHeartbeats 2600000

/-- Lemma 5.4. The original prescribed palettes of an odd core can be
realized below the order boundary. At equality the omissions can be
chosen so that the resulting palettes are realized. -/
theorem odd_robust_palette (b : ℝ) (hb : 0 < b) (ℓ : ℕ) (oddℓ : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ D₀ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ} {Y : Finset V},
      D₀ ≤ D → Odd (Fintype.card V) → (∀ v, G.degree v ≤ D) → Fintype.card V+1 ≤ 2*D →
      D+1+deficiency G D ≤ Fintype.card V → (∀ y ∈ Y, G.degree y < D) →
      (2 ≤ Y.card ∨ ∀ y, G.degree y < D → y ∈ Y) →
      ∀ (c : G.Coloring (Fin (D+1))), ExtremalSaturated Y c →
      ∀ O : V → Finset (Fin (D+1)), LegalOmissions c O →
      (∀ u v, D-G.degree u ≤ D.sqrt → D-G.degree v ≤ D.sqrt →
        b*(D : ℝ)^(ℓ-1) ≤ ((G.finsetWalkLength ℓ u v).card : ℝ)) →
      ∃ B : V → Finset (Fin (D+1)), LegalOmissions c B ∧ (Fintype.card V+1 < 2*D → B = O) ∧
        ∃ f : G.lineGraph.Coloring (Fin (D+1)), Realizes G (fun v => {i | v ∉ augmentedClass c B i}) f := by
  classical
  let a := b/(2*(2:ℝ)^(ℓ-1))
  have ha : 0 < a := by dsimp [a]; positivity
  obtain ⟨η,hη,N₂,palette⟩ := complete_palettes_after_stars a ha ℓ oddℓ len
  let β := min (1/64 : ℝ) (η/8)
  have hβ : 0 < β := lt_min (by norm_num) (by positivity)
  obtain ⟨ρ,hρ,N₁,matching⟩ := large_class_matching_theorem a β ha hβ ℓ len oddℓ
  obtain ⟨K,hK⟩ := exists_nat_ge (2/β)
  obtain ⟨Q,tol⟩ := odd_core_tolerances ℓ N₁ N₂ K hβ hη hρ ha (min_le_left ..) (min_le_right ..)
  refine ⟨max Q 6,?_⟩
  intro V _ G D Y large odd cap order room yd ys c hc O legal walks
  let n := Fintype.card V
  have largeQ : Q ≤ D := (le_max_left ..).trans large
  obtain ⟨B,hB,same,available⟩ := robust_core_omissions c hc legal ((le_max_right ..).trans large)
    cap order room yd ys
  refine ⟨B,hB,same,?_⟩
  let U := univ.filter (fun v => D.sqrt < D-G.degree v)
  have smallU : U.card ≤ D.sqrt := heavy_square_root_count (fun v => D-G.degree v) D
    (show deficiency G D ≤ D by omega)
  have outside (v : V) (hv : v ∉ U) : D-G.degree v ≤ D.sqrt := by simpa [U] using hv
  let W := augmentedClass c B
  let S := univ.filter (fun i => β*n ≤ ((W i).card : ℝ))
  have inS (i) (hi : i ∈ S) : β*n ≤ ((W i).card : ℝ) := (mem_filter.mp hi).2
  have outS (i) (hi : i ∉ S) : ((W i).card : ℝ) < β*n := by simpa [S] using hi
  have few := count_large_request_classes c hc.1 hB hβ room S inS
  have smallS : S.card ≤ K := by exact_mod_cast few.trans hK
  have t := tol largeQ (show D ≤ n by dsimp [n]; omega) (show n ≤ 2*D by dsimp [n]; omega) smallU smallS
  have t₀ := tol (h := 0) largeQ (show D ≤ n by dsimp [n]; omega) (show n ≤ 2*D by dsimp [n]; omega)
    smallU (Nat.zero_le K)
  have cnt : Fintype.card (↥Uᶜ) = n-U.card := by rw [Fintype.card_coe,card_compl]
  have initial (u v : ↥Uᶜ) : 2*a*(n:ℝ)^(ℓ-1) ≤ ((G.finsetWalkLength ℓ u.val v.val).card : ℝ) :=
    (normalize_odd_core_walks hb (show n ≤ 2*D by dsimp [n]; omega)).trans
      (walks u.val v.val (outside _ (mem_compl.mp u.property)) (outside _ (mem_compl.mp v.property)))
  have supply := walks_before_core_matchings G U len ha (by simpa using t₀.loss) initial
  have mix : (1-ρ)*n ≤ (Uᶜ.card : ℝ) := by simpa [card_compl] using t.mixing
  obtain ⟨M,hm'⟩ := (matching c hc t.matchOrder odd cap order room yd ys).2 B hB Uᶜ mix supply
  have hm : DisjointRequestMatchings G W S M := hm'
  have seven (i) (hi : i ∈ S) : 7 ≤ (W i).card := by exact_mod_cast t.seven.trans (inS i hi)
  have stars := stars_after_large_matchings c hc hB room order odd cap S seven
    (fun i hi => t.column _ (outS i hi)) U t.stars
    (fun v hv => (Nat.mul_le_mul_left 8 (outside v hv)).trans t.low)
    (fun _ => available) hm
  let R := G.deleteEdges (matchedEdges S M)
  let P (v : V) := univ.filter (fun i : ↥Sᶜ => v ∉ W i.val)
  obtain ⟨rows,miss,_,columns⟩ := matched_palette_estimates c hB hc.1 cap odd S hm
  obtain ⟨f,hf⟩ := palette R P (fun v => D-G.degree v) U stars rows (fun i => (columns i).1)
    (cnt ▸ t.coreOrder) (by
      intro v hv
      have m := miss v
      rw [hB.row] at m
      have bound : Fintype.card (↥Sᶜ)-(P v).card + U.card ≤ 1+D.sqrt+U.card :=
        Nat.add_le_add_right (m.trans (Nat.add_le_add_left (outside v hv) 1)) _
      rw [cnt]
      exact (Nat.cast_le.mpr bound).trans t.rowMiss) (by
      intro i
      have eq : univ.filter (fun v => i ∉ P v) = W i.val := by ext v; simp [P]
      rw [eq,cnt]
      exact t.colMiss _ (outS _ (mem_compl.mp i.property))) (by
      intro u v
      have loss := matched_walk_loss hm U len u v
      exact retain_half_walks ha.le (by omega) (by rw [cnt]; exact Nat.sub_le ..)
        (initial u v) loss t.loss)
  apply splice_request_matchings hm f
  intro v i
  have mem : i ∈ P v ↔ v ∉ W i.val := by simp only [P,mem_filter,mem_univ,true_and]
  exact mem.symm.trans (hf v i)

end Conformability
