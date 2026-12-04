import Conformability.LargeMatchingSurplus
import Conformability.MultiStarColoring
import Conformability.SparseEdgeLists

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private same_filtered_card from Conformability.SparseEdgeLists

/-- The palette hypotheses for coloring all low-degree stars after the
large colors have been completed. An empty set of completed colors uses
the original neighbor-request property from Lemma 3.7. -/
theorem stars_after_large_matchings {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (hc : ExtremalSaturated Y c)
    {O : V → Finset (Fin (D+1))} (legal : LegalOmissions c O) (room : D+1+deficiency G D ≤ Fintype.card V)
    (order : Fintype.card V+1 ≤ 2*D) (odd : Odd (Fintype.card V)) (cap : ∀ v, G.degree v ≤ D)
    (S : Finset (Fin (D+1))) (big : ∀ i ∈ S, 7 ≤ (augmentedClass c O i).card)
    (small : ∀ i ∉ S, 8*(augmentedClass c O i).card ≤ D+1-S.card)
    (U : Finset V) (size : 12*U.card+16+S.card ≤ D+1)
    (outside : ∀ v ∉ U, 8*(D-G.degree v) ≤ D+1-S.card)
    (available : S = ∅ → ∀ v i, v ∉ augmentedClass c O i →
      ∃ w, G.Adj v w ∧ w ∉ augmentedClass c O i)
    {M : Fin (D+1) → G.Subgraph} (matchings : DisjointRequestMatchings G (augmentedClass c O) S M) :
    let R := G.deleteEdges (matchedEdges S M)
    let P (v : V) := univ.filter (fun i : ↥Sᶜ => v ∉ augmentedClass c O i.val)
    StarPaletteHypotheses R P (fun v => D-G.degree v) U := by
  classical
  let W := augmentedClass c O
  let R := G.deleteEdges (matchedEdges S M)
  let P (v : V) := univ.filter (fun i : ↥Sᶜ => v ∉ W i.val)
  have sizeC : Fintype.card (↥Sᶜ) = D+1-S.card := by rw [Fintype.card_coe,card_compl,Fintype.card_fin]
  obtain ⟨exactRows,rowMiss,_,_⟩ := matched_palette_estimates c legal hc.1 cap odd S matchings
  have surplus := (large_matching_surplus c hc legal room S big).1
  refine ⟨fun v => ((exactRows v).trans (by congr 1; exact Subsingleton.elim _ _)).ge,?_,?_,?_,?_,?_,?_⟩
  · intro v
    simpa only [legal.row] using rowMiss v
  · rw [sizeC]
    change deficiency G D+3 ≤ D+1-S.card
    omega
  · intro i
    have eq : univ.filter (fun v => i ∉ P v) = W i.val := by ext v; simp [P]
    apply (same_filtered_card _ _ _).le.trans
    change (univ.filter (fun v => i ∉ P v)).card ≤ _
    rw [eq,sizeC]
    have := small i.val (mem_compl.mp i.property)
    change 8*(W i.val).card ≤ _ at this
    omega
  · intro v h
    by_contra hv
    have hh := outside v hv
    rw [sizeC] at h
    omega
  · rw [sizeC]; omega
  · intro v _ _ i request
    have req : v ∉ W i.val := (mem_filter.mp request).2
    by_cases ne : S.Nonempty
    · obtain ⟨w,edge,free⟩ := neighbor_after_large_matchings c hc legal room order odd cap S ne big
        matchings v i.val (mem_compl.mp i.property)
      exact ⟨w,edge,mem_filter.mpr ⟨mem_univ _,free⟩⟩
    · have eq := not_nonempty_iff_eq_empty.mp ne
      obtain ⟨w,edge,free⟩ := available eq v i.val req
      exact ⟨w,deleteEdges_adj.mpr ⟨edge,by simp [matchedEdges,eq]⟩,mem_filter.mpr ⟨mem_univ _,free⟩⟩

end Conformability
