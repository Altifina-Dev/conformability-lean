import Conformability.MatchedResidual

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private classSet from Conformability.Exchange

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

omit [DecidableRel G.Adj] in
theorem mem_augmented_class_iff (c : G.Coloring (Fin (D+1)))
    (O : V → Finset (Fin (D+1))) (v : V) (i : Fin (D+1)) :
    v ∈ augmentedClass c O i ↔ c v = i ∨ i ∈ O v := by
  simp [augmentedClass,classSet]

/-- Remaining requests after completing some colors. Each original vertex
still misses at most its vertex color and prescribed omissions among the
remaining labels. Each remaining color is missing exactly on its original
augmented class. -/
theorem matched_palette_estimates {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    {O : V → Finset (Fin (D+1))} (legal : LegalOmissions c O) (sat : SaturatedSupported Y c)
    (cap : ∀ v, G.degree v ≤ D) (odd : Odd (Fintype.card V)) (S : Finset (Fin (D+1)))
    {M : Fin (D+1) → G.Subgraph} (matchings : DisjointRequestMatchings G (augmentedClass c O) S M) :
    let R := G.deleteEdges (matchedEdges S M)
    let P (v : V) := univ.filter (fun i : ↥Sᶜ => v ∉ augmentedClass c O i.val)
    (∀ v, (P v).card = R.degree v) ∧
    (∀ v, Fintype.card (↥Sᶜ) - (P v).card ≤ 1 + (O v).card) ∧
    (∀ v, G.degree v ≤ R.degree v + S.card) ∧
    (∀ i : ↥Sᶜ, Even ((univ.filter fun v => i ∈ P v).card) ∧
      Fintype.card V - (univ.filter fun v => i ∈ P v).card = (augmentedClass c O i.val).card) := by
  classical
  let W := augmentedClass c O
  let R := G.deleteEdges (matchedEdges S M)
  let P (v : V) := univ.filter (fun i : ↥Sᶜ => v ∉ W i.val)
  have old (v : V) : (univ.filter (fun i => v ∉ W i)).card = G.degree v := by
    have eq : univ.filter (fun i => v ∉ W i) = (insert (c v) (O v))ᶜ := by
      ext i
      simp [W,mem_augmented_class_iff,eq_comm]
    rw [eq,card_compl,card_insert_of_notMem (legal.avoids v),Fintype.card_fin,legal.row]
    have := cap v
    omega
  have residual (v : V) : (P v).card = R.degree v := by
    exact matched_residual_rows matchings old v
  refine ⟨residual,?_,?_,?_⟩
  · intro v
    change Fintype.card (↥Sᶜ) - (P v).card ≤ 1 + (O v).card
    have image : (P v)ᶜ.image Subtype.val ⊆ insert (c v) (O v) := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      have hh : v ∈ W j.val := by simpa [P] using hj
      simpa only [mem_insert,eq_comm] using (mem_augmented_class_iff c O v j.val).mp hh
    have bound := card_le_card image
    rw [card_image_of_injective _ Subtype.val_injective,card_compl,
      card_insert_of_notMem (legal.avoids v)] at bound
    omega
  · intro v
    let B := univ.filter fun u => s(v,u) ∈ matchedEdges S M
    have sub : G.neighborFinset v ⊆ R.neighborFinset v ∪ B := by
      intro u hu
      by_cases h : s(v,u) ∈ matchedEdges S M
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩)
      · exact mem_union_left _ ((R.mem_neighborFinset _ _).mpr
          (deleteEdges_adj.mpr ⟨(G.mem_neighborFinset _ _).mp hu,h⟩))
    have h := (card_le_card sub).trans (card_union_le ..)
    rw [card_neighborFinset_eq_degree,card_neighborFinset_eq_degree] at h
    exact h.trans (Nat.add_le_add_left (matched_neighbors_le matchings v) _)
  · intro i
    have eq : (univ.filter fun v => i ∈ P v) = (W i.val)ᶜ := by ext v; simp [P]
    change Even ((univ.filter fun v => i ∈ P v).card) ∧
      Fintype.card V - (univ.filter fun v => i ∈ P v).card = (W i.val).card
    rw [eq,card_compl]
    have hw := (augmented_class_budget c sat legal 0 ∅ (by simp)).1 i.val
    have card := (W i.val).card_le_univ
    obtain ⟨a,ha⟩ := odd
    obtain ⟨b,hb⟩ := hw
    change (W i.val).card = _ at hb
    exact ⟨Nat.even_iff.mpr (by omega),by omega⟩

end Conformability
