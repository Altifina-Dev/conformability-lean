import Conformability.CliqueReduction

/-! The two candidate shores in the large-cut regular augmentation of Section 2.3. -/

open Finset SimpleGraph
open scoped Classical

namespace Conformability

variable {V Y : Type*}

section Counts

variable [Fintype V] [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- Every first neighbor in the clique can be followed by any clique vertex
other than itself and the endpoint. -/
theorem three_walks_into_clique (C : Finset V) (clique : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H.Adj i j)
    (u : V) {v : V} (hv : v ∈ C) :
    (C.filter (H.Adj u)).card * (C.card - 2) ≤ (H.finsetWalkLength 3 u v).card := by
  have counts (w : V) (hw : w ∈ C) : C.card - 2 ≤ (H.finsetWalkLength 2 w v).card := by
    let M := (C.erase w).erase v
    have hcard : C.card - 2 ≤ M.card := by
      by_cases h : v = w
      · subst v
        simp only [M, erase_idem, card_erase_of_mem hw]
        omega
      · have hv' : v ∈ C.erase w := mem_erase.mpr ⟨h, hv⟩
        simp only [M, card_erase_of_mem hv', card_erase_of_mem hw]
        omega
    have sub : M ⊆ (H.commonNeighbors w v).toFinset := by
      intro t ht
      obtain ⟨htv, ht⟩ := mem_erase.mp ht
      obtain ⟨htw, ht⟩ := mem_erase.mp ht
      exact Set.mem_toFinset.mpr ⟨clique w hw t ht htw.symm, clique v hv t ht htv.symm⟩
    calc
      _ ≤ _ := hcard.trans (card_le_card sub)
      _ = Fintype.card (H.commonNeighbors w v) := Set.toFinset_card _
      _ = _ := (Fintype.card_congr (H.walkLengthTwoEquivCommonNeighbors w v)).symm.trans
        (H.card_set_walk_length_eq w v 2)
  have sub : C.filter (H.Adj u) ⊆ H.neighborFinset u := fun z hz =>
    (H.mem_neighborFinset u z).mpr (mem_filter.mp hz).2
  calc
    _ = ∑ _w ∈ C.filter (H.Adj u), (C.card - 2) := by simp
    _ ≤ ∑ w ∈ C.filter (H.Adj u), (H.finsetWalkLength 2 w v).card :=
      sum_le_sum fun w hw => counts w (mem_filter.mp hw).1
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => Nat.zero_le _)
    _ = _ := (Overfull.Expansion.walk_count_rec H 2 u v).symm

end Counts

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The two size margins supplied by a large deficiency carried by a clique. -/
theorem deficient_clique_margins {D : ℕ} (hcap : ∀ z, G.degree z ≤ D)
    (clique : ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v)
    (hn : Fintype.card V + 1 = 2 * D) {γ : ℝ} (mass : 8 * γ * (D : ℝ)^2 ≤ deficiency G D) :
    let X := deficientSet G D
    8 * γ * D ≤ (X.card : ℝ) ∧ 8 * γ * D ≤ (D : ℝ) + 1 - X.card := by
  let X := deficientSet G D
  obtain ⟨xcap, eq, _⟩ := deficient_clique_cut_identity G hcap clique
  change X.card ≤ D at xcap
  change deficiency G D + _ = X.card * (D + 1 - X.card) at eq
  have hprod : deficiency G D ≤ X.card * (D + 1 - X.card) := by omega
  have hD : 0 < D := by omega
  have div (k : ℕ) (hk : deficiency G D ≤ k * D) : 8 * γ * D ≤ k := by
    apply le_of_mul_le_mul_right _ (show (0 : ℝ) < D by exact_mod_cast hD)
    have hkr : (deficiency G D : ℝ) ≤ (k : ℝ) * D := by exact_mod_cast hk
    nlinarith only [mass, hkr]
  constructor
  · apply div
    change deficiency G D ≤ X.card * D
    rcases Nat.eq_zero_or_pos X.card with hx | hx
    · simpa [hx] using hprod
    · exact hprod.trans (Nat.mul_le_mul_left _ (by omega))
  · have hh := div (D + 1 - X.card) (hprod.trans (by
      rw [Nat.mul_comm (D + 1 - X.card)]
      exact Nat.mul_le_mul_right _ xcap))
    simpa [Nat.cast_sub (by omega : X.card ≤ D + 1), X] using hh

omit [Fintype V] [DecidableEq V] in
private theorem row_into_lifted (H : SimpleGraph (V ⊕ Y)) [DecidableRel H.Adj]
    (induced : ∀ x z, H.Adj (.inl x) (.inl z) ↔ G.Adj x z) (S : Finset V) (x : V) :
    ((S.map Function.Embedding.inl).filter (H.Adj (.inl x))).card = (S.filter (G.Adj x)).card := by
  have eq : (S.map Function.Embedding.inl).filter (H.Adj (.inl x)) =
      (S.filter (G.Adj x)).map Function.Embedding.inl := by
    ext t
    cases t with
    | inl z => simp [induced]
    | inr y => simp
  rw [eq, card_map]

/-- Every augmented vertex either is an original vertex with few neighbors in
the clique or reaches every clique vertex by many three-step walks. -/
theorem augmented_walk_shore_alternative [Fintype Y] [DecidableEq Y]
    (H : SimpleGraph (V ⊕ Y)) [DecidableRel H.Adj] {D : ℕ}
    (cap : ∀ z, G.degree z ≤ D)
    (clique : ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v)
    (hn : Fintype.card V + 1 = 2 * D) {γ : ℝ} (large : 1 ≤ γ * D)
    (mass : 8 * γ * (D : ℝ)^2 ≤ deficiency G D)
    (induced : ∀ x z, H.Adj (.inl x) (.inl z) ↔ G.Adj x z)
    (newNeighbors : ∀ y, γ * D ≤ ((univ.filter fun x => G.degree x < D ∧ H.Adj (.inl x) (.inr y)).card : ℝ))
    (u : V ⊕ Y) :
    let X := deficientSet G D
    (∃ x ∈ Xᶜ, u = .inl x ∧ ((X.filter (G.Adj x)).card : ℝ) ≤ γ * D) ∨
      ∀ v ∈ X, γ^2 * D^2 ≤ ((H.finsetWalkLength 3 u (.inl v)).card : ℝ) := by
  let X := deficientSet G D
  let C : Finset (V ⊕ Y) := X.map Function.Embedding.inl
  have hmem (x : V) : x ∈ X ↔ G.degree x < D := by simp [X, deficientSet]
  have pair : ∀ i ∈ C, ∀ j ∈ C, i ≠ j → H.Adj i j := by
    intro i hi j hj hne
    obtain ⟨x, hx, rfl⟩ := mem_map.mp hi
    obtain ⟨z, hz, rfl⟩ := mem_map.mp hj
    exact (induced x z).mpr (clique x z (fun h => hne (h ▸ rfl)) ((hmem x).mp hx) ((hmem z).mp hz))
  have margin := (deficient_clique_margins G cap clique hn mass).1
  change 8 * γ * D ≤ (X.card : ℝ) at margin
  have two : 2 ≤ X.card := by
    have h : (2 : ℝ) ≤ X.card := by linarith
    exact_mod_cast h
  have finish (u : V ⊕ Y) (many : γ * D ≤ ((C.filter (H.Adj u)).card : ℝ)) :
      ∀ v ∈ X, γ^2 * D^2 ≤ ((H.finsetWalkLength 3 u (.inl v)).card : ℝ) := by
    intro v hv
    have vc : Sum.inl v ∈ C := mem_map.mpr ⟨v, hv, rfl⟩
    have bound := three_walks_into_clique H C pair u vc
    have size : C.card = X.card := card_map _
    rw [size] at bound
    have br : ((C.filter (H.Adj u)).card : ℝ) * ((X.card : ℝ) - 2) ≤
        ((H.finsetWalkLength 3 u (.inl v)).card : ℝ) := by
      have cast : (((C.filter (H.Adj u)).card * (X.card - 2) : ℕ) : ℝ) ≤
          ((H.finsetWalkLength 3 u (.inl v)).card : ℝ) := by exact_mod_cast bound
      simpa only [Nat.cast_mul, Nat.cast_sub two, Nat.cast_ofNat] using cast
    have hs : γ * D ≤ (X.card : ℝ) - 2 := by linarith
    have prod := mul_le_mul many hs (by linarith : 0 ≤ γ * D) (Nat.cast_nonneg _)
    nlinarith only [prod, br]
  cases u with
  | inl x =>
    by_cases many : γ * D ≤ ((X.filter (G.Adj x)).card : ℝ)
    · right
      apply finish
      rw [show (C.filter (H.Adj (.inl x))).card = _ from row_into_lifted G H induced X x]
      exact many
    · left
      refine ⟨x, mem_compl.mpr ?_, rfl, (lt_of_not_ge many).le⟩
      intro hx
      have row : X.filter (G.Adj x) = X.erase x := by
        ext z
        simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.2.ne.symm, h.1⟩, fun h => ⟨h.2, clique x z h.1.symm
          ((hmem x).mp hx) ((hmem z).mp h.2)⟩⟩
      rw [row, card_erase_of_mem hx, Nat.cast_sub (by omega : 1 ≤ X.card), Nat.cast_one] at many
      linarith
  | inr y =>
    right
    apply finish
    have eq : C.filter (H.Adj (.inr y)) = (univ.filter (fun x => G.degree x < D ∧
        H.Adj (.inl x) (.inr y))).map Function.Embedding.inl := by
      ext z
      cases z with
      | inl x => simp [C, hmem, H.adj_comm (.inr y) (.inl x)]
      | inr t => simp [C]
    rw [eq, card_map]
    exact newNeighbors y

omit [Fintype V] [DecidableEq V] in
private theorem pair_count_sum (A B : Finset V) :
    ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card = ∑ z ∈ A, (B.filter (G.Adj z)).card := by
  simp only [card_filter, sum_product]

omit [Fintype V] [DecidableEq V] in
private theorem pair_count_map (H : SimpleGraph (V ⊕ Y)) [DecidableRel H.Adj]
    (induced : ∀ x z, H.Adj (.inl x) (.inl z) ↔ G.Adj x z) (A B : Finset V) :
    (((A.map Function.Embedding.inl) ×ˢ (B.map Function.Embedding.inl)).filter
      fun p => H.Adj p.1 p.2).card = ((A ×ˢ B).filter fun p => G.Adj p.1 p.2).card := by
  rw [pair_count_sum, pair_count_sum, sum_map]
  apply sum_congr rfl
  exact fun z _ => row_into_lifted G H induced B z

private theorem pair_count_cut (A : Finset V) :
    ((A ×ˢ Aᶜ).filter fun p => G.Adj p.1 p.2).card = edgeCutSize G A := by
  rw [pair_count_sum, edgeCutSize]
  apply sum_congr rfl
  intro z _
  apply congrArg Finset.card
  ext t
  simp [and_comm]

/-- Every ordered choice of candidate shores in the augmentation has at least
`β²D²` ordered adjacent pairs, including the two same-shore choices. -/
theorem augmented_shore_edges (H : SimpleGraph (V ⊕ Y)) [DecidableRel H.Adj] {D : ℕ}
    (cap : ∀ z, G.degree z ≤ D)
    (clique : ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v)
    (hn : Fintype.card V + 1 = 2 * D) {γ β : ℝ} (large : 1 ≤ γ * D)
    (mass : 8 * γ * (D : ℝ)^2 ≤ deficiency G D) (hβ : 0 ≤ β) (hβγ : β ≤ γ)
    (cut : β^2 * D^2 ≤ (edgeCutSize G (deficientSet G D) : ℝ))
    (induced : ∀ x z, H.Adj (.inl x) (.inl z) ↔ G.Adj x z) (A B : Finset V) :
    let X := deficientSet G D
    (A = X ∨ A = Xᶜ) → (B = X ∨ B = Xᶜ) →
      β^2 * D^2 ≤ ((((A.map Function.Embedding.inl) ×ˢ (B.map Function.Embedding.inl)).filter
        fun p => H.Adj p.1 p.2).card : ℝ) := by
  let X := deficientSet G D
  intro _ hA hB
  change (A = X ∨ A = Xᶜ) at hA
  change (B = X ∨ B = Xᶜ) at hB
  rw [pair_count_map G H induced]
  obtain ⟨lx, lgap⟩ := deficient_clique_margins G cap clique hn mass
  change 8 * γ * D ≤ (X.card : ℝ) at lx
  change 8 * γ * D ≤ (D : ℝ) + 1 - X.card at lgap
  have βγ := mul_le_mul_of_nonneg_right hβγ (Nat.cast_nonneg D : (0 : ℝ) ≤ D)
  have βpos : 0 ≤ β * D := mul_nonneg hβ (Nat.cast_nonneg _)
  have nR : (Fintype.card V : ℝ) + 1 = 2 * D := by exact_mod_cast hn
  have part : ((Xᶜ).card : ℝ) + X.card = Fintype.card V := by exact_mod_cast card_compl_add_card X
  have hD : 1 ≤ D := by omega
  have d1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hmem (x : V) : x ∈ X ↔ G.degree x < D := by simp [X, deficientSet]
  have internal (P : Finset V) (size : β * D ≤ P.card)
      (row : ∀ w ∈ P, β * D ≤ ((P.filter (G.Adj w)).card : ℝ)) :
      β^2 * D^2 ≤ (((P ×ˢ P).filter fun p => G.Adj p.1 p.2).card : ℝ) := by
    rw [pair_count_sum, Nat.cast_sum]
    have all := sum_le_sum row
    have total : (P.card : ℝ) * (β * D) ≤ ∑ w ∈ P, ((P.filter (G.Adj w)).card : ℝ) := by
      simpa using all
    nlinarith only [total, mul_le_mul_of_nonneg_right size βpos]
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · apply internal _ (by linarith)
    intro w hw
    have eq : X.filter (G.Adj w) = X.erase w := by
      ext z
      simp only [mem_filter, mem_erase]
      exact ⟨fun h => ⟨h.2.ne.symm, h.1⟩, fun h => ⟨h.2, clique w z h.1.symm
        ((hmem w).mp hw) ((hmem z).mp h.2)⟩⟩
    rw [eq, card_erase_of_mem hw, Nat.cast_sub (card_pos.mpr ⟨w, hw⟩), Nat.cast_one]
    linarith
  · simpa only [pair_count_cut] using cut
  · have eq := pair_count_cut G Xᶜ
    rw [compl_compl, edgeCutSize_compl] at eq
    rw [eq]
    exact cut
  · apply internal _ (by linarith)
    intro w hw
    have full : G.degree w = D := by
      have h := mem_compl.mp hw
      have h' : ¬ G.degree w < D := fun s => h ((hmem w).mpr s)
      exact (cap w).antisymm (le_of_not_gt h')
    have eq : Xᶜ.filter (G.Adj w) = G.neighborFinset w \ X := by ext z; simp [and_comm]
    have partDegree := card_inter_add_card_sdiff (G.neighborFinset w) X
    rw [G.card_neighborFinset_eq_degree, full] at partDegree
    have hinside : (G.neighborFinset w ∩ X).card ≤ X.card := card_le_card inter_subset_right
    have dn : D ≤ X.card + (G.neighborFinset w \ X).card := by omega
    have dr : (D : ℝ) ≤ (X.card : ℝ) + (G.neighborFinset w \ X).card := by exact_mod_cast dn
    rw [eq]
    linarith

end Conformability
