import Overfull.SignedBalancing
import Mathlib.Combinatorics.SimpleGraph.Sum

namespace Conformability.SignedBalance

open Finset SimpleGraph Overfull.KempeSelection Overfull.PaletteBounds
open scoped Classical

/-- Two stars have enough signed leaves to make the initial signed scores
congruent to their common integer mean. The colors on the two stars are
prescribed independently. -/
theorem padding_scores {r : ℕ} (hr : 0 < r) (s : Fin r → ℤ) :
    ∃ (t : ℤ) (δ : Fin r → ℤ), (∀ i, 0 ≤ δ i ∧ δ i ≤ 2) ∧
      (∀ i, Even (s i + δ i - t)) ∧ ∑ i, (s i + δ i) = (r : ℤ) * t := by
  let bit (i : Fin r) := s i % 2
  let h (i : Fin r) := (s i + bit i) / 2
  have pair (i) : s i + bit i = 2 * h i := by dsimp [h, bit]; omega
  have bits (i) : bit i = 0 ∨ bit i = 1 := by dsimp [bit]; omega
  let H := ∑ i, h i
  let R : ℤ := r
  have pos : 0 < R := by dsimp [R]; exact_mod_cast hr
  let p := ((-H) % R).toNat
  let q := -((-H) / R)
  have remLo := Int.emod_nonneg (-H) (ne_of_gt pos)
  have remHi := Int.emod_lt_of_pos (-H) pos
  have pInt : (p : ℤ) = (-H) % R := Int.toNat_of_nonneg remLo
  have pLt : p < r := by have v : (p : ℤ) < (r : ℤ) := pInt ▸ remHi; omega
  have div : H + (p : ℤ) = R*q := by
    have eq := Int.emod_add_mul_ediv (-H) R
    dsimp [q]
    rw [mul_neg]
    omega
  let E := univ.filter (fun i => bit i = 0)
  have indicator (S : Finset (Fin r)) : (∑ i, (if i ∈ S then (2 : ℤ) else 0)) = 2*S.card := by
    rw [← sum_filter]
    simp [mul_comm]
  by_cases many : p ≤ E.card
  · obtain ⟨S, sub, card⟩ := exists_subset_card_eq many
    let δ (i : Fin r) := bit i + (if i ∈ S then 2 else 0)
    refine ⟨2*q, δ, ?_, ?_, ?_⟩
    · intro i
      by_cases yes : i ∈ S
      · simp [δ, yes, (mem_filter.mp (sub yes)).2]
      · rcases bits i with z | z <;> simp [δ, yes, z]
    · intro i
      by_cases yes : i ∈ S
      · exact ⟨h i + 1 - q, by simp only [δ, yes, ite_true]; have := pair i; omega⟩
      · exact ⟨h i - q, by simp only [δ, yes, ite_false]; have := pair i; omega⟩
    · have eq (i) : s i + δ i = 2*h i + (if i ∈ S then 2 else 0) := by
        dsimp [δ]
        rw [← add_assoc, pair]
      simp_rw [eq]
      rw [sum_add_distrib, indicator, card, ← mul_sum]
      change 2*H + 2*(p : ℤ) = R*(2*q)
      nlinarith only [div]
  · have enough : r - p ≤ Eᶜ.card := by rw [card_compl, Fintype.card_fin]; omega
    obtain ⟨S, sub, card⟩ := exists_subset_card_eq enough
    let δ (i : Fin r) := bit i + 1 - (if i ∈ S then 2 else 0)
    refine ⟨2*q-1, δ, ?_, ?_, ?_⟩
    · intro i
      by_cases yes : i ∈ S
      · have nz : bit i ≠ 0 := by simpa [E] using mem_compl.mp (sub yes)
        simp [δ, yes, (bits i).resolve_left nz]
      · rcases bits i with z | z <;> simp [δ, yes, z]
    · intro i
      by_cases yes : i ∈ S
      · exact ⟨h i - q, by simp only [δ, yes, ite_true]; have := pair i; omega⟩
      · exact ⟨h i + 1 - q, by simp only [δ, yes, ite_false]; have := pair i; omega⟩
    · have eq (i) : s i + δ i = 2*h i + 1 - (if i ∈ S then 2 else 0) := by
        dsimp [δ]
        have := pair i
        omega
      simp_rw [eq]
      rw [sum_sub_distrib, sum_add_distrib, indicator, card, ← mul_sum, Nat.cast_sub pLt.le]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      change 2*H + R - 2*(R - (p : ℤ)) = R*(2*q-1)
      nlinarith only [div]

private def star (r : ℕ) : SimpleGraph (Option (Fin r)) :=
  .fromRel (fun x _ => x = none)

private noncomputable instance (r : ℕ) : DecidableRel (star r).Adj := Classical.decRel _

private def spoke {r : ℕ} (i : Fin r) : (star r).edgeSet :=
  ⟨s(none, some i), ⟨by simp, Or.inl rfl⟩⟩

private noncomputable def starEdges (r : ℕ) : Fin r ≃ (star r).edgeSet := by
  apply Equiv.ofBijective spoke
  constructor
  · intro i j h
    simpa [spoke, Sym2.eq_iff] using congrArg Subtype.val h
  · rintro ⟨⟨x, y⟩, h⟩
    have adj : x ≠ y ∧ (x = none ∨ y = none) := h
    cases x with
    | none =>
      cases y with
      | none => exact (adj.1 rfl).elim
      | some i => exact ⟨i, rfl⟩
    | some i =>
      cases y with
      | none => exact ⟨i, Subtype.ext Sym2.eq_swap⟩
      | some j => simp at adj

variable {V : Type*} (G : SimpleGraph V) (r : ℕ)

private abbrev augmented := G.sum (star r)

private noncomputable instance : DecidableRel (augmented G r).Adj := Classical.decRel _

private noncomputable def edges : G.edgeSet ⊕ Fin r ≃ (augmented G r).edgeSet :=
  ((Equiv.refl G.edgeSet).sumCongr (starEdges r)).trans
    (edgeSetSumEquiv : (augmented G r).edgeSet ≃ G.edgeSet ⊕ (star r).edgeSet).symm

private theorem old_val (e : G.edgeSet) : ((edges G r) (.inl e)).val = e.val.map Sum.inl := by
  rcases e with ⟨⟨u,v⟩,h⟩
  rfl

private theorem spoke_val (i : Fin r) :
    ((edges G r) (.inr i)).val = s(Sum.inr none, Sum.inr (some i)) := rfl

private theorem old_at (z : V) (e : G.edgeSet) :
    Sum.inl z ∈ ((edges G r) (.inl e)).val ↔ z ∈ e.val := by
  rw [old_val, Sym2.mem_map]
  simp

private theorem old_off (z : Option (Fin r)) (e : G.edgeSet) :
    Sum.inr z ∉ ((edges G r) (.inl e)).val := by
  rw [old_val, Sym2.mem_map]
  simp

private theorem spoke_off (z : V) (i : Fin r) :
    Sum.inl z ∉ ((edges G r) (.inr i)).val := by simp [spoke_val, Sym2.mem_iff]

private theorem old_adj (e d : G.edgeSet) :
    (augmented G r).lineGraph.Adj ((edges G r) (.inl e)) ((edges G r) (.inl d)) ↔
      G.lineGraph.Adj e d := by
  rw [lineGraph_adj_iff_exists, lineGraph_adj_iff_exists]
  constructor
  · rintro ⟨ne,z,ze,zd⟩
    cases z with
    | inl v => exact ⟨fun h => ne (h ▸ rfl), v, (old_at G r _ _).mp ze, (old_at G r _ _).mp zd⟩
    | inr v => exact (old_off G r _ _ ze).elim
  · rintro ⟨ne,u,ue,ud⟩
    exact ⟨fun h => ne (Sum.inl.inj ((edges G r).injective h)), .inl u,
      (old_at G r _ _).mpr ue, (old_at G r _ _).mpr ud⟩

private theorem separate (e : G.edgeSet) (i : Fin r) :
    ¬(augmented G r).lineGraph.Adj ((edges G r) (.inl e)) ((edges G r) (.inr i)) := by
  intro adj
  obtain ⟨_,z,ze,zi⟩ := lineGraph_adj_iff_exists.mp adj
  cases z with
  | inl v => exact spoke_off G r _ _ zi
  | inr v => exact old_off G r _ _ ze

private noncomputable def restrict (F : (augmented G r).lineGraph.Coloring (Fin r)) :
    G.lineGraph.Coloring (Fin r) :=
  Coloring.mk (fun e => F ((edges G r) (.inl e))) (fun adj => F.valid ((old_adj G r _ _).mpr adj))

private noncomputable def extend (f : G.lineGraph.Coloring (Fin r)) :
    (augmented G r).lineGraph.Coloring (Fin r) := by
  apply Coloring.mk (fun e => Sum.elim f id ((edges G r).symm e))
  intro e d adj same
  obtain ⟨x,rfl⟩ := (edges G r).surjective e
  obtain ⟨y,rfl⟩ := (edges G r).surjective d
  simp only [Equiv.symm_apply_apply] at same
  cases x with
  | inl e =>
    cases y with
    | inl d => exact f.valid ((old_adj G r e d).mp adj) same
    | inr i => exact separate G r e i adj
  | inr i =>
    cases y with
    | inl e => exact separate G r e i adj.symm
    | inr j => exact (lineGraph_adj_iff_exists.mp adj).1 (congrArg (fun t => edges G r (.inr t)) same)

private theorem extend_old (f : G.lineGraph.Coloring (Fin r)) : restrict G r (extend G r f) = f := by
  apply DFunLike.ext
  intro e
  change Sum.elim f id ((edges G r).symm ((edges G r) (.inl e))) = _
  simp

private noncomputable def starPerm (F : (augmented G r).lineGraph.Coloring (Fin r)) : Equiv.Perm (Fin r) := by
  let col (i : Fin r) := F ((edges G r) (.inr i))
  apply Equiv.ofBijective col
  apply (Fintype.bijective_iff_injective_and_card _).mpr
  refine ⟨?_,rfl⟩
  intro i j h
  by_contra ne
  apply F.valid (lineGraph_adj_iff_exists.mpr ⟨fun eq => ne (Sum.inr.inj ((edges G r).injective eq)),
    .inr none, ?_, ?_⟩) h <;> simp [spoke_val, Sym2.mem_iff]

private theorem extend_perm (f : G.lineGraph.Coloring (Fin r)) : starPerm G r (extend G r f) = Equiv.refl _ := by
  apply Equiv.ext
  intro i
  change Sum.elim f id ((edges G r).symm ((edges G r) (.inr i))) = _
  simp

private theorem hit_old (F : (augmented G r).lineGraph.Coloring (Fin r)) (v : V) (c : Fin r) :
    hit F (.inl v) c ↔ hit (restrict G r F) v c := by
  constructor
  · rintro ⟨e,hv,hc⟩
    obtain ⟨old | i,rfl⟩ := (edges G r).surjective e
    · exact ⟨old,(old_at G r v old).mp hv,hc⟩
    · exact (spoke_off G r v i hv).elim
  · rintro ⟨e,hv,hc⟩
    exact ⟨_, (old_at G r v e).mpr hv, hc⟩

private theorem hit_leaf (F : (augmented G r).lineGraph.Coloring (Fin r)) (i c : Fin r) :
    hit F (.inr (some i)) c ↔ starPerm G r F i = c := by
  constructor
  · rintro ⟨e,hv,hc⟩
    obtain ⟨old | j,rfl⟩ := (edges G r).surjective e
    · exact (old_off G r _ _ hv).elim
    · have eq : i = j := by simpa [spoke_val, Sym2.mem_iff] using hv
      subst j
      exact hc
  · intro hc
    exact ⟨_, by simp [spoke_val, Sym2.mem_iff], hc⟩

private theorem hit_center (F : (augmented G r).lineGraph.Coloring (Fin r)) (c : Fin r) :
    hit F (.inr none) c := by
  let i := (starPerm G r F).symm c
  exact ⟨(edges G r) (.inr i), by simp [spoke_val, Sym2.mem_iff], (starPerm G r F).apply_symm_apply c⟩

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj]

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem star_weight (F : (augmented G r).lineGraph.Coloring (Fin r))
    (w : V → ℤ) (center : ℤ) (leaf : Fin r → ℤ) (c : Fin r) :
    weightedCoverage F c (Sum.elim w (Option.elim' center leaf)) =
      weightedCoverage (restrict G r F) c w + center + leaf ((starPerm G r F).symm c) := by
  simp only [weightedCoverage, sum_filter, Fintype.sum_sum_type, Fintype.sum_option,
    Sum.elim_inl, Sum.elim_inr, Option.elim'_none, Option.elim'_some,
    hit_old, hit_leaf, hit_center, ite_true]
  simp_rw [← (starPerm G r F).eq_symm_apply]
  simp [add_assoc, add_comm, add_left_comm]

private theorem unit_weight {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d : ℕ} (f : H.lineGraph.Coloring (Fin d)) (c : Fin d) :
    weightedCoverage f c (fun _ => 1) = 2 * ((colorClass f c).card : ℤ) := by
  have covered : univ.filter (fun v => hit f v c) = endpoints f c := by
    ext v
    constructor
    · intro hv
      obtain ⟨e,he,hc⟩ := (mem_filter.mp hv).2
      exact mem_biUnion.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,hc⟩,Sym2.mem_toFinset.mpr he⟩
    · intro hv
      obtain ⟨e,hc,he⟩ := mem_biUnion.mp hv
      exact mem_filter.mpr ⟨mem_univ _,e,Sym2.mem_toFinset.mp he,(mem_filter.mp hc).2⟩
  simp [weightedCoverage, covered, card_endpoints]

private theorem class_restrict (F : (augmented G r).lineGraph.Coloring (Fin r)) (c : Fin r) :
    (colorClass F c).card = (colorClass (restrict G r F) c).card + 1 := by
  have weight := star_weight G r F (fun _ => 1) 1 (fun _ => 1) c
  have const : Sum.elim (fun _ : V => (1 : ℤ)) (Option.elim' 1 (fun _ : Fin r => 1)) = fun _ => 1 := by
    funext x
    cases x with
    | inl v => rfl
    | inr i => cases i <;> rfl
  rw [const, unit_weight, unit_weight] at weight
  omega

private def plusLabels (lab : V → Bool) (S : Finset (Fin r)) :
    V ⊕ Option (Fin r) → Bool := Sum.elim lab (Option.elim' false (fun i => decide (i ∈ S)))

private def plusSigns (side : V → Bool) : V ⊕ Option (Fin r) → Bool :=
  Sum.elim side (fun _ => true)

omit [DecidableEq V] [DecidableRel G.Adj] in
private theorem score_restrict (F : (augmented G r).lineGraph.Coloring (Fin r)) (c : Fin r)
    (lab side : V → Bool) (S : Finset (Fin r)) :
    partScore F c (plusLabels r lab S) true (plusSigns r side) =
      partScore (restrict G r F) c lab true side + (if (starPerm G r F).symm c ∈ S then 1 else 0) := by
  let w (v : V) := if lab v = true then sideWeight side v else 0
  let mark (i : Fin r) : ℤ := if i ∈ S then 1 else 0
  have weights : (fun v => if plusLabels r lab S v = true then sideWeight (plusSigns r side) v else 0) =
      Sum.elim w (Option.elim' 0 mark) := by
    funext x
    cases x with
    | inl v => rfl
    | inr i => cases i <;> simp [plusLabels, plusSigns, sideWeight, mark]
  simpa only [partScore, weights, add_zero, w, mark] using star_weight G r F w 0 mark c

private theorem plain_congruent {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d : ℕ} (f : H.lineGraph.Coloring (Fin d)) (c : Fin d)
    (lab side : W → Bool) : Even (partScore f c lab true (fun _ => true) - partScore f c lab true side) := by
  let neg := univ.filter (fun v => hit f v c ∧ lab v = true ∧ side v = false)
  let pos := univ.filter (fun v => hit f v c ∧ lab v = true ∧ side v = true)
  let all := univ.filter (fun v => hit f v c ∧ lab v = true)
  have split : pos.card + neg.card = all.card := by
    have cut := card_filter_add_card_filter_not (s := all) (fun v => side v = true)
    have posEq : all.filter (fun v => side v = true) = pos := by ext v; simp [pos, all, and_assoc]
    have negEq : all.filter (fun v => side v ≠ true) = neg := by ext v; simp [neg, all, and_assoc]
    rwa [posEq, negEq] at cut
  rw [partScore_eq_cards, partScore_eq_cards]
  simp only [and_true, Bool.true_eq_false, and_false, filter_false, card_empty, Nat.cast_zero, sub_zero]
  change Even ((all.card : ℤ) - ((pos.card : ℤ) - neg.card))
  exact ⟨neg.card, by omega⟩

private theorem plain_pair_total {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d : ℕ} (f : H.lineGraph.Coloring (Fin d)) (c : Fin d) (lab : W → Bool) :
    partScore f c lab true (fun _ => true) + partScore f c lab false (fun _ => true) =
      2 * ((colorClass f c).card : ℤ) := by
  rw [← unit_weight]
  simp only [partScore, weightedCoverage, ← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  cases lab v <;> simp [sideWeight]

private theorem exact_on_one_part {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {d : ℕ} (f : H.lineGraph.Coloring (Fin d)) (lab side : W → Bool) (t : ℤ)
    (cong : ∀ c, Even (partScore f c lab true side - t))
    (mean : ∑ c, partScore f c lab true side = (d : ℤ)*t) :
    ∃ g : H.lineGraph.Coloring (Fin d), (∀ c, partScore g c lab true side = t) ∧
      ∀ a b, (colorClass g a).card ≤ (colorClass g b).card + 3 := by
  have common (l : Bool) (a b : Fin d) :
      Even (partScore f a lab l (fun _ => true) - partScore f b lab l (fun _ => true)) := by
    obtain ⟨p,hp⟩ := plain_congruent f a lab side
    obtain ⟨q,hq⟩ := plain_congruent f b lab side
    obtain ⟨u,hu⟩ := cong a
    obtain ⟨v,hv⟩ := cong b
    cases l with
    | true => exact ⟨p-q+u-v, by omega⟩
    | false =>
      have h₁ := plain_pair_total f a lab
      have h₂ := plain_pair_total f b lab
      exact ⟨((colorClass f a).card : ℤ) - (colorClass f b).card - (p-q+u-v), by omega⟩
  obtain ⟨g, _, exactAt, spread⟩ := signed_balancing f lab side univ {true} (fun _ => t)
    (by simp) common (by simpa using cong) (by simpa using mean)
  refine ⟨g, exactAt true (by simp), ?_⟩
  simpa using spread

private theorem simultaneous (f : G.lineGraph.Coloring (Fin r)) (hr : 0 < r)
    (lab side : V → Bool) :
    ∃ g : G.lineGraph.Coloring (Fin r),
      (∀ a b, |partScore g a lab true side - partScore g b lab true side| ≤ 2) ∧
      ∀ a b, (colorClass g a).card ≤ (colorClass g b).card + 3 := by
  let s (c : Fin r) := partScore f c lab true side
  obtain ⟨t, δ, bounds, parity, sum⟩ := padding_scores hr s
  let S := univ.filter (fun c => 1 ≤ δ c)
  let T := univ.filter (fun c => 2 ≤ δ c)
  have split (c : Fin r) : (if c ∈ S then (1:ℤ) else 0) + (if c ∈ T then 1 else 0) = δ c := by
    have h := bounds c
    simp only [S, T, mem_filter, mem_univ, true_and]
    split <;> split <;> omega
  let K := augmented G r
  let f₁ := extend G r f
  let f₂ := extend K r f₁
  let L₁ := plusLabels r lab S
  let s₁ := plusSigns r side
  let L₂ := plusLabels r L₁ T
  let s₂ := plusSigns r s₁
  have initial (c : Fin r) : partScore f₂ c L₂ true s₂ = s c + δ c := by
    change partScore (extend K r f₁) c (plusLabels r L₁ T) true (plusSigns r s₁) = _
    rw [score_restrict, extend_old, extend_perm]
    change partScore (extend G r f) c (plusLabels r lab S) true (plusSigns r side) +
      (if c ∈ T then 1 else 0) = _
    rw [score_restrict, extend_old, extend_perm]
    change s c + (if c ∈ S then 1 else 0) + (if c ∈ T then 1 else 0) = _
    rw [add_assoc, split]
  obtain ⟨F, exactAt, spread⟩ := exact_on_one_part f₂ L₂ s₂ t
    (fun c => initial c ▸ parity c) (by simpa only [initial] using sum)
  let g₁ := restrict K r F
  let g := restrict G r g₁
  have range (c : Fin r) : t-2 ≤ partScore g c lab true side ∧ partScore g c lab true side ≤ t := by
    have first := score_restrict G r g₁ c lab side S
    have second := score_restrict K r F c L₁ s₁ T
    have terminal := exactAt c
    change partScore F c (plusLabels r L₁ T) true (plusSigns r s₁) = t at terminal
    change partScore g₁ c L₁ true s₁ = partScore g c lab true side + _ at first
    change _ = partScore g₁ c L₁ true s₁ + _ at second
    split at first <;> split at second <;> omega
  refine ⟨g, fun a b => abs_le.mpr ⟨by have := range a; have := range b; omega,
    by have := range a; have := range b; omega⟩, ?_⟩
  intro a b
  have full := spread a b
  have ha := class_restrict K r F a
  have hb := class_restrict K r F b
  have hga := class_restrict G r g₁ a
  have hgb := class_restrict G r g₁ b
  change (colorClass F a).card = (colorClass g₁ a).card + 1 at ha
  change (colorClass F b).card = (colorClass g₁ b).card + 1 at hb
  change (colorClass g₁ a).card = (colorClass g a).card + 1 at hga
  change (colorClass g₁ b).card = (colorClass g b).card + 1 at hgb
  omega

private theorem hit_iff_endpoint (f : G.lineGraph.Coloring (Fin r)) (v : V) (c : Fin r) :
    hit f v c ↔ v ∈ endpoints f c := by
  constructor
  · rintro ⟨e,he,hc⟩
    exact mem_biUnion.mpr ⟨e, mem_filter.mpr ⟨mem_univ _,hc⟩, Sym2.mem_toFinset.mpr he⟩
  · intro hv
    obtain ⟨e,hc,he⟩ := mem_biUnion.mp hv
    exact ⟨e,Sym2.mem_toFinset.mp he,(mem_filter.mp hc).2⟩

/-- Lemma 6.1 of the 3 December manuscript. The signed sums count actual
endpoints on the two disjoint sets and the second bound counts original
edges. Both bounds hold in the same proper edge coloring. -/
theorem _root_.Conformability.lemma_6_1 (f : G.lineGraph.Coloring (Fin r)) (hr : 0 < r)
    (A B : Finset V) (disjoint : Disjoint A B) :
    ∃ g : G.lineGraph.Coloring (Fin r),
      (∀ i j, |(((endpoints g i ∩ A).card : ℤ) - (endpoints g i ∩ B).card) -
        (((endpoints g j ∩ A).card : ℤ) - (endpoints g j ∩ B).card)| ≤ 2) ∧
      ∀ i j, |((colorClass g i).card : ℤ) - (colorClass g j).card| ≤ 3 := by
  let lab (v : V) := decide (v ∈ A ∨ v ∈ B)
  let side (v : V) := decide (v ∈ A)
  obtain ⟨g, signed, spread⟩ := simultaneous G r f hr lab side
  have score (i : Fin r) : partScore g i lab true side =
      ((endpoints g i ∩ A).card : ℤ) - (endpoints g i ∩ B).card := by
    rw [partScore_eq_cards]
    have pos : univ.filter (fun v => hit g v i ∧ lab v = true ∧ side v = true) = endpoints g i ∩ A := by
      ext v
      simp [hit_iff_endpoint, lab, side]
      tauto
    have neg : univ.filter (fun v => hit g v i ∧ lab v = true ∧ side v = false) = endpoints g i ∩ B := by
      ext v
      have ex : v ∈ A → v ∉ B := fun hv => Finset.disjoint_left.mp disjoint hv
      simp [hit_iff_endpoint, lab, side]
      tauto
    rw [pos, neg]
  refine ⟨g, ?_, ?_⟩
  · simpa only [score] using signed
  · intro i j
    have h₁ := spread i j
    have h₂ := spread j i
    exact abs_le.mpr ⟨by omega, by omega⟩

end Conformability.SignedBalance
