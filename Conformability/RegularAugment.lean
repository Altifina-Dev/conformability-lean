import Conformability.Parity
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-! A regular augmentation for the large-cut branch of Section 2.3, Step 3. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

variable {V Y : Type*}

/-- Select `r` columns, using columns of minimum load first. -/
private theorem lowest_columns [Fintype Y] [Nonempty Y] (load : Y → ℕ)
    (balanced : ∀ i j, load i ≤ load j + 1) (r : ℕ) (hr : r ≤ Fintype.card Y) :
    ∃ T : Finset Y, T.card = r ∧ ∀ i ∈ T, ∀ j ∉ T, load i ≤ load j := by
  have hex : ∃ k, ∃ y, load y = k := ⟨_, Classical.arbitrary Y, rfl⟩
  obtain ⟨y₀, h₀⟩ := Nat.find_spec hex
  have minLoad (y : Y) : Nat.find hex ≤ load y := Nat.find_min' hex ⟨y, rfl⟩
  let B := univ.filter fun y => load y = Nat.find hex
  by_cases small : r ≤ B.card
  · obtain ⟨T, sub, hcard⟩ := exists_subset_card_eq small
    refine ⟨T, hcard, fun i hi j _ => ?_⟩
    have h := (mem_filter.mp (sub hi)).2
    exact h.le.trans (minLoad j)
  · have size : r - B.card ≤ Bᶜ.card := by
      have h := card_compl_add_card B
      omega
    obtain ⟨P, sub, hcard⟩ := exists_subset_card_eq size
    have dis : Disjoint B P := disjoint_left.mpr fun _ hb hp => (mem_compl.mp (sub hp)) hb
    refine ⟨B ∪ P, by rw [card_union_of_disjoint dis, hcard]; omega, ?_⟩
    intro i _ j hj
    have hnot : load j ≠ Nat.find hex := fun h =>
      hj (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    have := minLoad j
    have := balanced i y₀
    omega

/-- Prescribed row lengths can be distributed as distinct neighbors in each
row so that column loads differ by at most one. -/
theorem balanced_neighborhoods [Fintype V] [Fintype Y] [DecidableEq Y] [Nonempty Y] (d : V → ℕ)
    (cap : ∀ x, d x ≤ Fintype.card Y) :
    ∃ R : V → Finset Y, (∀ x, (R x).card = d x) ∧
      ∀ i j : Y, (univ.filter fun x => i ∈ R x).card ≤ (univ.filter fun x => j ∈ R x).card + 1 := by
  have rows (s : Finset V) : ∃ R : V → Finset Y, (∀ x ∈ s, (R x).card = d x) ∧
      ∀ i j : Y, (s.filter fun x => i ∈ R x).card ≤ (s.filter fun x => j ∈ R x).card + 1 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | @insert x s hx ih =>
      obtain ⟨R, sizes, bal⟩ := ih
      let load (y : Y) := (s.filter fun z => y ∈ R z).card
      obtain ⟨T, target, low⟩ := lowest_columns load bal _ (cap x)
      let R' (z : V) := if z = x then T else R z
      have upd (y : Y) : ((insert x s).filter fun z => y ∈ R' z).card =
          load y + if y ∈ T then 1 else 0 := by
        have same : (s.filter fun z => y ∈ R' z) = s.filter fun z => y ∈ R z := by
          apply filter_congr
          intro z hz
          have h : z ≠ x := fun h => hx (h ▸ hz)
          simp [R', h]
        have notin : x ∉ s.filter fun z => y ∈ R z := fun h => hx (mem_filter.mp h).1
        rw [filter_insert, same]
        by_cases h : y ∈ T <;> simp [R', h, notin, load]
      refine ⟨R', ?_, fun i j => ?_⟩
      · intro z hz
        rcases mem_insert.mp hz with rfl | hz
        · simpa [R'] using target
        · simpa [R', show z ≠ x from fun h => hx (h ▸ hz)] using sizes z hz
      · rw [upd, upd]
        have hb : load i ≤ load j + 1 := bal i j
        by_cases hi : i ∈ T <;> by_cases hj : j ∈ T <;> simp [hi, hj]
        all_goals first | exact hb | exact low i hi j hj | omega
  obtain ⟨R, hs, hb⟩ := rows univ
  exact ⟨R, fun x => hs x (mem_univ _), hb⟩

private theorem movable_neighbor [Fintype Y] (H : SimpleGraph Y) {a b : Y}
    (higher : H.degree b < H.degree a) : ∃ w, H.Adj a w ∧ w ≠ b ∧ ¬ H.Adj b w := by
  by_contra! h
  have sub : (H.neighborFinset a).erase b ⊆ (H.neighborFinset b).erase a := by
    intro w hw
    obtain ⟨hne, ha⟩ := mem_erase.mp hw
    have adj := (H.mem_neighborFinset _ _).mp ha
    exact mem_erase.mpr ⟨adj.ne.symm, (H.mem_neighborFinset _ _).mpr (h w adj hne)⟩
  have hc := card_le_card sub
  by_cases hab : H.Adj a b
  · rw [card_erase_of_mem ((H.mem_neighborFinset _ _).mpr hab),
      card_erase_of_mem ((H.mem_neighborFinset _ _).mpr hab.symm),
      H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hc
    have hp := H.degree_pos_iff_exists_adj b |>.mpr ⟨a, hab.symm⟩
    omega
  · rw [erase_eq_of_notMem (fun m => hab ((H.mem_neighborFinset _ _).mp m)),
      erase_eq_of_notMem (fun m => hab ((H.mem_neighborFinset _ _).mp m).symm),
      H.card_neighborFinset_eq_degree, H.card_neighborFinset_eq_degree] at hc
    omega

private theorem shift_degree [Fintype Y] (H : SimpleGraph Y) {a b : Y}
    (higher : H.degree b < H.degree a) :
    ∃ K : SimpleGraph Y, K.degree a + 1 = H.degree a ∧ K.degree b = H.degree b + 1 ∧
      ∀ z, z ≠ a → z ≠ b → K.degree z = H.degree z := by
  obtain ⟨w, haw, hwb, hbw⟩ := movable_neighbor H higher
  have hab : a ≠ b := by rintro rfl; omega
  let K := (H \ edge a w) ⊔ edge b w
  let _ : DecidableRel K.Adj := fun x y => Classical.propDecidable (K.Adj x y)
  have adj (x y : Y) : K.Adj x y ↔
      (H.Adj x y ∧ ¬ ((x = a ∧ y = w ∨ x = w ∧ y = a) ∧ x ≠ y)) ∨
      ((x = b ∧ y = w ∨ x = w ∧ y = b) ∧ x ≠ y) := by
    simp only [K, sup_adj, sdiff_adj, edge_adj]
  have rowA : K.neighborFinset a = (H.neighborFinset a).erase w := by
    ext t
    simp only [mem_erase, mem_neighborFinset, adj]
    grind [haw.ne]
  have rowB : K.neighborFinset b = insert w (H.neighborFinset b) := by
    ext t
    simp only [mem_insert, mem_neighborFinset, adj]
    grind [haw.ne]
  have rowW : K.neighborFinset w = insert b ((H.neighborFinset w).erase a) := by
    ext t
    simp only [mem_erase, mem_insert, mem_neighborFinset, adj]
    grind [haw.ne]
  have wa : w ∈ H.neighborFinset a := (H.mem_neighborFinset _ _).mpr haw
  have aw : a ∈ H.neighborFinset w := (H.mem_neighborFinset _ _).mpr haw.symm
  have wb : w ∉ H.neighborFinset b := fun h => hbw ((H.mem_neighborFinset _ _).mp h)
  have bw : b ∉ (H.neighborFinset w).erase a := fun h =>
    hbw ((H.mem_neighborFinset _ _).mp (mem_erase.mp h).2).symm
  refine ⟨K, ?_, ?_, ?_⟩
  · rw [← card_neighborFinset_eq_degree, rowA, card_erase_of_mem wa, H.card_neighborFinset_eq_degree]
    omega
  · rw [← card_neighborFinset_eq_degree, rowB, card_insert_of_notMem wb, H.card_neighborFinset_eq_degree]
  · intro z hza hzb
    by_cases h : z = w
    · subst z
      rw [← card_neighborFinset_eq_degree, rowW, card_insert_of_notMem bw,
        card_erase_of_mem aw, H.card_neighborFinset_eq_degree]
      have hpos := H.degree_pos_iff_exists_adj w |>.mpr ⟨a, haw.symm⟩
      omega
    · have eq : K.neighborFinset z = H.neighborFinset z := by
        ext t
        simp only [mem_neighborFinset, adj]
        tauto
      exact congrArg Finset.card eq

private theorem graph_of_even_sum [Fintype Y] (t : Y → ℕ) (cap : ∀ y, t y < Fintype.card Y)
    (parity : Even (∑ y, t y)) : ∃ H : SimpleGraph Y, ∑ y, H.degree y = ∑ y, t y := by
  obtain ⟨m, hm⟩ := parity
  let C : SimpleGraph Y := ⊤
  have enough (y : Y) : t y ≤ C.degree y := by
    rw [← C.card_neighborFinset_eq_degree]
    simp only [C, neighborFinset_top, card_compl, card_singleton]
    have := cap y
    omega
  have bound := sum_le_sum (s := univ) (fun y _ => enough y)
  rw [C.sum_degrees_eq_twice_card_edges, hm] at bound
  obtain ⟨T, sub, hcount⟩ := exists_subset_card_eq (by omega : m ≤ C.edgeFinset.card)
  let H := fromEdgeSet (T : Set (Sym2 Y))
  let _ : DecidableRel H.Adj := fun x y => Classical.propDecidable (H.Adj x y)
  have hs : H.edgeFinset = T := by
    ext e
    rw [mem_edgeFinset]
    change e ∈ (fromEdgeSet (T : Set (Sym2 Y))).edgeSet ↔ e ∈ T
    rw [edgeSet_fromEdgeSet]
    exact ⟨fun h => h.1, fun h => ⟨h, C.edgeSet_subset_compl_diagSet (mem_edgeFinset.mp (sub h))⟩⟩
  refine ⟨H, ?_⟩
  have hsum := H.sum_degrees_eq_twice_card_edges
  have hedge : H.edgeFinset.card = m := (congrArg Finset.card hs).trans hcount
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hedge hsum
  omega

/-- Every almost-constant degree sequence below the order, with even sum,
is realized on the specified vertex labels by a simple graph. -/
theorem realize_almost_regular [Fintype Y] (t : Y → ℕ) (cap : ∀ y, t y < Fintype.card Y)
    (bal : ∀ i j, t i ≤ t j + 1) (parity : Even (∑ y, t y)) :
    ∃ H : SimpleGraph Y, ∀ y, H.degree y = t y := by
  let good (k : ℕ) := ∃ H : SimpleGraph Y, (∑ y, H.degree y) = ∑ y, t y ∧
    (∑ y, (H.degree y - t y)) = k
  obtain ⟨H₀, total₀⟩ := graph_of_even_sum t cap parity
  have existsGood : ∃ k, good k := ⟨_, H₀, total₀, rfl⟩
  obtain ⟨H, total, best⟩ := Nat.find_spec existsGood
  have opposite (f g : Y → ℕ) (sumEq : ∑ y, f y = ∑ y, g y) {a : Y}
      (ha : g a < f a) : ∃ b, f b < g b := by
    by_contra! h
    have hlt := sum_lt_sum (s := univ) (fun y _ => h y) ⟨a, mem_univ _, ha⟩
    omega
  refine ⟨H, ?_⟩
  suffices noHigh : ∀ a, H.degree a ≤ t a by
    intro y
    apply (noHigh y).antisymm
    by_contra! lower
    obtain ⟨a, ha⟩ := opposite t (fun z => H.degree z) total.symm lower
    exact (noHigh a).not_gt ha
  intro a
  by_contra! ha
  obtain ⟨b, hb⟩ := opposite (fun z => H.degree z) t total ha
  have higher : H.degree b < H.degree a := by have := bal b a; omega
  have hab : a ≠ b := by rintro rfl; omega
  obtain ⟨K, ka, kb, other⟩ := shift_degree H higher
  have sumDeg : (∑ y, K.degree y) + 1 = (∑ y, H.degree y) + 1 := by
    have step (y : Y) : K.degree y + (if y = a then 1 else 0) =
        H.degree y + (if y = b then 1 else 0) := by
      by_cases hya : y = a
      · subst y
        simpa [hab] using ka
      by_cases hyb : y = b
      · subst y
        simpa [hab.symm] using kb
      · simp [hya, hyb, other y hya hyb]
    simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun y _ => step y)
  have sumErr : (∑ y, (K.degree y - t y)) + 1 = ∑ y, (H.degree y - t y) := by
    have step (y : Y) : (K.degree y - t y) + (if y = a then 1 else 0) = H.degree y - t y := by
      by_cases hya : y = a
      · subst y
        simp only [↓reduceIte]
        omega
      by_cases hyb : y = b
      · subst y
        simp only [hya, ↓reduceIte, Nat.add_zero]
        omega
      simp [hya, other y hya hyb]
    simpa [sum_add_distrib] using sum_congr (s₁ := univ) rfl (fun y _ => step y)
  have hgood : good (∑ y, (K.degree y - t y)) := ⟨K, by omega, rfl⟩
  have hmin := Nat.find_min' existsGood hgood
  omega

/-- Combine two induced graphs with specified left-to-right neighbor sets. -/
def joinWithRows (G : SimpleGraph V) (K : SimpleGraph Y) (R : V → Finset Y) :
    SimpleGraph (V ⊕ Y) where
  Adj
    | .inl x, .inl z => G.Adj x z
    | .inl x, .inr y | .inr y, .inl x => y ∈ R x
    | .inr y, .inr z => K.Adj y z
  symm := by
    constructor
    rintro (x|y) (z|w) h
    · exact G.adj_symm h
    · exact h
    · exact h
    · exact K.adj_symm h
  loopless := ⟨by rintro (x|y); exacts [G.loopless.irrefl x, K.loopless.irrefl y]⟩

private theorem join_degrees [Fintype V] [Fintype Y] [DecidableEq Y]
    (G : SimpleGraph V) [DecidableRel G.Adj] (K : SimpleGraph Y) (R : V → Finset Y) :
    (∀ x, (joinWithRows G K R).degree (.inl x) = G.degree x + (R x).card) ∧
      ∀ y, (joinWithRows G K R).degree (.inr y) = (univ.filter fun x => y ∈ R x).card + K.degree y := by
  constructor
  · intro x
    have eq : (joinWithRows G K R).neighborFinset (.inl x) = (G.neighborFinset x).disjSum (R x) := by
      ext w
      cases w <;> simp only [mem_neighborFinset, inl_mem_disjSum, inr_mem_disjSum] <;> rfl
    simpa only [card_neighborFinset_eq_degree, card_disjSum] using congrArg Finset.card eq
  · intro y
    have eq : (joinWithRows G K R).neighborFinset (.inr y) =
        (univ.filter fun x => y ∈ R x).disjSum (K.neighborFinset y) := by
      ext w
      cases w <;> simp only [mem_neighborFinset, inl_mem_disjSum, inr_mem_disjSum, mem_filter,
        mem_univ, true_and] <;> rfl
    simpa only [card_neighborFinset_eq_degree, card_disjSum] using congrArg Finset.card eq

/-- In a balanced collection the count at each label is the floor or ceiling
of the average. -/
private theorem balanced_count_bounds [Fintype Y] (load : Y → ℕ)
    (bal : ∀ i j, load i ≤ load j + 1) (y : Y) :
    (∑ z, load z) / Fintype.card Y ≤ load y ∧
      load y ≤ ((∑ z, load z) + Fintype.card Y - 1) / Fintype.card Y := by
  have : Nonempty Y := ⟨y⟩
  have mpos := Fintype.card_pos (α := Y)
  have upper := sum_lt_sum (s := univ) (fun z _ => bal z y)
    ⟨y, mem_univ _, Nat.lt_add_one (load y)⟩
  have up : ∑ z, load z < (load y + 1) * Fintype.card Y := by simpa [Nat.mul_comm] using upper
  refine ⟨?_, ?_⟩
  · have := (Nat.div_lt_iff_lt_mul mpos).mpr up
    omega
  · apply (Nat.le_div_iff_mul_le mpos).mpr
    by_cases zero : load y = 0
    · simp [zero]
    have hl (z : Y) : load y - 1 ≤ load z := by have := bal y z; omega
    have lower := sum_lt_sum (s := univ) (fun z _ => hl z) ⟨y, mem_univ _, by omega⟩
    have low : (load y - 1) * Fintype.card Y < ∑ z, load z := by simpa [Nat.mul_comm] using lower
    have heq : load y * Fintype.card Y = (load y - 1) * Fintype.card Y + Fintype.card Y := by
      conv_lhs => rw [show load y = (load y - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
    omega

/-- At order `2D-1` the graph embeds as the original induced shore of a
`D`-regular graph with `2D+5` new vertices. Each old vertex sends precisely its
deficiency across the cut, and each new vertex receives the floor or ceiling
of the average cross degree. -/
theorem regular_augmentation [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}
    (order : Fintype.card V + 1 = 2 * D) (cap : ∀ x, G.degree x ≤ D) :
    ∃ H : SimpleGraph (V ⊕ Fin (2 * D + 5)),
      (∀ x z, H.Adj (.inl x) (.inl z) ↔ G.Adj x z) ∧ (∀ w, H.degree w = D) ∧
      (∀ x, (univ.filter fun y => H.Adj (.inl x) (.inr y)).card = D - G.degree x) ∧
      ∀ y, let c := (univ.filter fun x => H.Adj (.inl x) (.inr y)).card
        deficiency G D / (2 * D + 5) ≤ c ∧ c ≤ (deficiency G D + (2 * D + 5) - 1) / (2 * D + 5) ∧ c ≤ D := by
  let Y := Fin (2 * D + 5)
  have ny : Fintype.card Y = 2 * D + 5 := Fintype.card_fin _
  have dpos : 0 < D := by omega
  obtain ⟨R, row, bal⟩ := balanced_neighborhoods (Y := Y) (fun x => D - G.degree x)
    (fun x => by rw [ny]; omega)
  let load (y : Y) := (univ.filter fun x => y ∈ R x).card
  have sumLoad : ∑ y, load y = deficiency G D := by
    simp only [load, card_filter]
    rw [sum_comm]
    unfold deficiency
    apply sum_congr rfl
    intro x _
    simpa using row x
  have base := deficiency_add_sum_degrees G cap
  have loadCap (y : Y) : load y ≤ D := by
    by_contra! h
    have hl (z : Y) : D ≤ load z := by have h' : load y ≤ load z + 1 := bal y z; omega
    have hs := sum_le_sum (s := univ) (fun z _ => hl z)
    have mass : Fintype.card Y * D ≤ deficiency G D := by simpa [sumLoad] using hs
    have strict := Nat.mul_lt_mul_of_pos_right (show Fintype.card V < Fintype.card Y by omega) dpos
    omega
  let need (y : Y) := D - load y
  have residual : (∑ y, need y) + (∑ y, load y) = Fintype.card Y * D := by
    rw [← sum_add_distrib]
    simp [need, Nat.sub_add_cancel (loadCap _)]
  have even : Even (∑ y, need y) := by
    rw [G.sum_degrees_eq_twice_card_edges] at base
    rw [sumLoad] at residual
    have diff : Fintype.card Y * D = Fintype.card V * D + 6 * D := by
      rw [show Fintype.card Y = Fintype.card V + 6 by omega, Nat.add_mul]
    exact ⟨3 * D + G.edgeFinset.card, by omega⟩
  have balNeed (i j : Y) : need i ≤ need j + 1 := by
    have h : load j ≤ load i + 1 := bal j i
    dsimp [need]
    omega
  obtain ⟨K, ht⟩ := realize_almost_regular need (fun y => by dsimp [need]; omega) balNeed even
  let H := joinWithRows G K R
  obtain ⟨old, new⟩ := join_degrees G K R
  refine ⟨H, fun _ _ => Iff.rfl, ?_, ?_, ?_⟩
  · rintro (x|y)
    · change (joinWithRows G K R).degree (.inl x) = D
      rw [old, row]
      have := cap x
      omega
    · change (joinWithRows G K R).degree (.inr y) = D
      rw [new, ht]
      change load y + (D - load y) = D
      have := loadCap y
      omega
  · intro x
    have eq : (univ.filter fun y => H.Adj (.inl x) (.inr y)) = R x := by
      ext y
      simp only [mem_filter, mem_univ, true_and]
      rfl
    rw [eq, row]
  · intro y
    have eq : (univ.filter fun x => H.Adj (.inl x) (.inr y)) = univ.filter (fun x => y ∈ R x) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      rfl
    dsimp only
    rw [eq]
    have bounds := balanced_count_bounds load bal y
    rw [sumLoad, ny] at bounds
    exact ⟨bounds.1, bounds.2, loadCap y⟩

/-- With the large deficiency of Step 3 every new vertex has at least `γD`
neighbors among the original deficient vertices. -/
theorem regular_augmentation_for_walks [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hD : 5 ≤ D) (order : Fintype.card V + 1 = 2 * D) (cap : ∀ x, G.degree x ≤ D)
    {γ : ℝ} (large : 1 ≤ γ * D) (mass : 8 * γ * (D : ℝ)^2 ≤ deficiency G D) :
    ∃ H : SimpleGraph (V ⊕ Fin (2 * D + 5)),
      (∀ x z, H.Adj (.inl x) (.inl z) ↔ G.Adj x z) ∧ (∀ w, H.degree w = D) ∧
      (∀ x, (univ.filter fun y => H.Adj (.inl x) (.inr y)).card = D - G.degree x) ∧
      ∀ y, γ * D ≤ ((univ.filter fun x => G.degree x < D ∧ H.Adj (.inl x) (.inr y)).card : ℝ) := by
  obtain ⟨H, induced, reg, rows, columns⟩ := regular_augmentation G order cap
  refine ⟨H, induced, reg, rows, ?_⟩
  intro y
  let m := 2 * D + 5
  let q := deficiency G D / m
  have size : (m : ℝ) ≤ 3 * D := by exact_mod_cast (show m ≤ 3 * D by dsimp [m]; omega)
  have less : deficiency G D < (q + 1) * m :=
    (Nat.div_lt_iff_lt_mul (by dsimp [m]; omega : 0 < m)).mp (Nat.lt_succ_self q)
  have lessR : (deficiency G D : ℝ) < ((q : ℝ) + 1) * m := by exact_mod_cast less
  have qlow : γ * D ≤ (q : ℝ) := by
    by_contra! h
    have prod := mul_le_mul (show (q : ℝ) + 1 ≤ 2 * (γ * D) by linarith)
      size (Nat.cast_nonneg m) (show 0 ≤ 2 * (γ * D) by linarith)
    have pos := mul_pos (show 0 < γ * D by linarith) (show 0 < (D : ℝ) by exact_mod_cast (by omega : 0 < D))
    nlinarith only [mass, lessR, prod, pos]
  have same : (univ.filter fun x => G.degree x < D ∧ H.Adj (.inl x) (.inr y)) =
      univ.filter (fun x => H.Adj (.inl x) (.inr y)) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro hxy
    have mem : y ∈ univ.filter (fun z => H.Adj (.inl x) (.inr z)) := mem_filter.mpr ⟨mem_univ _, hxy⟩
    have hpos := card_pos.mpr ⟨y, mem⟩
    rw [rows x] at hpos
    omega
  rw [same]
  exact qlow.trans (by exact_mod_cast (columns y).1)

end Conformability
