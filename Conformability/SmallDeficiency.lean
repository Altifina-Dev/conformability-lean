import Conformability.Pairs

/-! The small-deficiency obstruction bound (Lemma 2.3(2)). -/

namespace Conformability

open Finset

variable {V : Type*} [Fintype V] {G : SimpleGraph V} {D : ℕ}

private theorem classesOfSize_sum (c : G.Coloring (Fin (D+1))) (r : ℕ) :
    classesOfSize c r = ∑ i, if colorClassSize (fun v => c v) i = r then 1 else 0 := by
  classical
  rw [← card_filter]
  let fiber (i : Fin (D+1)) :=
    (@Finset.filter V (fun v => c v = i) (Classical.decPred _) univ).card
  change (@Finset.filter (Fin (D+1)) (fun i => fiber i = r) (Classical.decPred _) univ).card = _
  apply congrArg Finset.card
  ext i
  simp only [mem_filter, mem_univ, true_and]
  suffices he : fiber i = colorClassSize (fun v => c v) i by rw [he]
  unfold fiber colorClassSize
  apply congrArg Finset.card
  ext v
  simp

private theorem parity_count_pairs (c : G.Coloring (Fin (D+1)))
    (hs : ∀ i, (univ.filter (fun v => c v = i)).card ≤ 2) :
    oppositeParityCount (fun v => c v) =
      if Fintype.card V % 2 = 0 then classesOfSize c 1
      else classesOfSize c 0 + classesOfSize c 2 := by
  classical
  rw [oppositeParityCount, card_filter]
  split_ifs with h
  · rw [classesOfSize_sum]
    apply sum_congr rfl
    intro i _
    have hb : colorClassSize (fun v => c v) i ≤ 2 := hs i
    split_ifs <;> omega
  · rw [classesOfSize_sum, classesOfSize_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    have hb : colorClassSize (fun v => c v) i ≤ 2 := hs i
    split_ifs <;> omega

omit [Fintype V] in
private theorem one_pair {H : SimpleGraph V} {x y : V} (h : H.Adj x y) :
    HasMatchingOfSize H 1 := by
  let e (p : Fin 1 × Bool) := cond p.2 y x
  have inj : Function.Injective e := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    apply Prod.ext (Subsingleton.elim _ _)
    cases b <;> cases c <;> simp_all [e, h.ne, h.ne.symm]
  exact ⟨⟨e, inj⟩, fun _ => h⟩

omit [Fintype V] in
private theorem two_pairs {H : SimpleGraph V} {x y u v : V}
    (hxy : H.Adj x y) (huv : H.Adj u v)
    (hux : u ≠ x) (huy : u ≠ y) (hvx : v ≠ x) (hvy : v ≠ y) :
    HasMatchingOfSize H 2 := by
  let e (p : Fin 2 × Bool) := if p.1 = 0 then cond p.2 y x else cond p.2 v u
  have inj : Function.Injective e := by
    rintro ⟨i,b⟩ ⟨j,c⟩ he
    have hi : i = 0 ∨ i = 1 := by omega
    have hj : j = 0 ∨ j = 1 := by omega
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> cases b <;> cases c <;>
      simp [e] at * <;> grind [hxy.ne, huv.ne]
  refine ⟨⟨e, inj⟩, ?_⟩
  intro i
  by_cases hi : i = 0
  · simpa [e, hi] using hxy
  · simpa [e, hi] using huv

/-- Every nonconformable graph in the degree range of the conjecture has
deficiency at most three less than its maximum degree. -/
theorem small_deficiency_of_not_conformable (G : SimpleGraph V) [DecidableRel G.Adj]
    {D : ℕ} (hmax : G.maxDegree = D) (hD : 3 ≤ D)
    (hn : Fintype.card V ≤ 2 * D - 1) (hbad : ¬ Conformable G D) :
    deficiency G D ≤ D - 3 := by
  classical
  by_contra! hdef
  cases isEmpty_or_nonempty V with
  | inl h =>
    have := G.maxDegree_of_subsingleton
    omega
  | inr h =>
    have horder := G.maxDegree_lt_card_verts
    rw [hmax] at horder
    have hd (v : V) : G.degree v ≤ D := hmax ▸ G.degree_le_maxDegree v
    have badcount (c : G.Coloring (Fin (D+1))) :
        deficiency G D + 2 ≤ oppositeParityCount (fun v => c v) := by
      have h := oppositeParityCount_mod_two G hd (fun v => c v)
      have h' : ¬ oppositeParityCount (fun v => c v) ≤ deficiency G D :=
        fun hc => hbad ⟨c, hc⟩
      omega
    obtain ⟨c, hp, hs, hz, hsmall⟩ := pairSingletonColoring G (k := D+1)
      (by omega) (fun v => by have := hd v; omega) (by omega)
    have hc := badcount c
    rw [parity_count_pairs c hsmall, hp, hs, hz] at hc
    by_cases even : Fintype.card V % 2 = 0
    · simp [even] at hc
      have hupper : Fintype.card V ≤ D + 2 := by omega
      obtain ⟨x, hlow⟩ : ∃ x, G.degree x < D := by
        by_contra! hh
        have : deficiency G D = 0 := by simp [deficiency, Nat.sub_eq_zero_of_le (hh _)]
        omega
      have hpos : 0 < Gᶜ.degree x := by rw [G.degree_compl]; omega
      obtain ⟨y,hxy⟩ := (Gᶜ.degree_pos_iff_exists_adj x).mp hpos
      obtain ⟨c₁, _, hs₁, _, hb₁⟩ := coloringOfIndependentPairs G (k := D+1)
        (one_pair hxy) (by omega)
      have h₁ := badcount c₁
      simp [parity_count_pairs c₁ hb₁, even, hs₁] at h₁
      have hn' : Fintype.card V = D + 2 := by omega
      have clique (u v : V) (hu : u ≠ x) (hu' : u ≠ y) (hv : v ≠ x) (hv' : v ≠ y)
          (huv : u ≠ v) : G.Adj u v := by
        by_contra ha
        have hm := two_pairs hxy ((G.compl_adj u v).mpr ⟨huv,ha⟩) hu hu' hv hv'
        obtain ⟨c₂, _, hs₂, _, hb₂⟩ :=
          coloringOfIndependentPairs G (k := D+1) hm (by omega)
        have h₂ := badcount c₂
        simp [parity_count_pairs c₂ hb₂, even, hs₂] at h₂
        omega
      have nonadj := (G.compl_adj x y).mp hxy |>.2
      have disj : Disjoint (G.neighborFinset x) (G.neighborFinset y) := by
        apply disjoint_left.mpr
        intro z hzx hzy
        have hxz := (G.mem_neighborFinset x z).mp hzx
        have hyz := (G.mem_neighborFinset y z).mp hzy
        have all : G.neighborFinset z = univ.erase z := by
          ext w
          simp only [SimpleGraph.mem_neighborFinset, mem_erase, mem_univ, and_true]
          constructor
          · exact fun hz => hz.ne.symm
          · intro hw
            by_cases hx : w = x
            · exact hx ▸ hxz.symm
            by_cases hy : w = y
            · exact hy ▸ hyz.symm
            exact clique z w hxz.ne.symm hyz.ne.symm hx hy hw.symm
        have hcard := congrArg Finset.card all
        rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ _),
          card_univ] at hcard
        have := hd z
        omega
      have sub : G.neighborFinset x ∪ G.neighborFinset y ⊆ (univ.erase x).erase y := by
        intro w hw
        rcases mem_union.mp hw with hx | hy
        · have ha := (G.mem_neighborFinset x w).mp hx
          simp only [mem_erase, mem_univ, and_true]
          exact ⟨fun h => nonadj (h ▸ ha), ha.ne.symm⟩
        · have ha := (G.mem_neighborFinset y w).mp hy
          simp only [mem_erase, mem_univ, and_true]
          exact ⟨ha.ne.symm, fun h => nonadj (h ▸ ha.symm)⟩
      have sumdeg := card_le_card sub
      rw [card_union_of_disjoint disj, G.card_neighborFinset_eq_degree,
        G.card_neighborFinset_eq_degree, card_erase_of_mem (by simp [hxy.ne.symm]),
        card_erase_of_mem (mem_univ _), card_univ] at sumdeg
      have sumdef : (D - G.degree x) + (D - G.degree y) ≤ deficiency G D := by
        rw [← sum_pair (f := fun z => D - G.degree z) hxy.ne]
        apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
        exact fun _ _ _ => Nat.zero_le _
      omega
    · simp [even] at hc
      omega

end Conformability
