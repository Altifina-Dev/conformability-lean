import Conformability.LargeClasses

/-! The singleton exchange for the odd core in Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev cls (c : V → Fin (D+1)) (l : Fin (D+1)) := univ.filter (fun v => c v = l)
private abbrev sz (c : V → Fin (D+1)) (l : Fin (D+1)) := (cls c l).card

/-- In the order and deficiency range of Lemma 5.2, a permutation of the vertices of an
extremal coloring makes an odd class disjoint from the support. All class sizes survive. -/
theorem odd_class_off_support (Y : Finset V) (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (deg : ∀ v, G.degree v ≤ D)
    (yd : ∀ v ∈ Y, G.degree v < D)
    (room : D+1+deficiency G D ≤ Fintype.card V) (order : Fintype.card V+1 ≤ 2*D) :
    ∃ c' : G.Coloring (Fin (D+1)), ExtremalSaturated Y c' ∧
      (∀ l, colorClassSize (fun v => c' v) l = colorClassSize (fun v => c v) l) ∧
      ∃ l, colorClassSize (fun v => c' v) l % 2 = 1 ∧ ∀ y ∈ Y, c' y ≠ l := by
  classical
  by_cases found : ∃ l, sz c l % 2 = 1 ∧ ∀ y ∈ Y, c y ≠ l
  · exact ⟨c,hc,fun _ => rfl,found⟩
  have hit (l) (hl : sz c l % 2 = 1) : ∃ y ∈ Y, c y = l := by
    by_contra! h
    exact found ⟨l,hl,h⟩
  have ybound : Y.card ≤ deficiency G D := calc
    _ = ∑ _v ∈ Y, 1 := by simp
    _ ≤ ∑ v ∈ Y, (D - G.degree v) := sum_le_sum (fun v hv => by have := yd v hv; omega)
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (subset_univ Y) (fun _ _ _ => Nat.zero_le _)
  have positive (l) : 0 < sz c l := (extremal_class_sizes Y c hc room l).1
  have singleton : ∃ i, sz c i = 1 := by
    by_contra! h
    have ss : (∑ _l : Fin (D+1), 2) ≤ ∑ l, sz c l :=
      sum_le_sum (fun l _ => by have := positive l; have := h l; omega)
    rw [show (∑ l, sz c l) = Fintype.card V from sum_colorClassSize c] at ss
    simp at ss
    omega
  obtain ⟨i,hi⟩ := singleton
  obtain ⟨u,hu⟩ := card_eq_one.mp hi
  have only (v : V) : c v = i ↔ v = u := by
    have h : v ∈ cls c i ↔ c v = i := by simp [cls]
    rw [← h,hu,mem_singleton]
  have ui := (only u).mpr rfl
  have uY : u ∈ Y := by
    obtain ⟨y,hy,hy'⟩ := hit i (by simp [hi])
    exact ((only y).mp hy') ▸ hy
  let N := G.neighborFinset u
  let count (A : Finset V) (l : Fin (D+1)) := (A.filter (fun z => c z = l)).card
  have total (A : Finset V) : ∑ l, count A l = A.card := by
    simpa [count] using sum_card_fiberwise_eq_card_filter A univ (fun v => c v)
  have evenClass : ∃ j, sz c j % 2 = 0 ∧ count Y j + count N j ≤ 1 := by
    by_contra! h
    have row (l) : 1 + evenClassIndicator (sz c l) ≤ count Y l + count N l := by
      by_cases even : sz c l % 2 = 0
      · have hh := h l even
        simp [evenClassIndicator,even]
        omega
      have odd : sz c l % 2 = 1 := by omega
      obtain ⟨y,hy,cy⟩ := hit l odd
      have pos : 0 < count Y l := card_pos.mpr ⟨y,mem_filter.mpr ⟨hy,cy⟩⟩
      simp [evenClassIndicator,odd]
      omega
    have ss := sum_le_sum (s := univ) (fun l _ => row l)
    rw [sum_add_distrib,sum_add_distrib,total,total,hc.1.1] at ss
    have ncard : N.card = G.degree u := G.card_neighborFinset_eq_degree u
    have := deg u
    simp at ss
    omega
  obtain ⟨j,hj,low⟩ := evenClass
  have ij : i ≠ j := by rintro rfl; omega
  have pair : 2 ≤ sz c j := by have := positive j; omega
  have select : ∃ w, c w = j ∧ w ∉ Y ∧ ∀ z, G.Adj u z → c z = j → z = w := by
    by_cases nonempty : (N.filter (fun z => c z = j)).Nonempty
    · obtain ⟨w,hw⟩ := nonempty
      have nz : 0 < count N j := card_pos.mpr ⟨w,hw⟩
      have single : (N.filter (fun z => c z = j)) = {w} := by
        obtain ⟨v,hv⟩ := card_eq_one.mp (by change count N j = 1; omega)
        simpa [show w = v from mem_singleton.mp (hv ▸ hw)] using hv
      have cw := (mem_filter.mp hw).2
      refine ⟨w,cw,?_,?_⟩
      · intro wy
        have yc : 0 < count Y j := card_pos.mpr ⟨w,mem_filter.mpr ⟨wy,cw⟩⟩
        omega
      · intro z hz cz
        exact mem_singleton.mp (single ▸ mem_filter.mpr ⟨(G.mem_neighborFinset u z).mpr hz,cz⟩)
    · have choice : ∃ w, c w = j ∧ w ∉ Y := by
        by_contra! bad
        have sub : cls c j ⊆ Y.filter (fun z => c z = j) := by
          intro z hz
          have cz := (mem_filter.mp hz).2
          exact mem_filter.mpr ⟨bad z cz,cz⟩
        have k : sz c j ≤ count Y j := card_le_card sub
        omega
      obtain ⟨w,cw,wy⟩ := choice
      exact ⟨w,cw,wy,fun z a cz => False.elim (nonempty
        ⟨z,mem_filter.mpr ⟨(G.mem_neighborFinset u z).mpr a,cz⟩⟩)⟩
  obtain ⟨w,cw,wy,unique⟩ := select
  have uw : u ≠ w := fun eq => wy (eq ▸ uY)
  let p := Equiv.swap u w
  let val (x : V) := c (p x)
  have vu : val u = j := by simpa [val,p] using cw
  have vw : val w = i := by simpa [val,p] using ui
  have oth (x : V) (xu : x ≠ u) (xw : x ≠ w) : val x = c x := by
    simp [val,p,Equiv.swap_apply_of_ne_of_ne xu xw]
  have first (z : V) (hz : G.Adj u z) : val u ≠ val z := by
    rw [vu]
    by_cases zw : z = w
    · rw [zw,vw]
      exact ij.symm
    have zu : z ≠ u := hz.ne.symm
    rw [oth z zu zw]
    exact fun eq => zw (unique z hz eq.symm)
  have second (z : V) (hz : G.Adj w z) : val w ≠ val z := by
    intro eq
    have hp : p z = u := (only _).mp ((eq.symm.trans vw) : c (p z) = i)
    have pw : p w = u := Equiv.swap_apply_right u w
    exact hz.ne (p.injective (pw.trans hp.symm))
  let c' : G.Coloring (Fin (D+1)) := SimpleGraph.Coloring.mk val (by
    intro a b ab
    by_cases au : a = u
    · subst a; exact first b ab
    by_cases aw : a = w
    · subst a; exact second b ab
    by_cases bu : b = u
    · subst b; exact (first a ab.symm).symm
    by_cases bw : b = w
    · subst b; exact (second a ab.symm).symm
    simpa only [oth a au aw,oth b bu bw] using c.valid ab)
  have same (l) : sz c' l = sz c l := by
    simp only [sz,cls,card_filter]
    exact Equiv.sum_comp p (fun v => if c v = l then 1 else 0)
  have otherOdd : ∃ k, k ≠ i ∧ sz c k % 2 = 1 := by
    by_contra! h
    have tally : ∑ l : Fin (D+1), (if l = i then 0 else 1) ≤
        ∑ l, evenClassIndicator (sz c l) := by
      apply sum_le_sum
      intro l _
      by_cases li : l = i
      · simp [li]
      have parity := h l li
      simp [li,evenClassIndicator,show sz c l % 2 = 0 by omega]
    rw [hc.1.1] at tally
    simp [sum_ite] at tally
    have erase : (univ.filter (fun x : Fin (D+1) => ¬ x = i)) = univ.erase i := by
      ext x
      simp
    rw [erase,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin] at tally
    omega
  obtain ⟨k,ki,ko⟩ := otherOdd
  obtain ⟨y,hy,cy⟩ := hit k ko
  have yu : y ≠ u := fun eq => ki (cy.symm.trans (eq ▸ ui))
  have cy' : c' y = k := (oth y yu (fun eq => wy (eq ▸ hy))).trans cy
  have sat : SaturatedSupported Y c' := by
    refine ⟨?_,?_⟩
    · change ∑ l, evenClassIndicator (sz c' l) = _
      simpa only [same] using hc.1.1
    · intro l hl
      exact ⟨y,hy,fun eq => by
        have lk : l = k := eq.symm.trans cy'
        rw [lk] at hl
        change sz c' k % 2 = 0 at hl
        rw [same] at hl
        omega⟩
  have potential : augmentedPotential c' = augmentedPotential c :=
    sum_congr rfl fun l _ => congrArg (fun n => (n + evenClassIndicator n)^2) (same l)
  have empties : emptyClassCount c' = emptyClassCount c :=
    sum_congr rfl fun l _ => congrArg (fun n => if n = 0 then 1 else 0) (same l)
  refine ⟨c',⟨sat,fun c'' hs => by simpa only [potential,empties] using hc.2 c'' hs⟩,same,
    i,by change sz c' i % 2 = 1; rw [same,hi],?_⟩
  intro z hz eq
  have hp := (only (p z)).mp eq
  have zw := p.injective (hp.trans (Equiv.swap_apply_right u w).symm)
  exact wy (zw ▸ hz)

end Conformability
