import Conformability.Exchange

namespace Conformability
open Finset SimpleGraph
open scoped Classical
open private changed_sum from Conformability.LargeClasses

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev classF (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) :=
  univ.filter (fun v => c v = i)

private abbrev sz (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) := (classF c i).card

/-- Only the destination can gain vertices in a transfer. If it is even,
protect one of its support witnesses. A gap of more than two augmented
vertices prevents three individually transferable source vertices. -/
theorem nonneighbors_in_smaller_class {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {i j : Fin (D+1)} (ij : i ≠ j)
    (gap : colorClassSize (fun v => c v) j + evenClassIndicator (colorClassSize (fun v => c v) j)
      + 2 < colorClassSize (fun v => c v) i + evenClassIndicator (colorClassSize (fun v => c v) i)) :
    (univ.filter (fun v => c v = i ∧ ∀ w, c w = j → ¬ G.Adj v w)).card ≤ 2 := by
  classical
  let B := univ.filter (fun v => c v = i ∧ ∀ w, c w = j → ¬ G.Adj v w)
  change B.card ≤ 2
  change sz c j + evenClassIndicator (sz c j) + 2 < sz c i + evenClassIndicator (sz c i) at gap
  by_contra! hbig
  have pick : ∃ A ⊆ B, A.card = 2 ∧
      (sz c j % 2 = 0 → ∃ y ∈ Y, c y ≠ j ∧ y ∉ A) := by
    by_cases hj : sz c j % 2 = 0
    · obtain ⟨y,hy,hyj⟩ := hc.1.2 j hj
      have lb : 2 ≤ (B.erase y).card := by
        by_cases yb : y ∈ B
        · rw [card_erase_of_mem yb]
          omega
        · simpa [erase_eq_of_notMem yb] using (show 2 ≤ B.card by omega)
      obtain ⟨A,hA,h₂⟩ := exists_subset_card_eq lb
      exact ⟨A,hA.trans (erase_subset _ _),h₂,fun _ => ⟨y,hy,hyj,
        fun ya => (mem_erase.mp (hA ya)).1 rfl⟩⟩
    · obtain ⟨A,hA,h₂⟩ := exists_subset_card_eq (show 2 ≤ B.card by omega)
      exact ⟨A,hA,h₂,fun h => False.elim (hj h)⟩
  obtain ⟨A,hA,h₂,witness⟩ := pick
  have old (v) (hv : v ∈ A) := (mem_filter.mp (hA hv)).2
  have src : A ⊆ classF c i := fun v hv => mem_filter.mpr ⟨mem_univ _,(old v hv).1⟩
  have disj : Disjoint A (classF c j) := by
    apply Finset.disjoint_left.mpr
    intro v hv h
    exact ij ((old v hv).1.symm.trans (mem_filter.mp h).2)
  let c' : G.Coloring (Fin (D+1)) := Coloring.mk (fun v => if v ∈ A then j else c v) (by
    intro x y hxy
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A <;> simp only [hx,hy,↓reduceIte]
    · exact False.elim (c.valid hxy ((old x hx).1.trans (old y hy).1.symm))
    · exact fun eq => (old x hx).2 y eq.symm hxy
    · exact fun eq => (old y hy).2 x eq hxy.symm
    · exact c.valid hxy)
  have val (v : V) : c' v = if v ∈ A then j else c v := rfl
  have src' : classF c' i = classF c i \ A := by
    ext v
    by_cases hv : v ∈ A <;> simp [classF,val,hv,ij.symm]
  have dst' : classF c' j = A ∪ classF c j := by
    ext v
    by_cases hv : v ∈ A <;> simp [classF,val,hv]
  have si : sz c' i + 2 = sz c i := by
    change (classF c' i).card + 2 = _
    rw [src',← h₂,card_sdiff_add_card_eq_card src]
  have sj : sz c' j = sz c j + 2 := by
    change (classF c' j).card = _
    rw [dst',card_union_of_disjoint disj,h₂,add_comm]
  have rest (l) (li : l ≠ i) (lj : l ≠ j) : sz c' l = sz c l := by
    apply congrArg Finset.card
    ext v
    by_cases av : v ∈ A
    · simp [classF,val,av,(old v av).1,li.symm,lj.symm]
    · simp [classF,val,av]
  have mods (l) : sz c' l % 2 = sz c l % 2 := by
    by_cases li : l = i
    · subst l; omega
    by_cases lj : l = j
    · subst l; omega
    rw [rest l li lj]
  have levels (l) : evenClassIndicator (sz c' l) = evenClassIndicator (sz c l) := by
    simp only [evenClassIndicator,mods]
  have sat : SaturatedSupported Y c' := by
    refine ⟨?_,?_⟩
    · simpa only [levels] using hc.1.1
    · intro l hel
      have oldEven : sz c l % 2 = 0 := (mods l).symm.trans hel
      by_cases lj : l = j
      · subst l
        obtain ⟨y,hy,yn,ya⟩ := witness oldEven
        exact ⟨y,hy,by simpa [val,ya] using yn⟩
      obtain ⟨y,hy,yn⟩ := hc.1.2 l oldEven
      refine ⟨y,hy,?_⟩
      rw [val]
      split_ifs
      · exact Ne.symm lj
      · exact yn
  obtain ⟨least,_⟩ := hc.2 c' sat
  have pot := changed_sum ij (sz c) (sz c') (fun n => (n + evenClassIndicator n)^2) rest
  change augmentedPotential c' + _ + _ = augmentedPotential c + _ + _ at pot
  rw [levels i,levels j] at pot
  have de : sz c' i + evenClassIndicator (sz c i) + 2 = sz c i + evenClassIndicator (sz c i) := by omega
  have inc : sz c' j + evenClassIndicator (sz c j) = sz c j + evenClassIndicator (sz c j) + 2 := by omega
  rw [← de,inc] at pot
  rw [← de] at gap
  nlinarith
end Conformability
