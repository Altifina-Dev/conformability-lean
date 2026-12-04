import Conformability.SeparatorSwap
import Conformability.RepresentativeIncidences

namespace Conformability
open Finset SimpleGraph
open scoped Classical
open private changed_sum from Conformability.LargeClasses

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev classF (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) :=
  univ.filter (fun v => c v = i)

private abbrev sz (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) := (classF c i).card

/-- An odd destination class needs no additional support witness. Thus at most one
source vertex can have no neighbor in it once the augmented-size gap exceeds two. -/
theorem nonneighbors_in_smaller_odd_class {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {i j : Fin (D+1)} (ij : i ≠ j)
    (oddj : colorClassSize (fun v => c v) j % 2 = 1)
    (gap : colorClassSize (fun v => c v) j + evenClassIndicator (colorClassSize (fun v => c v) j)
      + 2 < colorClassSize (fun v => c v) i + evenClassIndicator (colorClassSize (fun v => c v) i)) :
    (univ.filter (fun v => c v = i ∧ ∀ w, c w = j → ¬ G.Adj v w)).card ≤ 1 := by
  classical
  let B := univ.filter (fun v => c v = i ∧ ∀ w, c w = j → ¬ G.Adj v w)
  change B.card ≤ 1
  change sz c j + evenClassIndicator (sz c j) + 2 < sz c i + evenClassIndicator (sz c i) at gap
  by_contra! hbig
  obtain ⟨A,hA,h₂⟩ := exists_subset_card_eq (show 2 ≤ B.card by omega)
  change sz c j % 2 = 1 at oddj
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
        omega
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

/-- Swapping a singleton with a vertex that it can replace preserves the
extremal coloring. The two fixed support witnesses suffice, even when
one of their original classes participates in the swap. -/
theorem promote_to_singleton {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    {u x : V} (ux : u ≠ x) (uf : u ∉ F) (xf : x ∉ F)
    (single : sz c (c x) = 1)
    (place : ∀ w, c w = c u → w ≠ u → ¬ G.Adj x w) :
    ∃ c' : G.Coloring (Fin (D+1)), ExtremalSaturated Y c' ∧
      (∀ w, c' w = c (Equiv.swap u x w)) ∧ (∀ l, sz c' l = sz c l) := by
  classical
  have fiber : classF c (c x) = {x} := by
    obtain ⟨v,hv⟩ := card_eq_one.mp single
    have mem : x ∈ classF c (c x) := by simp
    rw [hv,mem_singleton] at mem
    simpa [mem] using hv
  have only (w : V) (eq : c w = c x) : w=x := by
    have hw : w ∈ classF c (c x) := mem_filter.mpr ⟨mem_univ _,eq⟩
    rwa [fiber,mem_singleton] at hw
  let e := Equiv.swap u x
  let val (w : V) := c (e w)
  have vu : val u = c x := by simp [val,e]
  have vx : val x = c u := by simp [val,e]
  have old (w : V) (wu : w ≠ u) (wx : w ≠ x) : val w = c w :=
    congrArg c (Equiv.swap_apply_of_ne_of_ne wu wx)
  have cu : c u ≠ c x := fun eq => ux (only u eq)
  have rowU (w : V) (h : G.Adj u w) : c x ≠ val w := by
    have wu := h.ne.symm
    by_cases wx : w=x
    · simpa [wx,vx] using cu.symm
    rw [old w wu wx]
    exact fun eq => wx (only _ eq.symm)
  have rowX (w : V) (h : G.Adj x w) : c u ≠ val w := by
    by_cases wu : w=u
    · simpa [wu,vu] using cu
    rw [old w wu h.ne.symm]
    exact fun eq => place _ eq.symm wu h
  let c' : G.Coloring (Fin (D+1)) := Coloring.mk val (by
    intro w z wz
    by_cases wu : w=u
    · simpa [wu,vu] using rowU z (wu ▸ wz)
    by_cases wx : w=x
    · simpa [wx,vx] using rowX z (wx ▸ wz)
    by_cases zu : z=u
    · simpa [zu,vu] using (rowU w (zu ▸ wz.symm)).symm
    by_cases zx : z=x
    · simpa [zx,vx] using (rowX w (zx ▸ wz.symm)).symm
    simpa [old w wu wx,old z zu zx] using c.valid wz)
  have sizes (l) : sz c' l = sz c l := by
    have eq : classF c' l = (classF c l).map e.symm.toEmbedding := by
      ext w
      simp only [classF,mem_filter,mem_univ,true_and,mem_map,Equiv.coe_toEmbedding]
      change c (e w)=l ↔ _
      exact ⟨fun h => ⟨e w,h,e.symm_apply_apply _⟩,
        fun ⟨z,h,hz⟩ => by rw [←hz,e.apply_symm_apply];exact h⟩
    exact (congrArg Finset.card eq).trans (card_map _)
  have sat : SaturatedSupported Y c' := by
    refine ⟨?_,?_⟩
    · simpa only [sizes] using hc.1.1
    · intro l even
      obtain ⟨y,hy,yn⟩ := support l (by rwa [← sizes l])
      exact ⟨y,sub hy,by
        change val y ≠ l
        rw [old y (fun eq => uf (eq ▸ hy)) (fun eq => xf (eq ▸ hy))]
        exact yn⟩
  have pot : augmentedPotential c' = augmentedPotential c := by simp only [augmentedPotential,sizes]
  have emp : emptyClassCount c' = emptyClassCount c := by simp only [emptyClassCount,sizes]
  refine ⟨c',⟨sat,?_⟩,fun _ => rfl,sizes⟩
  intro alt legal
  rw [pot,emp]
  exact hc.2 alt legal
/-- A singleton sees all but at most one vertex of a class of size at
least five. The destination remains odd when two vertices move there. -/
theorem singleton_source_neighbors {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (u : V) {i : Fin (D+1)} (large : 5 ≤ sz c i)
    (single : sz c (c u)=1) :
    sz c i ≤ (classNeighbors c u i).card+1 := by
  classical
  have diff : i ≠ c u := by intro eq;rw [eq] at large;omega
  have odd : colorClassSize (fun v => c v) (c u) % 2 = 1 := by
    change sz c (c u) % 2 = 1
    rw [single]
  have gap : sz c (c u) + evenClassIndicator (sz c (c u)) + 2 <
      sz c i + evenClassIndicator (sz c i) := by
    rw [single];unfold evenClassIndicator;omega
  have non := nonneighbors_in_smaller_odd_class c hc diff odd gap
  obtain ⟨z,hz⟩ := card_eq_one.mp single
  have only (w : V) (eq : c w = c u) : w=u := by
    have hu : u ∈ classF c (c u) := by simp
    have hw : w ∈ classF c (c u) := mem_filter.mpr ⟨mem_univ _,eq⟩
    rw [hz,mem_singleton] at hw hu
    exact hw.trans hu.symm
  have sub : classF c i \ G.neighborFinset u ⊆
      univ.filter (fun v => c v=i ∧ ∀ w, c w = c u → ¬G.Adj v w) := by
    intro v hv
    obtain ⟨vi,na⟩ := mem_sdiff.mp hv
    refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp vi).2,?_⟩
    intro w cw edge
    obtain rfl := only w cw
    exact na ((G.mem_neighborFinset _ _).mpr edge.symm)
  have miss := (card_le_card sub).trans non
  have eq : classF c i ∩ G.neighborFinset u = classNeighbors c u i := by
    ext v
    simp [classF,classNeighbors,and_comm]
  have tot := card_inter_add_card_sdiff (classF c i) (G.neighborFinset u)
  rw [eq] at tot
  change (classF c i).card ≤ _
  omega

/-- Promoting an unfixed vertex to a free singleton forces the same
source-neighbor lower bound in the original graph and coloring. -/
theorem promoted_source_neighbors {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    {i : Fin (D+1)} (large : 5 ≤ sz c i) {u x : V}
    (ux : u ≠ x) (uf : u ∉ F) (xf : x ∉ F) (ui : c u ≠ i) (xi : c x ≠ i)
    (single : sz c (c x) = 1)
    (place : ∀ w, c w = c u → w ≠ u → ¬ G.Adj x w) :
    sz c i ≤ (classNeighbors c u i).card+1 := by
  classical
  obtain ⟨c',ext,val,sizes⟩ := promote_to_singleton c hc sub support ux uf xf single place
  have xcol : c' u=c x := by simp [val]
  have xsingle : sz c' (c' u)=1 := by rw [xcol,sizes,single]
  have b := singleton_source_neighbors c' ext u ((sizes i).symm ▸ large) xsingle
  have eq : classNeighbors c' u i = classNeighbors c u i := by
    apply Finset.ext
    intro v
    by_cases vu : v=u
    · simp [classNeighbors,vu,val,ui,xi]
    by_cases vx : v=x
    · simp [classNeighbors,vx,val,ui,xi]
    simp [classNeighbors,val,Equiv.swap_apply_of_ne_of_ne vu vx]
  rwa [sizes,eq] at b


end Conformability
