import Conformability.Exchange

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private changed_sum from Conformability.LargeClasses

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev cls (c : V → Fin (D+1)) (l : Fin (D+1)) := univ.filter (fun v => c v = l)
private abbrev sz (c : V → Fin (D+1)) (l : Fin (D+1)) := (cls c l).card
private abbrev aug (c : V → Fin (D+1)) (l : Fin (D+1)) := sz c l + evenClassIndicator (sz c l)

/-- At most two witnesses suffice to retain support under any recoloring
that keeps all parities and the colors of the witnesses. -/
theorem exists_two_support_witnesses {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : SaturatedSupported Y c) :
    ∃ F ⊆ Y, F.card ≤ 2 ∧ ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l := by
  classical
  by_cases e : ∃ l, sz c l % 2 = 0
  · obtain ⟨l,hl⟩ := e
    obtain ⟨x,hx,_⟩ := hc.2 l hl
    by_cases ex : sz c (c x) % 2 = 0
    · obtain ⟨y,hy,yx⟩ := hc.2 (c x) ex
      refine ⟨{x,y},insert_subset hx (singleton_subset_iff.mpr hy),?_,?_⟩
      · exact (card_insert_le x {y}).trans (by simp)
      · intro m _
        by_cases xm : c x = m
        · exact ⟨y,by simp, xm ▸ yx⟩
        · exact ⟨x,by simp,xm⟩
    · refine ⟨{x},singleton_subset_iff.mpr hx,by simp,?_⟩
      intro m hm
      exact ⟨x,by simp,fun eq => ex (eq ▸ hm)⟩
  · exact ⟨∅,empty_subset _,by simp,fun l h => False.elim (e ⟨l,h⟩)⟩

private theorem forbidden_recolor {Y F : Finset V} (c c' : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    (fixed : ∀ y ∈ F, c' y = c y) {i j : Fin (D+1)} (ij : i ≠ j)
    (gap : aug c j + 2 < aug c i)
    (si : sz c' i + 2 = sz c i) (sj : sz c' j = sz c j + 2)
    (rest : ∀ l, l ≠ i → l ≠ j → sz c' l = sz c l) : False := by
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
      obtain ⟨y,hy,hn⟩ := support l ((mods l).symm.trans hel)
      exact ⟨y,sub hy,by rwa [fixed y hy]⟩
  have least := (hc.2 c' sat).1
  have pot := changed_sum ij (sz c) (sz c') (fun n => (n + evenClassIndicator n)^2) rest
  change augmentedPotential c' + _ + _ = augmentedPotential c + _ + _ at pot
  rw [levels i,levels j] at pot
  have de : sz c' i + evenClassIndicator (sz c i) + 2 = aug c i := by dsimp [aug]; omega
  have inc : sz c' j + evenClassIndicator (sz c j) = aug c j + 2 := by dsimp [aug]; omega
  change _ + (aug c i)^2 + (aug c j)^2 = _ + _ + _ at pot
  rw [← de,inc] at pot
  rw [← de] at gap
  nlinarith

/-- Two distinct component representatives cannot move to the same small
class when each can be replaced in its old class by a distinct movable
member of the large class. The old representative colors may coincide. -/
theorem no_double_representative_exchange {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    {i j : Fin (D+1)} (ij : i ≠ j) (gap : aug c j + 2 < aug c i)
    {u v x y : V} (uv : u ≠ v) (xy : x ≠ y) (cx : c x = i) (cy : c y = i)
    (ui : c u ≠ i) (vi : c v ≠ i) (uj : c u ≠ j) (vj : c v ≠ j)
    (uf : u ∉ F) (vf : v ∉ F) (xf : x ∉ F) (yf : y ∉ F)
    (ind : ¬ G.Adj u v) (ujoin : ∀ w, c w = j → ¬ G.Adj u w)
    (vjoin : ∀ w, c w = j → ¬ G.Adj v w)
    (xrep : ∀ w, c w = c u → w ≠ u → ¬ G.Adj x w)
    (yrep : ∀ w, c w = c v → w ≠ v → ¬ G.Adj y w) : False := by
  classical
  have xu : x ≠ u := fun h => ui (h ▸ cx)
  have xv : x ≠ v := fun h => vi (h ▸ cx)
  have yu : y ≠ u := fun h => ui (h ▸ cy)
  have yv : y ≠ v := fun h => vi (h ▸ cy)
  let A : Finset V := {x,y}
  let source (w : V) := if w ∈ A then j else c w
  let p := (Equiv.swap u x).trans (Equiv.swap v y)
  let val (w : V) := source (p w)
  have vu : val u = j := by simp [val,source,p,A,Equiv.swap_apply_of_ne_of_ne xv xy]
  have vv : val v = j := by simp [val,source,p,A,Equiv.swap_apply_of_ne_of_ne uv.symm xv.symm]
  have vx : val x = c u := by simp [val,source,p,A,Equiv.swap_apply_of_ne_of_ne uv yu.symm,xu.symm,yu.symm]
  have vy : val y = c v := by simp [val,source,p,A,Equiv.swap_apply_of_ne_of_ne yu xy.symm,xv.symm,yv.symm]
  have oth (w : V) (wu : w ≠ u) (wv : w ≠ v) (wx : w ≠ x) (wy : w ≠ y) : val w = c w := by
    simp [val,source,p,A,Equiv.swap_apply_of_ne_of_ne wu wx,Equiv.swap_apply_of_ne_of_ne wv wy,wx,wy]
  have naxy : ¬ G.Adj x y := fun h => c.valid h (cx.trans cy.symm)
  have rowU (w : V) (h : G.Adj u w) : j ≠ val w := by
    by_cases a : w = u
    · exact False.elim (h.ne a.symm)
    by_cases b : w = v
    · exact False.elim (ind (b ▸ h))
    by_cases d : w = x
    · simpa [d,vx] using (Ne.symm uj)
    by_cases e : w = y
    · simpa [e,vy] using (Ne.symm vj)
    rw [oth w a b d e]
    exact fun eq => ujoin w eq.symm h
  have rowV (w : V) (h : G.Adj v w) : j ≠ val w := by
    by_cases a : w = u
    · exact False.elim (ind (a ▸ h.symm))
    by_cases b : w = v
    · exact False.elim (h.ne b.symm)
    by_cases d : w = x
    · simpa [d,vx] using (Ne.symm uj)
    by_cases e : w = y
    · simpa [e,vy] using (Ne.symm vj)
    rw [oth w a b d e]
    exact fun eq => vjoin w eq.symm h
  have rowX (w : V) (h : G.Adj x w) : c u ≠ val w := by
    by_cases a : w = u
    · simpa [a,vu] using uj
    by_cases b : w = v
    · simpa [b,vv] using uj
    by_cases d : w = x
    · exact False.elim (h.ne d.symm)
    by_cases e : w = y
    · exact False.elim (naxy (e ▸ h))
    rw [oth w a b d e]
    exact fun eq => xrep w eq.symm a h
  have rowY (w : V) (h : G.Adj y w) : c v ≠ val w := by
    by_cases a : w = u
    · simpa [a,vu] using vj
    by_cases b : w = v
    · simpa [b,vv] using vj
    by_cases d : w = x
    · exact False.elim (naxy (d ▸ h.symm))
    by_cases e : w = y
    · exact False.elim (h.ne e.symm)
    rw [oth w a b d e]
    exact fun eq => yrep w eq.symm b h
  let c' : G.Coloring (Fin (D+1)) := Coloring.mk val (by
    intro w z wz
    by_cases a : w = u
    · simpa [a,vu] using rowU z (a ▸ wz)
    by_cases b : w = v
    · simpa [b,vv] using rowV z (b ▸ wz)
    by_cases d : w = x
    · simpa [d,vx] using rowX z (d ▸ wz)
    by_cases e : w = y
    · simpa [e,vy] using rowY z (e ▸ wz)
    by_cases aa : z = u
    · simpa [aa,vu] using (rowU w (aa ▸ wz.symm)).symm
    by_cases bb : z = v
    · simpa [bb,vv] using (rowV w (bb ▸ wz.symm)).symm
    by_cases dd : z = x
    · simpa [dd,vx] using (rowX w (dd ▸ wz.symm)).symm
    by_cases ee : z = y
    · simpa [ee,vy] using (rowY w (ee ▸ wz.symm)).symm
    simpa [oth w a b d e,oth z aa bb dd ee] using c.valid wz)
  have sizes (l) : sz c' l = sz source l := by
    have cl : (cls c' l) = (cls source l).map p.symm.toEmbedding := by
      ext w
      simp only [cls,mem_filter,mem_univ,true_and,mem_map,Equiv.coe_toEmbedding]
      change source (p w) = l ↔ _
      exact ⟨fun h => ⟨p w,h,p.symm_apply_apply w⟩,fun ⟨r,hr,he⟩ => by rw [← he,p.apply_symm_apply]; exact hr⟩
    exact (congrArg Finset.card cl).trans (card_map _)
  have ain (w : V) (hw : w ∈ A) : c w = i := by
    rcases (show w=x ∨ w=y by simpa [A] using hw) with rfl|rfl <;> assumption
  have ac : A.card=2 := by simp [A,xy]
  have src : A ⊆ cls c i := fun w hw => mem_filter.mpr ⟨mem_univ _,ain w hw⟩
  have clI : cls source i = cls c i \ A := by
    ext w
    by_cases a : w ∈ A <;> simp [cls,source,a,ij.symm]
  have clJ : cls source j = A ∪ cls c j := by
    ext w
    by_cases a : w ∈ A <;> simp [cls,source,a]
  have sep : Disjoint A (cls c j) := by
    exact Finset.disjoint_left.mpr fun w hw hw' => ij ((ain w hw).symm.trans (mem_filter.mp hw').2)
  apply forbidden_recolor c c' hc sub support _ ij gap
  · rw [sizes]
    change (cls source i).card + 2 = _
    rw [clI,← ac,card_sdiff_add_card_eq_card src]
  · rw [sizes]
    change (cls source j).card = _
    rw [clJ,card_union_of_disjoint sep,ac,add_comm]
  · intro l li lj
    rw [sizes]
    apply congrArg Finset.card
    ext w
    by_cases a : w ∈ A
    · simp [cls,source,a,ain w a,li.symm,lj.symm]
    · simp [cls,source,a]
  · intro w hw
    exact oth w (fun e => uf (e ▸ hw)) (fun e => vf (e ▸ hw))
      (fun e => xf (e ▸ hw)) (fun e => yf (e ▸ hw))
end Conformability
