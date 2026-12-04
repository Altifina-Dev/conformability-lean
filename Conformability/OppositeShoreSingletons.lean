import Conformability.TerminalShoreCount

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private theorem opposite_from_same_shore {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    (i : Fin (D+1)) (A B S : Finset V) (L : Finset (Fin (D+1)))
    (dis : Disjoint A B) (cover : A ∪ B = (cls c i ∪ S)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (free : ∀ l ∈ L, l ≠ i ∧ ∀ v, c v=l → v ∈ A ∪ B ∧ v ∉ F)
    {x z : V} (xA : x ∈ A) (zA : z ∈ A) (xz : x ≠ z)
    (cx : c x ∈ L) (cz : c z ∈ L) (sx : sz c (c x)=1) (sz' : sz c (c z)=1)
    (h g : ℕ) (large : 5 ≤ sz c i) (full : D ≤ L.card+g) (aSize : A.card ≤ D+g)
    (bSize : Fintype.card V ≤ h*B.card) (force : h*(3*g+2)+g+S.card < sz c i)
    (cap : ∀ v, G.degree v ≤ D) (rangeD : Fintype.card V+1 ≤ 2*D)
    (room : D+1+deficiency G D ≤ Fintype.card V) :
    ∃ c' : G.Coloring (Fin (D+1)), ExtremalSaturated Y c' ∧
      (∀ l, sz c' l = sz c l) ∧ cls c' i = cls c i ∧ (∀ v ∈ F ∪ S, c' v = c v) ∧
      ∃ a ∈ A, ∃ b ∈ B, c' a ∈ L ∧ c' b ∈ L ∧ sz c' (c' a)=1 ∧ sz c' (c' b)=1 := by
  classical
  obtain ⟨l,hl,no⟩ := not_all_free_classes_meet_shore c hc sub support i A B S L dis cover anti
    free x xA cx sx h g large full aSize bSize force cap rangeD room
  have pos : 0 < (cls c l).card := (extremal_class_sizes Y c hc room l).1
  obtain ⟨u,hu⟩ := card_pos.mp pos
  have cu := (mem_filter.mp hu).2
  obtain ⟨xu,xf⟩ := (free _ cx).2 x rfl
  obtain ⟨uu,uf⟩ := (free l hl).2 u cu
  have uB : u ∈ B := (mem_union.mp uu).resolve_left (fun h => no u h cu)
  have ux : u ≠ x := fun eq => Finset.disjoint_left.mp dis xA (eq ▸ uB)
  have zu : z ≠ u := fun eq => Finset.disjoint_left.mp dis zA (eq ▸ uB)
  have place (w : V) (cw : c w=c u) (_ : w ≠ u) : ¬ G.Adj x w := by
    have cl := cw.trans cu
    have wab := ((free l hl).2 w cl).1
    exact anti x xA w ((mem_union.mp wab).resolve_left (fun h => no w h cl))
  obtain ⟨c',ext,val,sizes⟩ := promote_to_singleton c hc sub support ux uf xf sx place
  have ix : c x ≠ i := (free _ cx).1
  have iu : c u ≠ i := cu ▸ (free l hl).1
  have source : cls c' i=cls c i := by
    ext v
    by_cases v1 : v=u <;> by_cases v2 : v=x <;>
      simp [cls,val,v1,v2,ix,iu,Equiv.swap_apply_of_ne_of_ne]
  have noS {v : V} (va : v ∈ A ∪ B) : v ∉ S := fun vs =>
    (mem_compl.mp (cover ▸ va)) (mem_union_right _ vs)
  have fix (v : V) (hv : v ∈ F ∪ S) : c' v = c v := by
    rw [val,Equiv.swap_apply_of_ne_of_ne]
    · exact fun eq => (mem_union.mp hv).elim (fun f => uf (eq ▸ f)) (fun s => noS uu (eq ▸ s))
    · exact fun eq => (mem_union.mp hv).elim (fun f => xf (eq ▸ f)) (fun s => noS xu (eq ▸ s))
  have zc : c' z = c z := by rw [val,Equiv.swap_apply_of_ne_of_ne zu xz.symm]
  have uc : c' u = c x := by simp [val]
  refine ⟨c',ext,sizes,source,fix,z,zA,u,uB,zc ▸ cz,uc ▸ cx,?_,?_⟩
  · rw [zc];exact (sizes (c z)).trans sz'
  · rw [uc];exact (sizes (c x)).trans sx

/-- At least two free singleton vertices exist when the large class is
larger than twice the number of unavailable labels outside it. -/
theorem free_singletons_exist {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (room : D+1+deficiency G D ≤ Fintype.card V)
    (order : Fintype.card V+1 ≤ 2*D) (i : Fin (D+1)) (L : Finset (Fin (D+1)))
    (away : i ∉ L) (g : ℕ) (full : D ≤ L.card+g) (large : 2*g+2 ≤ sz c i) :
    ∃ x z : V, x ≠ z ∧ c x ∈ L ∧ c z ∈ L ∧ sz c (c x)=1 ∧ sz c (c z)=1 := by
  classical
  let P := L.filter (fun l => sz c l=1)
  have mass : (∑ l ∈ L, sz c l) + sz c i ≤ Fintype.card V := by
    rw [add_comm,← sum_insert away,← sum_colorClassSize (fun v => c v)]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  have row (l : Fin (D+1)) (_ : l ∈ L) : 2 ≤ sz c l+(if sz c l=1 then 1 else 0) := by
    have pos : 0 < sz c l := (extremal_class_sizes Y c hc room l).1
    split_ifs <;> omega
  have t := sum_le_sum row
  simp only [sum_const,Nat.nsmul_eq_mul,sum_add_distrib,← card_filter] at t
  change _ ≤ _+P.card at t
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1<P.card by omega)
  obtain ⟨al,aa⟩ := mem_filter.mp ha
  obtain ⟨bl,bb⟩ := mem_filter.mp hb
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<(cls c a).card from (extremal_class_sizes Y c hc room a).1)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0<(cls c b).card from (extremal_class_sizes Y c hc room b).1)
  have xc := (mem_filter.mp hx).2
  have zc := (mem_filter.mp hz).2
  exact ⟨x,z,fun e => ab (xc.symm.trans ((congrArg c e).trans zc)),xc ▸ al,zc ▸ bl,xc ▸ aa,zc ▸ bb⟩
/-- The opposite-shore singleton step in both the one-large-class case
and the bounded-class separator claim. The recoloring fixes the large
class as a set and the protected and separator vertices individually. -/
theorem opposite_shore_free_singletons {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y) (few : F.card ≤ 2)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    (i : Fin (D+1)) (A B S : Finset V)
    (dis : Disjoint A B) (cover : A ∪ B = (cls c i ∪ S)ᶜ)
    (anti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (h g : ℕ) (large : 5 ≤ sz c i) (gs : S.card+2 ≤ g) (gi : 2*g+2 ≤ sz c i)
    (aSize : A.card ≤ D+g) (bSize : B.card ≤ D+g)
    (massA : Fintype.card V ≤ h*A.card) (massB : Fintype.card V ≤ h*B.card)
    (force : h*(3*g+2)+g+S.card < sz c i)
    (cap : ∀ v, G.degree v ≤ D) (rangeD : Fintype.card V+1 ≤ 2*D)
    (room : D+1+deficiency G D ≤ Fintype.card V) :
    ∃ c' : G.Coloring (Fin (D+1)), ExtremalSaturated Y c' ∧
      (∀ l, sz c' l = sz c l) ∧ cls c' i = cls c i ∧ (∀ v ∈ F ∪ S, c' v = c v) ∧
      ∃ x ∈ A, ∃ z ∈ B, sz c' (c' x) = 1 ∧ sz c' (c' z)=1 ∧
        ∀ v ∈ F ∪ S, c' v ≠ c' x ∧ c' v ≠ c' z := by
  classical
  let L := (univ.erase i) \ (F ∪ S).image (fun v => c v)
  have gs' : ((F ∪ S).image (fun v => c v)).card ≤ g :=
    (card_image_le.trans (card_union_le _ _)).trans (by omega)
  have full : D ≤ L.card+g := by
    have := card_le_card_sdiff_add_card (s := univ.erase i) (t := (F ∪ S).image (fun v => c v))
    change (univ.erase i).card ≤ L.card + _ at this
    simp at this
    omega
  have away : i ∉ L := fun hi => (mem_erase.mp (mem_sdiff.mp hi).1).1 rfl
  have safe {l : Fin (D+1)} (hl : l ∈ L) (v : V) (hv : v ∈ F ∪ S) : c v ≠ l :=
    fun e => (mem_sdiff.mp hl).2 (mem_image.mpr ⟨v,hv,e⟩)
  have free : ∀ l ∈ L, l ≠ i ∧ ∀ v, c v=l → v ∈ A ∪ B ∧ v ∉ F := by
    intro l hl
    have li := (mem_erase.mp (mem_sdiff.mp hl).1).1
    refine ⟨li,?_⟩
    intro v cv
    have nf : v ∉ F ∪ S := fun hv => safe hl v hv cv
    have vi : c v ≠ i := fun e => li (cv.symm.trans e)
    refine ⟨?_,fun hv => nf (mem_union_left _ hv)⟩
    rw [cover]
    exact mem_compl.mpr (fun z => (mem_union.mp z).elim (fun ri => vi (mem_filter.mp ri).2)
      (fun vs => nf (mem_union_right _ vs)))
  obtain ⟨x,z,xz,cx,cz,sx,sz'⟩ := free_singletons_exist c hc room rangeD i L away g full gi
  let Good (A' B' : Finset V) := ∃ c' : G.Coloring (Fin (D+1)), ExtremalSaturated Y c' ∧
    (∀ l, sz c' l = sz c l) ∧ cls c' i = cls c i ∧ (∀ v ∈ F ∪ S, c' v=c v) ∧
    ∃ a ∈ A', ∃ b ∈ B', c' a ∈ L ∧ c' b ∈ L ∧ sz c' (c' a)=1 ∧ sz c' (c' b)=1
  have ga : Good A B := by
    rcases mem_union.mp ((free _ cx).2 x rfl).1 with xa|xb <;>
      rcases mem_union.mp ((free _ cz).2 z rfl).1 with za|zb
    · exact opposite_from_same_shore c hc sub support i A B S L dis cover anti free xa za xz
        cx cz sx sz' h g large full aSize massB force cap rangeD room
    · exact ⟨c,hc,fun _ => rfl,rfl,fun _ _ => rfl,x,xa,z,zb,cx,cz,sx,sz'⟩
    · exact ⟨c,hc,fun _ => rfl,rfl,fun _ _ => rfl,z,za,x,xb,cz,cx,sz',sx⟩
    · have hba : Good B A := opposite_from_same_shore c hc sub support i B A S L dis.symm
        (by rwa [union_comm]) (fun b hb a ha edge => anti a ha b hb edge.symm)
        (by simpa only [union_comm B A] using free) xb zb xz cx cz sx sz' h g large
        full bSize massA force cap rangeD room
      obtain ⟨c',ext,counts,src,fix,b,hb,a,ha,cb,ca,sb,sa⟩ := hba
      exact ⟨c',ext,counts,src,fix,a,ha,b,hb,ca,cb,sa,sb⟩
  obtain ⟨c',ext,counts,src,fix,a,ha,b,hb,ca,cb,sa,sb⟩ := ga
  refine ⟨c',ext,counts,src,fix,a,ha,b,hb,sa,sb,?_⟩
  intro v hv
  rw [fix v hv]
  exact ⟨safe ca v hv,safe cb v hv⟩


end Conformability
