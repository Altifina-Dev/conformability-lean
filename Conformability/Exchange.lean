import Conformability.LargeClasses

/-! The singleton exchange and the first equality case of Lemma 3.7. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private changed_sum from Conformability.LargeClasses

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev classSet (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) :=
  univ.filter (fun v => c v = i)

private abbrev cs (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) := (classSet c i).card

/-- Two nonadjacent singleton vertices can be merged if their new pair misses
a support vertex. In an extremal coloring this forces every even class to
have size at most two. This is the potential comparison in Lemma 3.7. -/
theorem even_class_le_two_of_singletons {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {x z w : V} (hxz : x ≠ z) (hna : ¬ G.Adj x z)
    (hx : colorClassSize (fun v => c v) (c x) = 1)
    (hz : colorClassSize (fun v => c v) (c z) = 1)
    (hw : w ∈ Y) (hwx : w ≠ x) (hwz : w ≠ z)
    (i : Fin (D+1)) (hpar : colorClassSize (fun v => c v) i % 2 = 0) :
    colorClassSize (fun v => c v) i ≤ 2 := by
  classical
  change cs c (c x) = 1 at hx
  change cs c (c z) = 1 at hz
  change cs c i % 2 = 0 at hpar
  change cs c i ≤ 2
  by_contra! hbig
  have hfour : 4 ≤ cs c i := by omega
  have singleton (a : V) (hs : cs c (c a) = 1) (v : V) : c v = c a ↔ v = a := by
    obtain ⟨q,hq⟩ := card_eq_one.mp hs
    have ha : a ∈ classSet c (c a) := by simp
    rw [hq,mem_singleton] at ha
    constructor
    · intro he
      have hv : v ∈ classSet c (c a) := by simpa using he
      rw [hq,mem_singleton] at hv
      exact hv.trans ha.symm
    · rintro rfl
      rfl
  have hpx : c x ≠ i := by intro h; rw [← h] at hbig; omega
  have hpz : c z ≠ i := by intro h; rw [← h] at hbig; omega
  have hcolors : c x ≠ c z := fun h => hxz ((singleton z hz x).mp h)
  obtain ⟨t,ht⟩ := Finset.card_pos.mp (show 0 < (classSet c i).card from
    Nat.lt_of_lt_of_le (by decide : 0 < 4) hfour)
  have htcol := (mem_filter.mp ht).2
  have htx : t ≠ x := fun h => hpx (h ▸ htcol)
  have htz : t ≠ z := fun h => hpz (h ▸ htcol)
  let new (v : V) := if v = z then c x else if v = t then c z else c v
  have pair (v : V) : new v = c x ↔ v = x ∨ v = z := by
    by_cases h₁ : v = z <;> by_cases h₂ : v = t <;>
      simp [new,h₁,h₂,hcolors.symm,singleton x hx,htx,htz]
  have rep (v : V) : new v = c z ↔ v = t := by
    by_cases h₁ : v = z <;> by_cases h₂ : v = t <;>
      simp [new,h₁,h₂,hcolors,singleton z hz,Ne.symm htz,htz]
  have fixed (v : V) (hp : new v ≠ c x) (hq : new v ≠ c z) : new v = c v := by
    have hvz : v ≠ z := fun h => hp ((pair _).mpr (Or.inr h))
    have hvt : v ≠ t := fun h => hq ((rep _).mpr h)
    simp [new,hvz,hvt]
  let c' : G.Coloring (Fin (D+1)) := SimpleGraph.Coloring.mk new (by
    intro a b hab heq
    by_cases hp : new a = c x
    · have hp' := (pair b).mp (heq ▸ hp)
      rcases (pair a).mp hp with rfl | rfl <;> rcases hp' with rfl | rfl <;>
        first | exact hab.ne rfl | exact hna hab | exact hna hab.symm
    by_cases hq : new a = c z
    · have ha := (rep a).mp hq
      have hb := (rep b).mp (heq ▸ hq)
      exact hab.ne (ha.trans hb.symm)
    exact c.valid hab ((fixed a hp hq).symm.trans
      (heq.trans (fixed b (heq ▸ hp) (heq ▸ hq)))))
  have val (v : V) : c' v = new v := rfl
  have pairSet : classSet c' (c x) = {x,z} := by ext v; simp [classSet,val,pair]
  have repSet : classSet c' (c z) = {t} := by ext v; simp [classSet,val,rep]
  have reduced : classSet c' i = (classSet c i).erase t := by
    ext v
    by_cases h₁ : v = z <;> by_cases h₂ : v = t <;>
      simp [classSet,val,new,h₁,h₂,hpx,hpz,htz,Ne.symm htz]
  have others (l) (hlp : l ≠ c x) (hlq : l ≠ c z) (hli : l ≠ i) :
      classSet c' l = classSet c l := by
    ext v
    by_cases h₁ : v = z <;> by_cases h₂ : v = t <;>
      simp [classSet,val,new,h₁,h₂,htcol,htz,Ne.symm hlp,Ne.symm hlq,Ne.symm hli]
  have psize : cs c' (c x) = 2 := by simp [cs,pairSet,hxz]
  have qsize : cs c' (c z) = 1 := by simp [cs,repSet]
  have isize : cs c' i = cs c i - 1 := by
    unfold cs
    rw [reduced,card_erase_of_mem ht]
  have rest (l) (hlp : l ≠ c x) (hli : l ≠ i) : cs c' l = cs c l := by
    by_cases hlq : l = c z
    · simp only [hlq,qsize,hz]
    · exact congrArg Finset.card (others l hlp hlq hli)
  have sums := changed_sum hpx (cs c) (cs c') (h := rest)
  have hmod : (cs c i - 1) % 2 = 1 := by omega
  have sat : SaturatedSupported Y c' := by
    constructor
    · have h := sums evenClassIndicator
      have loss : evenClassIndicator (cs c' (c x)) + evenClassIndicator (cs c' i) =
          evenClassIndicator (cs c (c x)) + evenClassIndicator (cs c i) := by
        simp [psize,isize,hx,evenClassIndicator,hpar,hmod]
      have base := hc.1.1
      change (∑ l, evenClassIndicator (cs c l)) = deficiency G D at base
      change (∑ l, evenClassIndicator (cs c' l)) = deficiency G D
      omega
    · intro l hl
      change cs c' l % 2 = 0 at hl
      by_cases hlp : l = c x
      · subst l
        exact ⟨w,hw,fun h => ((pair w).mp h).elim hwx hwz⟩
      by_cases hli : l = i
      · subst l
        omega
      by_cases hlq : l = c z
      · subst l
        omega
      obtain ⟨y,hy,hly⟩ := hc.1.2 l (by simpa only [rest l hlp hli] using hl)
      refine ⟨y,hy,?_⟩
      by_cases h₁ : y = z <;> by_cases h₂ : y = t <;>
        simp [val,new,h₁,h₂,htz,Ne.symm hlp,Ne.symm hlq,hly]
  have bound := (hc.2 c' sat).1
  have hpot := sums (fun s => (s + evenClassIndicator s)^2)
  change augmentedPotential c' + _ + _ = augmentedPotential c + _ + _ at hpot
  simp [psize,isize,hx,evenClassIndicator,hpar,hmod] at hpot
  have hplus : cs c i - 1 + 1 = cs c i := by omega
  nlinarith

/-- The row sizes prescribe one omission per unit of deficiency. The column
sizes prescribe one omission for an even class and none for an odd class. -/
structure LegalOmissions (c : G.Coloring (Fin (D+1))) (O : V → Finset (Fin (D+1))) : Prop where
  row : ∀ v, (O v).card = D - G.degree v
  column : ∀ i, (univ.filter (fun v => i ∈ O v)).card = evenClassIndicator (cs c i)
  avoids : ∀ v, c v ∉ O v

noncomputable def augmentedClass (c : G.Coloring (Fin (D+1)))
    (O : V → Finset (Fin (D+1))) (i : Fin (D+1)) : Finset V :=
  classSet c i ∪ univ.filter (fun v => i ∈ O v)

private theorem augmented_size (c : G.Coloring (Fin (D+1)))
    {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O) (i : Fin (D+1)) :
    (augmentedClass c O i).card = cs c i + evenClassIndicator (cs c i) := by
  unfold augmentedClass
  rw [card_union_of_disjoint, hO.column]
  apply Finset.disjoint_left.mpr
  intro v hv hv'
  exact hO.avoids v ((mem_filter.mp hv).2 ▸ (mem_filter.mp hv').2)

/-- In the equality case, all omissions outside the stranded vertex lie at
one other vertex. The augmented class is its entire neighborhood. -/
theorem stranded_request_equality {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card V + 1 ≤ 2*D)
    (room : D+1 + deficiency G D ≤ Fintype.card V) {x : V} {i : Fin (D+1)}
    (request : x ∉ augmentedClass c O i) (stranded : G.neighborFinset x ⊆ augmentedClass c O i) :
    Fintype.card V + 1 = 2*D ∧ colorClassSize (fun v => c v) i % 2 = 0 ∧
      colorClassSize (fun v => c v) i + deficiency G D = D ∧
      G.neighborFinset x = augmentedClass c O i ∧
      ∃ y ≠ x, O y = {i} ∧ (∀ z, z ≠ x → z ≠ y → O z = ∅) ∧
        D - G.degree x + 1 = deficiency G D := by
  classical
  have size := (extremal_class_sizes Y c hc room i).2
  change cs c i + D + deficiency G D ≤ Fintype.card V + evenClassIndicator (cs c i) at size
  have lower := single_le_sum (f := fun z => D - G.degree z) (fun _ _ => Nat.zero_le _)
    (mem_univ x)
  change D - G.degree x ≤ deficiency G D at lower
  have upper := card_le_card stranded
  rw [card_neighborFinset_eq_degree, augmented_size c hO] at upper
  have even : cs c i % 2 = 0 := by
    by_contra hn
    have h₁ : cs c i % 2 = 1 := by omega
    simp [evenClassIndicator,h₁] at size upper
    omega
  have ind : evenClassIndicator (cs c i) = 1 := by simp [evenClassIndicator,even]
  rw [ind] at size upper
  have col := hO.column i
  rw [ind] at col
  obtain ⟨y,hcol⟩ := card_eq_one.mp col
  have hy : i ∈ O y := by
    have : y ∈ univ.filter (fun v => i ∈ O v) := by simp [hcol]
    exact (mem_filter.mp this).2
  have hyx : y ≠ x := by
    rintro rfl
    exact request (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hy⟩))
  have hrow : (∑ z, (O z).card) = deficiency G D :=
    sum_congr rfl fun z _ => hO.row z
  have hypos := Finset.card_pos.mpr (show (O y).Nonempty from ⟨i,hy⟩)
  have h2 := sum_le_sum_of_subset_of_nonneg (f := fun z => (O z).card)
    (s := {x,y}) (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_pair hyx.symm, hrow, hO.row x] at h2
  have nx := cap x
  have eqsize : Fintype.card V + 1 = 2*D := by omega
  have cardEq : (G.neighborFinset x).card = (augmentedClass c O i).card := by
    rw [card_neighborFinset_eq_degree,augmented_size c hO,ind]
    omega
  have ycard : (O y).card = 1 := by omega
  have only_y : O y = {i} := by
    obtain ⟨j,hj⟩ := card_eq_one.mp ycard
    rw [hj] at hy ⊢
    simp only [mem_singleton] at hy
    rw [hy]
  refine ⟨eqsize,even,show cs c i + deficiency G D = D by omega,
    Finset.eq_of_subset_of_card_le stranded cardEq.ge,
    y,hyx,only_y,?_,by omega⟩
  intro z hzx hzy
  have h3 := sum_le_sum_of_subset_of_nonneg (f := fun z => (O z).card)
    (s := insert z {x,y}) (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simp [hzx,hzy]), sum_pair hyx.symm, hrow, hO.row x, ycard] at h3
  apply card_eq_zero.mp
  omega

private theorem other_classes_minimal {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (room : D+1 + deficiency G D ≤ Fintype.card V)
    {i : Fin (D+1)} (even : cs c i % 2 = 0) (hn : Fintype.card V + 1 = 2*D)
    (hs : cs c i + deficiency G D = D) (j : Fin (D+1)) (hji : j ≠ i) :
    cs c j = 1 + evenClassIndicator (cs c j) := by
  have lower (l) : 1 + evenClassIndicator (cs c l) ≤ cs c l := by
    have h := (extremal_class_sizes Y c hc room l).1
    change 0 < cs c l at h
    unfold evenClassIndicator
    omega
  by_contra h
  let R := (univ : Finset (Fin (D+1))).erase i
  have strict : (∑ l ∈ R, (1 + evenClassIndicator (cs c l))) < ∑ l ∈ R, cs c l := by
    apply sum_lt_sum (fun l _ => lower l)
    exact ⟨j,by simp [R,hji],lt_of_le_of_ne (lower j) (Ne.symm h)⟩
  have hbase := univ.sum_erase_add (fun j => cs c j) (mem_univ i)
  have hcount := univ.sum_erase_add (fun j => evenClassIndicator (cs c j)) (mem_univ i)
  have total : ∑ l, cs c l = Fintype.card V := sum_colorClassSize (fun v => c v)
  rw [total] at hbase
  change _ = ∑ l, evenClassIndicator (cs c l) at hcount
  rw [hc.1.1] at hcount
  have hR : R.card = D := by simp [R]
  simp [sum_add_distrib,hR] at strict
  dsimp [R] at strict
  have : evenClassIndicator (cs c i) = 1 := by simp [evenClassIndicator,even]
  omega

/-- First assertion of Lemma 3.7. A requested color unavailable at all neighbors
forces the endpoint order and deficiency, and forces a partition into pairs and singletons. -/
theorem stranded_request_classification {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card V + 1 ≤ 2*D)
    (room : D+1 + deficiency G D ≤ Fintype.card V)
    (hY : ∀ y ∈ Y, G.degree y < D)
    (hYs : 2 ≤ Y.card ∨ ∀ y, G.degree y < D → y ∈ Y)
    {x : V} {i : Fin (D+1)} (request : x ∉ augmentedClass c O i)
    (stranded : G.neighborFinset x ⊆ augmentedClass c O i) :
    Fintype.card V + 1 = 2*D ∧ deficiency G D + 2 = D ∧
      colorClassSize (fun v => c v) i = 2 ∧
      ∀ j, colorClassSize (fun v => c v) j = 1 ∨ colorClassSize (fun v => c v) j = 2 := by
  classical
  obtain ⟨hn,even,hs,_,y,hyx,hy,rest,_⟩ :=
    stranded_request_equality c hc hO cap order room request stranded
  change cs c i % 2 = 0 at even
  change cs c i + deficiency G D = D at hs
  have mins := other_classes_minimal c hc room even hn hs
  have outside {v : V} (h : G.degree v < D) : v = x ∨ v = y := by
    by_contra! h'
    have hrow := hO.row v
    rw [rest _ h'.1 h'.2,card_empty] at hrow
    omega
  have hyY : y ∈ Y := by
    rcases hYs with h | h
    · by_contra hne
      have sub : Y ⊆ {x} := by
        intro v hv
        have hor := outside (hY v hv)
        exact mem_singleton.mpr (hor.resolve_right (fun he => hne (he ▸ hv)))
      have small := card_le_card sub
      simp at small
      omega
    · apply h
      have hrow := hO.row y
      rw [hy,card_singleton] at hrow
      omega
  have hxi : c x ≠ i := fun h =>
    request (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have xodd : cs c (c x) % 2 = 1 := by
    by_contra h
    have hzero : cs c (c x) % 2 = 0 := by omega
    have col := hO.column (c x)
    rw [show evenClassIndicator (cs c (c x)) = 1 by simp [evenClassIndicator,hzero]] at col
    obtain ⟨v,hv⟩ := card_pos.mp (by omega : 0 < (univ.filter (fun v => c x ∈ O v)).card)
    have hv' := (mem_filter.mp hv).2
    by_cases vx : v = x
    · exact hO.avoids x (vx ▸ hv')
    by_cases vy : v = y
    · have hyy : c x ∈ O y := vy ▸ hv'
      rw [hy,mem_singleton] at hyy
      exact hxi hyy
    rw [rest v vx vy] at hv'
    simp at hv'
  have xone : cs c (c x) = 1 := by simpa [evenClassIndicator,xodd] using mins _ hxi
  let odd := univ.filter (fun l => cs c l % 2 = 1)
  have osize : odd.card + deficiency G D = D+1 := by
    have sat : ∑ l, evenClassIndicator (cs c l) = deficiency G D := hc.1.1
    rw [← sat]
    unfold odd
    rw [card_filter,← sum_add_distrib]
    calc
      _ = ∑ _l : Fin (D+1), 1 := by
        apply sum_congr rfl
        intro l _
        unfold evenClassIndicator
        split_ifs <;> omega
      _ = _ := by simp
  have hpos := (extremal_class_sizes Y c hc room i).1
  change 0 < cs c i at hpos
  have more : 2 < odd.card := by omega
  have notsub : ¬ odd ⊆ ({c x,c y} : Finset (Fin (D+1))) := by
    intro h
    exact more.not_ge ((card_le_card h).trans card_le_two)
  obtain ⟨l,hl,hl'⟩ := not_subset.mp notsub
  have ol := (mem_filter.mp hl).2
  have li : l ≠ i := by rintro rfl; omega
  have lone : cs c l = 1 := by simpa [evenClassIndicator,ol] using mins l li
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (classSet c l).card from
    (by omega : 0 < cs c l))
  have zl := (mem_filter.mp hz).2
  have zx : z ≠ x := fun h => hl' (mem_insert.mpr (Or.inl (zl.symm.trans (congrArg c h))))
  have zy : z ≠ y := fun h => hl' (mem_insert.mpr
    (Or.inr (mem_singleton.mpr (zl.symm.trans (congrArg c h)))))
  have na : ¬ G.Adj x z := by
    intro ha
    obtain hclass | homit := mem_union.mp (stranded ((G.mem_neighborFinset x z).mpr ha))
    · exact li (zl.symm.trans (mem_filter.mp hclass).2)
    · have hm := (mem_filter.mp homit).2
      rw [rest z zx zy] at hm
      simp at hm
  have small := even_class_le_two_of_singletons c hc zx.symm na xone
    (by change cs c (c z) = 1; rw [zl]; exact lone) hyY hyx zy.symm i even
  change cs c i ≤ 2 at small
  have isize : cs c i = 2 := by omega
  refine ⟨hn,by omega,isize,?_⟩
  intro j
  change cs c j = 1 ∨ cs c j = 2
  by_cases he : j = i
  · exact Or.inr (he ▸ isize)
  have h := mins j he
  unfold evenClassIndicator at h
  omega

private theorem swap_omissions (c : G.Coloring (Fin (D+1))) {O : V → Finset (Fin (D+1))}
    (hO : LegalOmissions c O) {x y : V} (hxy : x ≠ y) {i j : Fin (D+1)} (hij : i ≠ j)
    (hx : i ∉ O x) (hj : j ∈ O x) (hy : O y = {i}) (hcx : c x ≠ i) (hcy : c y ≠ j) :
    ∃ O' : V → Finset (Fin (D+1)), LegalOmissions c O' ∧ O' y = {j} ∧
      ∀ z, z ≠ x → z ≠ y → O' z = O z := by
  let O' (z : V) := if z = x then insert i ((O x).erase j) else if z = y then {j} else O z
  have atx : O' x = insert i ((O x).erase j) := by simp [O']
  have aty : O' y = {j} := by simp [O',Ne.symm hxy]
  have other (z : V) (hzx : z ≠ x) (hzy : z ≠ y) : O' z = O z := by simp [O',hzx,hzy]
  refine ⟨O',⟨?_,?_,?_⟩,aty,other⟩
  · intro z
    by_cases hzx : z = x
    · subst z
      have hpos := Finset.card_pos.mpr (show (O x).Nonempty from ⟨j,hj⟩)
      rw [atx,card_insert_of_notMem (by simp [hx]),card_erase_of_mem hj,← hO.row x]
      omega
    by_cases hzy : z = y
    · subst z
      rw [aty,← hO.row y,hy]
      simp
    exact (congrArg Finset.card (other z hzx hzy)).trans (hO.row z)
  · intro l
    let a (z : V) : ℕ := if l ∈ O z then 1 else 0
    let b (z : V) : ℕ := if l ∈ O' z then 1 else 0
    have sum := changed_sum hxy a b id (fun z hz hy => by simp [a,b,other z hz hy])
    simp only [id_eq] at sum
    have conserved : a x + a y = b x + b y := by
      by_cases hi : l = i <;> by_cases hj' : l = j <;>
        simp [a,b,hy,atx,aty,hi,hj',hx,hj,hij,Ne.symm hij]
    have same : ∑ z, b z = ∑ z, a z := by omega
    have col := hO.column l
    rw [card_filter] at col ⊢
    exact same.trans col
  · intro z
    by_cases hzx : z = x
    · subst z
      rw [atx]
      intro h
      rcases mem_insert.mp h with he | he
      · exact hcx he
      · exact hO.avoids x (mem_of_mem_erase he)
    by_cases hzy : z = y
    · subst z
      simpa only [aty,mem_singleton] using hcy
    rw [other z hzx hzy]
    exact hO.avoids z

/-- The repair assertion of Lemma 3.7. Reassigning two omissions suffices
to give every vertex requesting a color a neighbor requesting that color. -/
theorem omissions_with_neighbor_requests {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (hD : 6 ≤ D) (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card V + 1 ≤ 2*D)
    (room : D+1 + deficiency G D ≤ Fintype.card V)
    (hY : ∀ y ∈ Y, G.degree y < D)
    (hYs : 2 ≤ Y.card ∨ ∀ y, G.degree y < D → y ∈ Y) :
    ∃ O' : V → Finset (Fin (D+1)), LegalOmissions c O' ∧
      ∀ x i, x ∉ augmentedClass c O' i → ∃ z, G.Adj x z ∧ z ∉ augmentedClass c O' i := by
  classical
  by_cases good : ∀ x i, x ∉ augmentedClass c O i →
      ∃ z, G.Adj x z ∧ z ∉ augmentedClass c O i
  · exact ⟨O,hO,good⟩
  push Not at good
  obtain ⟨x,i,hr,hs⟩ := good
  have stranded : G.neighborFinset x ⊆ augmentedClass c O i := fun z hz =>
    hs z ((G.mem_neighborFinset x z).mp hz)
  obtain ⟨_,_,_,neighbors,y,hyx,hy,other,diff⟩ :=
    stranded_request_equality c hc hO cap order room hr stranded
  obtain ⟨_,d,size,_⟩ :=
    stranded_request_classification c hc hO cap order room hY hYs hr stranded
  have rowx := hO.row x
  have many : 1 < (O x).card := by omega
  have notsub : ¬ O x ⊆ {c y} := by
    intro h
    have small := card_le_card h
    simp at small
    omega
  obtain ⟨j,hj,hcy⟩ := not_subset.mp notsub
  have hcy' : c y ≠ j := by simpa [eq_comm] using hcy
  have hcx : c x ≠ i := fun h =>
    hr (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hxi : i ∉ O x := fun h =>
    hr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,h⟩))
  have hij : i ≠ j := fun h => hxi (h ▸ hj)
  obtain ⟨O',hO',hy',others⟩ := swap_omissions c hO hyx.symm hij hxi hj hy hcx hcy'
  refine ⟨O',hO',?_⟩
  intro v l hreq
  by_contra! hfail
  have stranded' : G.neighborFinset v ⊆ augmentedClass c O' l := fun z hz =>
    hfail z ((G.mem_neighborFinset v z).mp hz)
  obtain ⟨_,_,_,_,y',hyv,hyl,rest,_⟩ := stranded_request_equality c hc hO'
    cap order room hreq stranded'
  have xmany : 1 < (O' x).card := by rw [hO'.row,← rowx]; exact many
  have xny : x ≠ y' := by
    rintro rfl
    simp [hyl] at xmany
  have xv : x = v := by
    by_contra h
    simp [rest x h xny] at xmany
  subst v
  have yy : y' = y := by
    by_contra h
    have eq := (others y' hyv h).trans (other y' hyv h)
    simp [hyl] at eq
  subst y'
  have lj : l = j := by simpa [hy'] using hyl.symm
  subst l
  obtain ⟨t,ht⟩ := card_pos.mp (show 0 < (classSet c i).card from
    (by change 0 < colorClassSize (fun v => c v) i; omega))
  have col := (mem_filter.mp ht).2
  have tx : t ≠ x := fun h => hcx (h ▸ col)
  have ty : t ≠ y := by
    rintro rfl
    exact hO.avoids t (by simp [hy,col])
  have near : t ∈ G.neighborFinset x := neighbors ▸ mem_union_left _ ht
  rcases mem_union.mp (stranded' near) with h | h
  · exact hij (col.symm.trans (mem_filter.mp h).2)
  · have hm := (mem_filter.mp h).2
    rw [others t tx ty,other t tx ty] at hm
    simp at hm

end Conformability
