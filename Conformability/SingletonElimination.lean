import Conformability.ColorInterpolation

/-! Elimination of a singleton color required in the sole-deficient case of Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}

private abbrev cls (c : V → Fin (k+1)) (l : Fin (k+1)) := univ.filter (fun v => c v = l)
private abbrev sz (c : V → Fin (k+1)) (l : Fin (k+1)) := (cls c l).card

omit [DecidableRel G.Adj] in
private theorem swap_singleton (c : G.Coloring (Fin (k+1))) {l : Fin (k+1)} {x y : V}
    (only : ∀ z, c z = l ↔ z = x) (xy : G.Adj x y)
    (unique : ∀ z, G.Adj x z → c z = c y → z = y) :
    ∃ c' : G.Coloring (Fin (k+1)), (∀ z, c' z = l ↔ z = y) ∧ ∀ i, sz c' i = sz c i := by
  classical
  let e := Equiv.swap x y
  let val (z : V) := c (e z)
  have vx : val x = c y := by simp [val,e]
  have vy : val y = c x := by simp [val,e]
  have ot (z : V) (zx : z ≠ x) (zy : z ≠ y) : val z = c z := by
    simp [val,e,Equiv.swap_apply_of_ne_of_ne zx zy]
  have first (z : V) (xz : G.Adj x z) : val x ≠ val z := by
    by_cases zy : z = y
    · rw [zy,vx,vy]; exact (c.valid xy).symm
    rw [vx,ot z xz.ne.symm zy]
    exact fun eq => zy (unique z xz eq.symm)
  have second (z : V) (yz : G.Adj y z) : val y ≠ val z := by
    intro eq
    have a : e z = x := (only _).mp ((eq.symm.trans vy).trans ((only _).mpr rfl))
    exact yz.ne (e.injective ((Equiv.swap_apply_right x y).trans a.symm))
  let c' : G.Coloring (Fin (k+1)) := Coloring.mk val (by
    intro u v uv
    by_cases ux : u = x
    · subst u; exact first v uv
    by_cases uy : u = y
    · subst u; exact second v uv
    by_cases vx' : v = x
    · subst v; exact (first u uv.symm).symm
    by_cases vy' : v = y
    · subst v; exact (second u uv.symm).symm
    simpa only [ot u ux uy,ot v vx' vy'] using c.valid uv)
  refine ⟨c',?_,?_⟩
  · intro z
    change c (e z) = l ↔ z = y
    rw [only,← show e y = x from Equiv.swap_apply_right x y,e.injective.eq_iff]
  · intro i
    simp only [sz,cls,card_filter]
    exact Equiv.sum_comp e (fun v => if c v = i then 1 else 0)

omit [DecidableRel G.Adj] in
private theorem fill_singleton (c : G.Coloring (Fin (k+1))) {l j : Fin (k+1)} {x : V}
    (only : ∀ z, c z = l ↔ z = x) (jl : j ≠ l) (free : ∀ y, G.Adj x y → c y ≠ j) :
    ∃ c' : G.Coloring (Fin (k+1)), sz c' l = 0 ∧ sz c' j = sz c j + 1 ∧
      ∀ i, i ≠ l → i ≠ j → sz c' i = sz c i := by
  classical
  let f (z : V) := if z = x then j else c z
  let c' : G.Coloring (Fin (k+1)) := Coloring.mk f (by
    intro u v uv
    by_cases ux : u = x
    · subst u; simpa [f,uv.ne.symm] using (free v uv).symm
    by_cases vx : v = x
    · subst v; simpa [f,uv.ne] using free u uv.symm
    simpa [f,ux,vx] using c.valid uv)
  have val (z : V) : c' z = if z = x then j else c z := rfl
  have cx := (only x).mpr rfl
  have empty : cls c' l = ∅ := by
    ext z
    by_cases zx : z = x <;> simp [cls,val,zx,jl,only]
  have grow : cls c' j = insert x (cls c j) := by
    ext z
    by_cases zx : z = x <;> simp [cls,val,zx]
  refine ⟨c',by change (cls c' l).card = 0; rw [empty,card_empty],?_,?_⟩
  · change (cls c' j).card = _
    rw [grow,card_insert_of_notMem (by simp [cls,cx,jl.symm])]
  · intro i il ij
    apply congrArg Finset.card
    ext z
    by_cases zx : z = x <;> simp [cls,val,zx,cx,il.symm,ij.symm]

/-- In a graph of maximum degree at most `k` in which every induced subgraph has a
vertex of induced degree below `k`, one singleton color can be removed. One other class
gains one vertex, and every remaining class keeps exactly its former size. -/
theorem eliminate_singleton_color (c : G.Coloring (Fin (k+1))) {l : Fin (k+1)}
    (single : colorClassSize (fun v => c v) l = 1) (cap : ∀ v, G.degree v ≤ k)
    (low : ∀ F : Finset V, F.Nonempty → ∃ x ∈ F, (F.filter (G.Adj x)).card < k) :
    ∃ (c' : G.Coloring (Fin (k+1))) (j : Fin (k+1)), j ≠ l ∧
      colorClassSize (fun v => c' v) l = 0 ∧
      colorClassSize (fun v => c' v) j = colorClassSize (fun v => c v) j + 1 ∧
      ∀ i, i ≠ l → i ≠ j → colorClassSize (fun v => c' v) i = colorClassSize (fun v => c v) i := by
  classical
  let possible (x : V) := ∃ b : G.Coloring (Fin (k+1)),
    (∀ z, b z = l ↔ z = x) ∧ ∀ i, sz b i = sz c i
  let F := univ.filter possible
  obtain ⟨x,hx⟩ := card_eq_one.mp (show (cls c l).card = 1 from single)
  have beginAt : possible x := by
    refine ⟨c,fun z => ?_,fun _ => rfl⟩
    have h : c z = l ↔ z ∈ cls c l := by simp [cls]
    rw [h,hx,mem_singleton]
  obtain ⟨v,hv,small⟩ := low F ⟨x,mem_filter.mpr ⟨mem_univ _,beginAt⟩⟩
  obtain ⟨b,only,sizes⟩ := (mem_filter.mp hv).2
  let N := G.neighborFinset v
  have bv := (only v).mpr rfl
  by_cases available : ∃ j, j ≠ l ∧ ∀ w, G.Adj v w → b w ≠ j
  · obtain ⟨j,jl,free⟩ := available
    obtain ⟨out,em,gr,keep⟩ := fill_singleton b only jl free
    exact ⟨out,j,jl,em,gr.trans (congrArg (· + 1) (sizes j)),fun i il ij =>
      (keep i il ij).trans (sizes i)⟩
  push Not at available
  have colors : N.image b = univ.erase l := by
    ext j
    constructor
    · intro h
      obtain ⟨w,hw,rfl⟩ := mem_image.mp h
      exact mem_erase.mpr ⟨fun eq => ((G.mem_neighborFinset v w).mp hw).ne.symm ((only w).mp eq),mem_univ _⟩
    · intro h
      obtain ⟨w,adj,bw⟩ := available j (mem_erase.mp h).1
      exact mem_image.mpr ⟨w,(G.mem_neighborFinset v w).mpr adj,bw⟩
  have size : (N.image b).card = k := by simp [colors]
  have ncap : N.card ≤ k := cap v
  have eqCard : (N.image b).card = N.card := by have a : (N.image b).card ≤ N.card := card_image_le; omega
  have unique := card_image_iff.mp eqCard
  have all : N ⊆ F.filter (G.Adj v) := by
    intro w hw
    have adj := (G.mem_neighborFinset v w).mp hw
    obtain ⟨out,around,equal⟩ := swap_singleton b only adj (fun z hz h =>
      unique ((G.mem_neighborFinset v z).mpr hz) hw h)
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,out,around,fun i => (equal i).trans (sizes i)⟩,adj⟩
  have := card_le_card all
  omega

open private changed_sum from Conformability.LargeClasses

private theorem odd_mem {n : ℕ} (a : V → Fin n) (i : Fin n) :
    i ∈ parityClasses a 1 ↔ (univ.filter (fun v => a v = i)).card % 2 = 1 := by
  rw [parityClasses,mem_filter]
  simp only [mem_univ,true_and,Fin.val_one]
  rw [filter_congr_decidable univ (fun v => a v = i) (fun _ => Classical.propDecidable _)]

omit [DecidableRel G.Adj] in
private theorem discard_empty (c : G.Coloring (Fin (k+1))) {l : Fin (k+1)} (empty : sz c l = 0) :
    ∃ b : G.Coloring (Fin k), (parityClasses b 1).card = (parityClasses c 1).card := by
  classical
  let K := {i : Fin (k+1) // i ≠ l}
  have size : Fintype.card K = k := by
    change Fintype.card {i : Fin (k+1) // ¬ i = l} = k
    rw [Fintype.card_subtype_compl]
    simp
  let e : Fin k ≃ K := Fintype.equivOfCardEq (by simp [size])
  let lift : Fin k ↪ Fin (k+1) := e.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
  have miss (v : V) : c v ≠ l := by
    intro eq
    have pos := card_pos.mpr (show (cls c l).Nonempty from ⟨v,mem_filter.mpr ⟨mem_univ _,eq⟩⟩)
    exact (Nat.ne_of_gt pos) empty
  let val (v : V) := e.symm ⟨c v,miss v⟩
  have recover (v : V) : lift (val v) = c v := by
    change (e (e.symm _)).val = _
    simp
  let out : G.Coloring (Fin k) := Coloring.mk val (by
    intro u v uv eq
    exact c.valid uv ((recover u).symm.trans ((congrArg lift eq).trans (recover v))))
  have classes (i : Fin k) :
      (univ.filter (fun v => out v = i)) = cls c (lift i) := by
    ext v
    simp only [mem_filter,mem_univ,true_and]
    change val v = i ↔ c v = lift i
    rw [← recover v,lift.injective.eq_iff]
  have odds : parityClasses c 1 = (parityClasses out 1).map lift := by
    ext i
    constructor
    · intro hi
      have il : i ≠ l := by
        rintro rfl
        have h : sz c i % 2 = 1 := (odd_mem c i).mp hi
        omega
      let a := e.symm ⟨i,il⟩
      have back : lift a = i := by change (e (e.symm _)).val = _; simp
      refine mem_map.mpr ⟨a,(odd_mem out a).mpr ?_,back⟩
      rw [classes,back]
      exact (odd_mem c i).mp hi
    · rintro hit
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hit
      apply (odd_mem c _).mpr
      exact (congrArg (fun T : Finset V => T.card % 2) (classes j)).symm.trans ((odd_mem out j).mp hj)
  exact ⟨out,by rw [odds,card_map]⟩

/-- In the range used on the core with its sole deficient vertex removed, a color
can be discarded. The number of odd classes stays the same or decreases by two. -/
theorem discard_one_color (c : G.Coloring (Fin (k+1))) (order : Fintype.card V < 2*(k+1))
    (cap : ∀ v, G.degree v ≤ k)
    (low : ∀ F : Finset V, F.Nonempty → ∃ x ∈ F, (F.filter (G.Adj x)).card < k) :
    ∃ b : G.Coloring (Fin k), (parityClasses b 1).card ≤ (parityClasses c 1).card ∧
      (parityClasses c 1).card ≤ (parityClasses b 1).card + 2 := by
  classical
  by_cases unused : ∃ l, sz c l = 0
  · obtain ⟨l,hl⟩ := unused
    obtain ⟨b,hb⟩ := discard_empty c hl
    exact ⟨b,hb.le,by omega⟩
  have single : ∃ l, sz c l = 1 := by
    by_contra! h
    have bound : (∑ _l : Fin (k+1), 2) ≤ ∑ l, sz c l := by
      apply sum_le_sum
      intro l _
      have ne : sz c l ≠ 0 := fun eq => unused ⟨l,eq⟩
      have := h l
      omega
    rw [show (∑ l, sz c l) = Fintype.card V from sum_colorClassSize c] at bound
    simp at bound
    omega
  obtain ⟨l,hl⟩ := single
  obtain ⟨c',j,jl,em,gr,keep⟩ := eliminate_singleton_color c hl cap low
  obtain ⟨b,hb⟩ := discard_empty c' em
  have tally (f : V → Fin (k+1)) : (parityClasses f 1).card = ∑ l, sz f l % 2 := by
    have shape : parityClasses f 1 = univ.filter (fun l => sz f l % 2 = 1) := by
      ext l
      rw [odd_mem,mem_filter]
      simp
    rw [shape,card_filter]
    apply sum_congr rfl
    intro l _
    split <;> omega
  have changeSum := changed_sum jl.symm (sz c) (sz c') (fun n => n%2) keep
  change sz c' l = 0 at em
  change sz c' j = sz c j + 1 at gr
  rw [← tally,← tally,em,gr,hl] at changeSum
  exact ⟨b,by omega,by omega⟩

end Conformability
