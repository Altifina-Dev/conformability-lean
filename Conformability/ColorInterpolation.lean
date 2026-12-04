import Conformability.LargeClasses

/-! Two-color changes on degenerate graphs, as needed for Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph Relation
open scoped Classical

variable {V C : Type*} (G : SimpleGraph V)

/-- Properness on the indicated induced subgraph. -/
def ProperOn (F : Finset V) (a : V → C) : Prop :=
  ∀ x ∈ F, ∀ y ∈ F, G.Adj x y → a x ≠ a y

/-- A change between proper colorings involving at most two colors. Each moved vertex
has both its old and its new color in that pair. -/
def TwoColorMove (F : Finset V) (a b : V → C) : Prop :=
  ProperOn G F a ∧ ProperOn G F b ∧ ∃ i j : C, ∀ x ∈ F,
    a x = b x ∨ ((a x = i ∨ a x = j) ∧ (b x = i ∨ b x = j))

private theorem singleChange {F : Finset V} {x : V} {a b : V → C}
    (ha : ProperOn G F a) (hb : ProperOn G F b) (same : ∀ y ∈ F, y ≠ x → a y = b y) :
    TwoColorMove G F a b :=
  ⟨ha,hb,a x,b x,fun y hy => by
    by_cases h : y = x
    · subst y; exact .inr ⟨.inl rfl,.inr rfl⟩
    · exact .inl (same y hy h)⟩

private noncomputable def put (x : V) (l : C) (a : V → C) (y : V) : C :=
  if y = x then l else a y

private theorem properPut {F : Finset V} {x : V} {a : V → C} {l : C}
    (ha : ProperOn G (F.erase x) a) (free : ∀ y ∈ F, G.Adj x y → a y ≠ l) :
    ProperOn G F (put x l a) := by
  intro u hu v hv adj
  by_cases ux : u = x
  · subst u
    simpa [put,adj.ne.symm] using (free v hv adj).symm
  by_cases vx : v = x
  · subst v
    simpa [put,adj.ne] using free u hu adj.symm
  simpa [put,ux,vx] using ha u (mem_erase.mpr ⟨ux,hu⟩) v (mem_erase.mpr ⟨vx,hv⟩) adj

private theorem liftTwoColorMove [Fintype C] {F : Finset V} {x : V} (hx : x ∈ F)
    (low : (F.filter (G.Adj x)).card < Fintype.card C)
    {a b old : V → C} (step : TwoColorMove G (F.erase x) a b)
    (proper : ProperOn G F old) (agrees : ∀ y ∈ F.erase x, old y = a y) :
    ∃ next, ReflTransGen (TwoColorMove G F) old next ∧ ProperOn G F next ∧
      ∀ y ∈ F.erase x, next y = b y := by
  classical
  obtain ⟨_,hb,i,j,move⟩ := step
  let pair (c : C) := c = i ∨ c = j
  have unaffected {c : C} (outside : ¬ pair c) (y : V) (hy : y ∈ F.erase x) :
      old y = c ↔ b y = c := by
    rw [agrees y hy]
    rcases move y hy with eq | ⟨left,right⟩
    · rw [eq]
    · exact ⟨fun eq => False.elim (outside (eq ▸ left)),fun eq => False.elim (outside (eq ▸ right))⟩
  have spare : ∃ l, ∀ y ∈ F, G.Adj x y → b y ≠ l := by
    have bd : ((F.filter (G.Adj x)).image b).card < (univ : Finset C).card :=
      card_image_le.trans_lt (by simpa using low)
    obtain ⟨l,_,hl⟩ := exists_mem_notMem_of_card_lt_card bd
    exact ⟨l,fun y hy adj eq => hl (mem_image.mpr ⟨y,mem_filter.mpr ⟨hy,adj⟩,eq⟩)⟩
  have finish (start : V → C) (hs : ProperOn G F start) (path : ReflTransGen (TwoColorMove G F) old start)
      (same : ∀ y ∈ F.erase x, start y = a y) (l : C)
      (available : ∀ y ∈ F, G.Adj x y → b y ≠ l)
      (atX : start x = l ∨ (pair (start x) ∧ pair l)) :
      ∃ next, ReflTransGen (TwoColorMove G F) old next ∧ ProperOn G F next ∧
        ∀ y ∈ F.erase x, next y = b y := by
    have good := properPut G hb available
    refine ⟨put x l b,path.tail ⟨hs,good,i,j,?_⟩,good,?_⟩
    · intro y hy
      by_cases yx : y = x
      · subst y; simpa [pair,put] using atX
      have cut := mem_erase.mpr ⟨yx,hy⟩
      simpa [same y cut,put,yx] using move y cut
    · intro y hy
      simp [put,(mem_erase.mp hy).1]
  by_cases oldPair : pair (old x)
  · obtain ⟨l,free⟩ := spare
    by_cases newPair : pair l
    · exact finish old proper .refl agrees l free (.inr ⟨oldPair,newPair⟩)
    let mid := put x l old
    have onRest : ProperOn G (F.erase x) old :=
      fun y hy z hz => proper y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
    have midProper : ProperOn G F mid := properPut G onRest (fun y hy adj eq =>
      free y hy adj ((unaffected newPair y (mem_erase.mpr ⟨adj.ne.symm,hy⟩)).mp eq))
    have first : TwoColorMove G F old mid := singleChange G (x := x) proper midProper
      (fun y _ yx => by simp [mid,put,yx])
    refine finish mid midProper (.single first) ?_ l free (.inl (by simp [mid,put]))
    intro y hy
    simpa [mid,put,(mem_erase.mp hy).1] using agrees y hy
  · refine finish old proper .refl agrees (old x) ?_ (.inl rfl)
    intro y hy adj eq
    exact (proper x hx y hy adj).symm
      ((unaffected oldPair y (mem_erase.mpr ⟨adj.ne.symm,hy⟩)).mpr eq)

/-- Two proper colorings of a degenerate graph can be joined through proper colorings
changing at most two colors at a time. The degree bound is only required inside each
nonempty induced subgraph. -/
theorem two_color_reconfiguration [Fintype C] (low : ∀ F : Finset V, F.Nonempty →
    ∃ x ∈ F, (F.filter (G.Adj x)).card < Fintype.card C)
    (F : Finset V) (a b : V → C) (ha : ProperOn G F a) (hb : ProperOn G F b) :
    ReflTransGen (TwoColorMove G F) a b := by
  classical
  induction F using Finset.strongInductionOn generalizing a b with
  | _ F smaller =>
    by_cases empty : F = ∅
    · by_cases nc : Nonempty C
      · obtain ⟨i⟩ := nc
        exact .single ⟨ha,hb,i,i,fun _ hy => False.elim (by simp [empty] at hy)⟩
      have eq : a = b := funext (fun x => False.elim (nc ⟨a x⟩))
      exact eq ▸ .refl
    obtain ⟨x,hx,deg⟩ := low F (nonempty_iff_ne_empty.mpr empty)
    have rest (c : V → C) (hc : ProperOn G F c) : ProperOn G (F.erase x) c :=
      fun y hy z hz => hc y (mem_of_mem_erase hy) z (mem_of_mem_erase hz)
    have path := smaller (F.erase x) (erase_ssubset hx) a b (rest _ ha) (rest _ hb)
    have lift {b' : V → C} (p : ReflTransGen (TwoColorMove G (F.erase x)) a b') :
        ∃ next, ReflTransGen (TwoColorMove G F) a next ∧ ProperOn G F next ∧
          ∀ y ∈ F.erase x, next y = b' y := by
      induction p with
      | refl => exact ⟨a,.refl,ha,fun _ _ => rfl⟩
      | tail _ step ih =>
        obtain ⟨old,first,proper,agrees⟩ := ih
        obtain ⟨next,second,hn,same⟩ := liftTwoColorMove G hx deg step proper agrees
        exact ⟨next,first.trans second,hn,same⟩
    obtain ⟨next,first,hn,same⟩ := lift path
    exact first.tail (singleChange G (x := x) hn hb (fun y hy yx => same y (mem_erase.mpr ⟨yx,hy⟩)))

section Counts

variable [Fintype V] [Fintype C]

/-- Number of classes with the specified parity, including empty classes. -/
noncomputable def parityClasses (a : V → C) (r : Fin 2) : Finset C :=
  univ.filter fun i => (univ.filter (fun v => a v = i)).card % 2 = r.val

omit G in
theorem parityClasses_card_mod (a b : V → C) (r : Fin 2) :
    (parityClasses a r).card % 2 = (parityClasses b r).card % 2 := by
  classical
  have odd (f : V → C) : (parityClasses f 1).card % 2 = Fintype.card V % 2 := by
    let s (i : C) := (univ.filter (fun v => f v = i)).card
    have total : ∑ i, s i = Fintype.card V := by
      simpa [s] using sum_card_fiberwise_eq_card_filter univ univ f
    have form : (parityClasses f 1).card = ∑ i, s i % 2 := by
      rw [parityClasses,card_filter]
      apply sum_congr rfl
      intro i _
      change (if s i % 2 = 1 then 1 else 0) = s i % 2
      split <;> omega
    rw [form,← sum_nat_mod,total]
  have even (f : V → C) :
      (parityClasses f 0).card + (parityClasses f 1).card = Fintype.card C := by
    have eq : parityClasses f 0 = (parityClasses f 1)ᶜ := by
      ext i
      simp only [parityClasses,mem_filter,mem_univ,true_and,mem_compl,Fin.val_zero,Fin.val_one]
      omega
    rw [eq,card_compl]
    exact Nat.sub_add_cancel (card_le_univ _)
  have oa := odd a
  have ob := odd b
  have ea := even a
  have eb := even b
  by_cases zero : r = 0
  · subst r; omega
  · have one : r = 1 := Fin.ext (by
      have nz : r.val ≠ 0 := fun h => zero (Fin.ext h)
      have := r.isLt
      change r.val = 1
      omega)
    rw [one]
    exact oa.trans ob.symm

private theorem move_class_bound {a b : V → C} (h : TwoColorMove G univ a b) (r : Fin 2) :
    (parityClasses b r).card ≤ (parityClasses a r).card + 2 := by
  classical
  obtain ⟨_,_,i,j,moves⟩ := h
  have sub : parityClasses b r ⊆ parityClasses a r ∪ {i,j} := by
    intro l hl
    by_cases small : l ∈ ({i,j} : Finset C)
    · exact mem_union_right _ small
    have fixed : univ.filter (fun v => b v = l) = univ.filter (fun v => a v = l) := by
      ext v
      simp only [mem_filter,mem_univ,true_and]
      rcases moves v (mem_univ _) with eq | ⟨pa,pb⟩
      · rw [eq]
      · have sep : ¬ (l = i ∨ l = j) := by simpa using small
        have al : a v ≠ l := fun eq => sep (eq ▸ pa)
        have bl : b v ≠ l := fun eq => sep (eq ▸ pb)
        simp [al,bl]
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,fixed ▸ (mem_filter.mp hl).2⟩)
  have bound := card_le_card sub
  have sum := card_union_le (parityClasses a r) {i,j}
  have pair := card_insert_le i ({j} : Finset C)
  rw [card_singleton] at pair
  omega

/-- Every intermediate number of same-parity classes having the attainable parity occurs
on a proper coloring of the graph. The endpoint colorings can have arbitrary class sizes. -/
theorem interpolate_parity_classes (low : ∀ F : Finset V, F.Nonempty →
    ∃ x ∈ F, (F.filter (G.Adj x)).card < Fintype.card C)
    (a b : G.Coloring C) (r : Fin 2) (t : ℕ)
    (lo : (parityClasses a r).card ≤ t) (hi : t ≤ (parityClasses b r).card)
    (modulus : t % 2 = (parityClasses a r).card % 2) :
    ∃ c : G.Coloring C, (parityClasses c r).card = t := by
  have proper (c : G.Coloring C) : ProperOn G univ (fun v => c v) :=
    fun _ _ _ _ h => c.valid h
  have path := two_color_reconfiguration G low univ a b (proper a) (proper b)
  have pick (w : V → C) (hw : ProperOn G univ w) (cnt : (parityClasses w r).card = t) :
      ∃ c : G.Coloring C, (parityClasses c r).card = t :=
    ⟨Coloring.mk w (fun {x y} h => hw x (mem_univ _) y (mem_univ _) h),cnt⟩
  have travel {w : V → C} (walk : ReflTransGen (TwoColorMove G univ) (fun v => a v) w)
      (up : t ≤ (parityClasses w r).card) : ∃ c : G.Coloring C, (parityClasses c r).card = t := by
    induction walk with
    | refl => exact ⟨a,Nat.le_antisymm lo up⟩
    | @tail x y _ step ih =>
      by_cases good : t ≤ (parityClasses x r).card
      · exact ih good
      have jump := move_class_bound G step r
      have hx := parityClasses_card_mod x (fun v => a v) r
      have hy := parityClasses_card_mod y (fun v => a v) r
      change t % 2 = (parityClasses (fun v => a v) r).card % 2 at modulus
      exact pick y step.2.1 (by omega)
  exact travel path hi

end Counts

end Conformability
