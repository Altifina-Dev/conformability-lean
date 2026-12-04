import Conformability.TerminalSingletonTransfers
import Conformability.Exchange

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

theorem large_odd_of_free_singletons {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ l, sz c l % 2 = 0 → ∃ y ∈ F, c y ≠ l)
    {x z : V} (xz : x ≠ z) (none : ¬ G.Adj x z) (xf : x ∉ F) (zf : z ∉ F)
    (sx : sz c (c x)=1) (sz' : sz c (c z)=1) {i : Fin (D+1)} (large : 3 ≤ sz c i) :
    sz c i % 2 = 1 := by
  by_contra! h
  have he : sz c i % 2 = 0 := by omega
  obtain ⟨y,hy,_⟩ := support i he
  have cap := even_class_le_two_of_singletons c hc xz none sx sz' (sub hy)
    (fun e => xf (e ▸ hy)) (fun e => zf (e ▸ hy)) i he
  change sz c i ≤ 2 at cap
  omega

omit [DecidableRel G.Adj] in
private theorem only_vertex (c : G.Coloring (Fin (D+1))) {s v : V}
    (single : sz c (c s)=1) (same : c v=c s) : v=s := by
  classical
  apply card_le_one.mp single.le v (mem_filter.mpr ⟨mem_univ _,same⟩) s
    (mem_filter.mpr ⟨mem_univ _,rfl⟩)

private theorem few_opposite (c : G.Coloring (Fin (D+1))) {Y : Finset V}
    (hc : ExtremalSaturated Y c) (l : Fin (D+1)) (b : V) (sing : sz c (c b)=1)
    (big : 4 ≤ sz c l) (A : Finset V) (anti : ∀ a ∈ A, ¬ G.Adj a b) :
    (cls c l ∩ A).card ≤ 1 := by
  classical
  have diff : l ≠ c b := by intro e;rw [e] at big;omega
  have odd : sz c (c b)%2=1 := by rw [sing]
  have gap : sz c (c b)+evenClassIndicator (sz c (c b))+2 <
      sz c l+evenClassIndicator (sz c l) := by rw [sing];unfold evenClassIndicator;omega
  apply le_trans _ (nonneighbors_in_smaller_odd_class c hc diff odd gap)
  apply card_le_card
  intro v hv
  obtain ⟨vl,va⟩ := mem_inter.mp hv
  refine mem_filter.mpr ⟨mem_univ _,(mem_filter.mp vl).2,?_⟩
  intro w cw
  exact only_vertex c sing cw ▸ anti v va

/-- Each free class on the two anticomplete shores has at most three vertices.
It supplies one vertex nearly complete to the large class if it is odd,
and two such vertices if it is even. -/
theorem terminal_free_class_supply {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sub : F ⊆ Y)
    (support : ∀ j, sz c j % 2 = 0 → ∃ y ∈ F, c y ≠ j)
    (i l : Fin (D+1)) (large : 5 ≤ sz c i) (li : l ≠ i) (pos : 0 < sz c l)
    (A B : Finset V) (dis : Disjoint A B) (anti : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (ab : cls c l ⊆ A ∪ B) (free : Disjoint (cls c l) F)
    {x z : V} (xa : x ∈ A) (zb : z ∈ B) (xf : x ∉ F) (zf : z ∉ F)
    (sx : sz c (c x)=1) (sz' : sz c (c z)=1) :
    sz c l ≤ 3 ∧ 1+evenClassIndicator (sz c l) ≤
      ((cls c l).filter (fun v => sz c i ≤ (classNeighbors c v i).card+1)).card := by
  classical
  let C := cls c l
  let P := C ∩ A
  let Q := C ∩ B
  let Good (v : V) := sz c i ≤ (classNeighbors c v i).card+1
  let H := C.filter Good
  have splitC : P ∪ Q = C := by
    ext v
    simp only [P,Q,mem_union,mem_inter]
    grind
  have dt : Disjoint P Q := dis.mono inter_subset_right inter_subset_right
  have partition := card_union_of_disjoint dt
  rw [splitC] at partition
  have small : C.card ≤ 3 := by
    by_contra! big
    have sa := few_opposite c hc l z sz' big A (fun v va => anti v va z zb)
    have sb := few_opposite c hc l x sx big B (fun v vb e => anti x xa v vb e.symm)
    change P.card ≤ 1 at sa
    change Q.card ≤ 1 at sb
    omega
  have promote (v : V) (vc : v ∈ C) (b : V) (bf : b ∉ F) (sing : sz c (c b)=1)
      (replace : ∀ w ∈ C.erase v, ¬G.Adj b w) : Good v := by
    by_cases vb : v=b
    · exact vb ▸ singleton_source_neighbors c hc b large sing
    have bi : c b ≠ i := by intro e;rw [←e] at large;omega
    have cv := (mem_filter.mp vc).2
    exact promoted_source_neighbors c hc sub support large vb (Finset.disjoint_left.mp free vc) bf
      (cv ▸ li) bi sing (fun w cw wv => replace w (mem_erase.mpr
        ⟨wv,mem_filter.mpr ⟨mem_univ _,cw.trans cv⟩⟩))
  have from_side (v : V) (vc : v ∈ C) (side : C.erase v ⊆ A ∨ C.erase v ⊆ B) : v ∈ H := by
    apply mem_filter.mpr
    refine ⟨vc,?_⟩
    rcases side with a|b
    · exact promote v vc z zf sz' (fun w hw e => anti w (a hw) z zb e.symm)
    · exact promote v vc x xf sx (fun w hw => anti x xa w (b hw))
  have atMostOne (T : Finset V) (t : T.card ≤ 1) (tc : T ⊆ C) : T ⊆ A ∨ T ⊆ B := by
    by_cases ex : ∃ v ∈ T, v ∈ A
    · obtain ⟨v,hv,va⟩ := ex
      exact Or.inl (fun w hw => (card_le_one.mp t w hw v hv) ▸ va)
    · exact Or.inr (fun w hw => (mem_union.mp (ab (tc hw))).resolve_left (fun wa => ex ⟨w,hw,wa⟩))
  have whole (small₂ : C.card ≤ 2) : C ⊆ H := by
    intro v vc
    apply from_side v vc
    apply atMostOne _ _ (erase_subset _ _)
    have := card_erase_add_one vc
    omega
  have someH (R T : Finset V) (r : R.card ≤ 1) (un : R ∪ T = C)
      (side : T ⊆ A ∨ T ⊆ B) : H.Nonempty := by
    obtain ⟨v,hv,all⟩ : ∃ v ∈ C, R.erase v = ∅ := by
      by_cases em : R = ∅
      · obtain ⟨v,hv⟩ := card_pos.mp pos
        exact ⟨v,hv,by simp [em]⟩
      obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr em
      have e := card_erase_add_one hv
      exact ⟨v,un ▸ mem_union_left _ hv,card_eq_zero.mp (by omega)⟩
    have erase : C.erase v ⊆ T := by
      intro w hw
      obtain ⟨wv,wc⟩ := mem_erase.mp hw
      rw [←un] at wc
      exact (mem_union.mp wc).resolve_left (fun wr => by
        have := mem_erase.mpr ⟨wv,wr⟩
        rw [all] at this
        exact notMem_empty _ this)
    exact ⟨v,from_side v hv (side.imp (subset_trans erase) (subset_trans erase))⟩
  refine ⟨small,?_⟩
  change 1+evenClassIndicator C.card ≤ H.card
  change 0 < C.card at pos
  by_cases two : C.card ≤ 2
  · have allH := card_le_card (whole two)
    unfold evenClassIndicator
    omega
  have non : H.Nonempty := by
    by_cases p : P.card ≤ 1
    · exact someH P Q p splitC (Or.inr inter_subset_right)
    · exact someH Q P (by omega) (by rwa [union_comm]) (Or.inl inter_subset_right)
  have := card_pos.mpr non
  unfold evenClassIndicator
  omega

end Conformability
