import Conformability.ColorInterpolation
import Conformability.Maximal
import Conformability.Pairs

/-! Producing the supplied extremal coloring for the odd-core preparation. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private move_class_bound from Conformability.ColorInterpolation
open private tally from Conformability.Pairs

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Lexicographic minimization is possible as soon as one supported saturation exists. -/
theorem extremal_of_saturation {Y : Finset V} (base : G.Coloring (Fin (D+1)))
    (sat : SaturatedSupported Y base) : ∃ c : G.Coloring (Fin (D+1)), ExtremalSaturated Y c := by
  classical
  let score (k : ℕ) := ∃ c : G.Coloring (Fin (D+1)), SaturatedSupported Y c ∧ augmentedPotential c = k
  have good : ∃ k, score k := ⟨_,base,sat,rfl⟩
  obtain ⟨first,hfirst,eqFirst⟩ := Nat.find_spec good
  let tie (k : ℕ) := ∃ c : G.Coloring (Fin (D+1)), SaturatedSupported Y c ∧
    augmentedPotential c = Nat.find good ∧ emptyClassCount c = k
  have avail : ∃ k, tie k := ⟨_,first,hfirst,eqFirst,rfl⟩
  obtain ⟨c,hc,pot,emp⟩ := Nat.find_spec avail
  refine ⟨c,hc,fun c' h' => ⟨?_,?_⟩⟩
  · rw [pot]
    exact Nat.find_min' good ⟨c',h',rfl⟩
  · intro eq
    rw [emp]
    exact Nat.find_min' avail ⟨c',h',eq.symm.trans pot,rfl⟩

private theorem parity_finite_labels (c : V → Fin (D+1)) (r : Fin 2) :
    parityClasses c r = univ.filter (fun i => colorClassSize c i % 2 = r.val) := by
  ext i
  have align := filter_congr_decidable univ (fun v => c v = i) (fun _ => Classical.propDecidable _)
  have num := congrArg (fun T : Finset V => T.card % 2) align
  constructor
  · intro hi
    exact mem_filter.mpr ⟨mem_univ _,num.symm.trans (mem_filter.mp hi).2⟩
  · intro hi
    exact mem_filter.mpr ⟨mem_univ _,num.trans (mem_filter.mp hi).2⟩

private theorem even_tally (c : V → Fin (D+1)) :
    (parityClasses c 0).card = ∑ i, evenClassIndicator (colorClassSize c i) := by
  rw [parity_finite_labels,card_filter]
  apply sum_congr rfl
  intro i _
  simp only [Fin.val_zero,evenClassIndicator]
  split <;> omega

private theorem opposite_tally (odd : Odd (Fintype.card V)) (c : V → Fin (D+1)) :
    oppositeParityCount c = (parityClasses c 0).card := by
  obtain ⟨t,ht⟩ := odd
  rw [parity_finite_labels]
  apply congrArg Finset.card
  ext i
  simp only [mem_filter,mem_univ,true_and,Fin.val_zero]
  omega

private theorem starting_coloring (c : G.Coloring (Fin (D+1))) (cap : ∀ z, G.degree z ≤ D)
    {x y : V} (xy : x ≠ y) (dx : G.degree x < D) (odd : Odd (Fintype.card V))
    (small : oppositeParityCount c ≤ deficiency G D) :
    ((parityClasses c 0).card = deficiency G D ∧ colorClassSize (fun v => c v) (c x) % 2 = 1) ∨
    ∃ c' : G.Coloring (Fin (D+1)), c' x ≠ c' y ∧ (parityClasses c' 0).card ≤ deficiency G D := by
  classical
  rw [opposite_tally odd] at small
  by_cases diff : c x ≠ c y
  · exact .inr ⟨c,diff,small⟩
  have same := not_ne_iff.mp diff
  by_cases easy : (parityClasses c 0).card = deficiency G D ∧
      colorClassSize (fun v => c v) (c x) % 2 = 1
  · exact .inl easy
  let N := G.neighborFinset x
  have room : (insert (c x) (N.image c)).card < (univ : Finset (Fin (D+1))).card := by
    have h := card_insert_le (c x) (N.image c)
    have nh : (N.image c).card ≤ G.degree x := card_image_le
    simpa only [card_univ,Fintype.card_fin] using (show (insert (c x) (N.image c)).card < D+1 by omega)
  obtain ⟨j,_,free⟩ := exists_mem_notMem_of_card_lt_card room
  have ji : j ≠ c x := fun eq => free (mem_insert.mpr (.inl eq))
  let f (z : V) := if z = x then j else c z
  have good (z : V) (hz : G.Adj x z) : j ≠ c z := fun eq =>
    free (mem_insert_of_mem (mem_image.mpr ⟨z,(G.mem_neighborFinset x z).mpr hz,eq.symm⟩))
  let c' : G.Coloring (Fin (D+1)) := Coloring.mk f (by
    intro u v huv
    by_cases ux : u = x
    · subst u; simpa [f,huv.ne.symm] using good v huv
    by_cases vx : v = x
    · subst v; simpa [f,huv.ne] using (good u huv.symm).symm
    simpa [f,ux,vx] using c.valid huv)
  have val (z : V) : c' z = if z = x then j else c z := rfl
  refine .inr ⟨c',by simpa [val,xy.symm,← same] using ji,?_⟩
  by_cases eqCount : (parityClasses c 0).card = deficiency G D
  · have sourceEven : colorClassSize (fun v => c v) (c x) % 2 = 0 := by
      by_contra hn
      exact easy ⟨eqCount,by omega⟩
    let A := univ.filter (fun v => c v = c x)
    have original : c x ∈ parityClasses c 0 := by simpa [parity_finite_labels] using sourceEven
    have atOld : univ.filter (fun v => c' v = c x) = A.erase x := by
      ext z
      by_cases zx : z = x <;> simp [val,zx,ji,A]
    have xmem : x ∈ A := by simp [A]
    have sub : parityClasses c' 0 ⊆ insert j ((parityClasses c 0).erase (c x)) := by
      intro l hl
      by_cases lj : l = j
      · exact mem_insert.mpr (.inl lj)
      rw [parity_finite_labels] at hl
      have how := (mem_filter.mp hl).2
      simp only [Fin.val_zero,colorClassSize] at how
      have lx : l ≠ c x := by
        rintro rfl
        rw [atOld,card_erase_of_mem xmem] at how
        have pos := card_pos.mpr (show A.Nonempty from ⟨x,xmem⟩)
        change A.card % 2 = 0 at sourceEven
        omega
      have sameClass : univ.filter (fun v => c' v = l) = univ.filter (fun v => c v = l) := by
        ext z
        by_cases zx : z = x <;> simp [val,zx,Ne.symm lj,lx.symm]
      apply mem_insert_of_mem
      apply mem_erase.mpr
      refine ⟨lx,?_⟩
      rw [parity_finite_labels]
      apply mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      simp only [colorClassSize,Fin.val_zero]
      rw [← sameClass]
      exact how
    have h := (card_le_card sub).trans (card_insert_le _ _)
    rw [card_erase_of_mem original] at h
    have pos := card_pos.mpr (show (parityClasses c 0).Nonempty from ⟨_,original⟩)
    omega
  · have move : TwoColorMove G univ (fun z => c z) (fun z => c' z) := by
      refine ⟨fun _ _ _ _ h => c.valid h,fun _ _ _ _ h => c'.valid h,c x,j,?_⟩
      intro z _
      by_cases zx : z = x
      · subst z; exact .inr ⟨.inl rfl,.inr (by simp [val])⟩
      · exact .inl (by simp [val,zx])
    have jump := move_class_bound G move 0
    have parity := oppositeParityCount_mod_two G cap (fun z => c z)
    rw [opposite_tally odd] at parity
    change (parityClasses c 0).card % 2 = deficiency G D % 2 at parity
    change (parityClasses c' 0).card ≤ (parityClasses c 0).card + 2 at jump
    omega

/-- If two deficient vertices are available, conformability alone gives a saturated
extremal coloring supported on them. The added edge between them prevents either even
class from containing both during interpolation. -/
theorem extremal_saturation_two_deficient (G : SimpleGraph V)
    (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (odd : Odd (Fintype.card V))
    (room : D+1+deficiency G D ≤ Fintype.card V) (order : Fintype.card V + 1 ≤ 2*D)
    (conf : Conformable G D) (Y : Finset V) {x y : V} (xy : x ≠ y)
    (hx : x ∈ Y) (hy : y ∈ Y) (dx : G.degree x < D) (dy : G.degree y < D) :
    ∃ c : G.Coloring (Fin (D+1)), ExtremalSaturated Y c := by
  classical
  obtain ⟨start,small⟩ := conf
  rcases starting_coloring start cap xy dx odd small with ⟨count,cx⟩ | ⟨c,diff,clow⟩
  · apply extremal_of_saturation start
    refine ⟨(even_tally start).symm.trans count,?_⟩
    intro l hl
    refine ⟨x,hx,?_⟩
    intro eq
    rw [← eq] at hl
    change colorClassSize (fun v => start v) (start x) % 2 = 0 at hl
    omega
  let H := G ⊔ edge x y
  have bound : ∀ v, H.degree v ≤ D := bounded_after_addition G cap xy dx dy
  let lo : H.Coloring (Fin (D+1)) := Coloring.mk c (by
    intro u v h
    rcases h with old | new
    · exact c.valid old
    rw [edge_adj] at new
    rcases new.1 with h | h
    · simpa only [h.1,h.2] using diff
    · simpa only [h.1,h.2] using diff.symm)
  obtain ⟨hi,pairs,_,_,_⟩ := pairSingletonColoring H (k := D+1) (by omega)
    (fun v => by have := bound v; omega) (by omega)
  have many : deficiency G D ≤ (parityClasses hi 0).card := by
    have sub : univ.filter (fun i => (univ.filter (fun v => hi v = i)).card = 2) ⊆
        parityClasses hi 0 := by
      intro l hl
      rw [parity_finite_labels]
      exact mem_filter.mpr ⟨mem_univ _,by simp only [colorClassSize,(mem_filter.mp hl).2]; decide⟩
    have h := card_le_card sub
    have two : classesOfSize hi 2 =
        (univ.filter (fun i => (univ.filter (fun v => hi v = i)).card = 2)).card := by
      unfold classesOfSize tally
      apply congrArg Finset.card
      ext i
      simp only [mem_filter,mem_univ,true_and]
      rw [filter_congr_decidable univ (fun v => hi v = i) (fun _ => Classical.propDecidable _)]
    rw [← two] at h
    omega
  have low (F : Finset V) (v : V) (dec : DecidablePred (H.Adj v)) :
      (@Finset.filter _ (H.Adj v) dec F).card < Fintype.card (Fin (D+1)) := by
    have sub : @Finset.filter _ (H.Adj v) dec F ⊆ H.neighborFinset v := fun w hw =>
      (H.mem_neighborFinset v w).mpr (mem_filter.mp hw).2
    have count : (@Finset.filter _ (H.Adj v) dec F).card ≤ H.degree v := card_le_card sub
    simp only [Fintype.card_fin]; have := bound v; omega
  have parity := oppositeParityCount_mod_two G cap (fun v => c v)
  rw [opposite_tally odd] at parity
  obtain ⟨d,target⟩ := interpolate_parity_classes H (C := Fin (D+1))
    (fun F ne => ⟨ne.choose,ne.choose_spec,low F ne.choose _⟩)
    lo hi 0 (deficiency G D) clow many parity.symm
  let out : G.Coloring (Fin (D+1)) := Coloring.mk d (fun h => d.valid (show H.Adj _ _ from Or.inl h))
  have edgeXY : H.Adj x y := Or.inr (by rw [edge_adj]; exact ⟨.inl ⟨rfl,rfl⟩,xy⟩)
  apply extremal_of_saturation out
  refine ⟨(even_tally out).symm.trans target,?_⟩
  intro l _
  by_cases xl : out x = l
  · exact ⟨y,hy,fun eq => d.valid edgeXY (xl.trans eq.symm)⟩
  · exact ⟨x,hx,xl⟩

end Conformability
