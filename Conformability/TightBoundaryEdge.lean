import Conformability.CappedListColoring
import Conformability.SparseBoundaryPairs

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E T C : Type*} [Fintype E] [Fintype T] [Fintype C]

omit [Fintype T] in
/-- At most one edge has more than half of the sum of the boundary size
and the maximum pairwise overlap among the edges meeting its ends. -/
theorem tight_boundary_unique (atEnds : T → Finset E) (d : ℕ)
    (overlap : ∀ i j, i ≠ j → ((atEnds i) ∩ (atEnds j)).card ≤ d)
    {i j : T} (hi : Fintype.card E+d < 2*(atEnds i).card)
    (hj : Fintype.card E+d < 2*(atEnds j).card) : i = j := by
  by_contra ne
  have union := ((atEnds i) ∪ (atEnds j)).card_le_univ
  have both := card_union_add_card_inter (atEnds i) (atEnds j)
  have := overlap i j ne
  omega

/-- Color the additional edges when the boundary is sparse. The only
edge with too few ordinary choices can take a globally unused label.
All other edges are colored under the actual adjacency constraints. -/
theorem color_near_sparse_boundary [Nonempty C] (H : SimpleGraph T)
    (c : E → C) (atEnds : T → Finset E) (d k : ℕ)
    (overlap : ∀ i j, i ≠ j → ((atEnds i) ∩ (atEnds j)).card ≤ d)
    (max : ∀ x, H.degree x ≤ k) (room : Fintype.card E+d+2*k+4 ≤ 2*Fintype.card C)
    (spare : ∃ a : C, ∀ e, c e ≠ a) :
    ∃ f : H.Coloring C, ∀ x, f x ∉ (atEnds x).image c := by
  classical
  by_cases tight : ∃ x, Fintype.card E+d < 2*(atEnds x).card
  · obtain ⟨x,hx⟩ := tight
    obtain ⟨a,unused⟩ := spare
    let row (y : T) := (insert a ((atEnds y).image c))ᶜ
    let A := {y : T // y ≠ x}
    let K := H.comap (fun y : A => y.val)
    have deg (y : A) : K.degree y ≤ H.degree y.val := by
      rw [← K.card_neighborSet_eq_degree,← H.card_neighborSet_eq_degree]
      let inj (z : K.neighborSet y) : H.neighborSet y.val := ⟨z.val.val,z.property⟩
      exact Fintype.card_le_of_injective inj (fun u v h => Subtype.ext (Subtype.ext
        (congrArg (fun w : H.neighborSet y.val => w.val) h)))
    have capacity (y : A) : K.degree y+1 ≤ (row y.val).card := by
      have small : 2*(atEnds y.val).card ≤ Fintype.card E+d := le_of_not_gt (fun h =>
        y.property (tight_boundary_unique atEnds d overlap h hx))
      have count := card_insert_le a ((atEnds y.val).image c)
      have few := card_image_le (f := c) (s := atEnds y.val)
      have degree := (deg y).trans (max y.val)
      simp only [row,card_compl]; omega
    obtain ⟨g,hg,_⟩ := list_coloring_with_cap K (fun y => row y.val) 1 (Fintype.card A) capacity (by simp)
    let f (y : T) := if h : y = x then a else g ⟨y,h⟩
    have oth {y : T} (h : y ≠ x) : f y = g ⟨y,h⟩ := dite_eq_right h
    have avoids (y : A) : g y ≠ a ∧ g y ∉ (atEnds y.val).image c := by
      have h := mem_compl.mp (hg y)
      simpa only [mem_insert,not_or] using h
    refine ⟨Coloring.mk (G := H) f (by
      intro y z adj eq
      by_cases yx : y = x
      · subst y
        have zx := adj.ne.symm
        exact (avoids ⟨z,zx⟩).1 (by simpa [f,zx] using eq.symm)
      by_cases zx : z = x
      · subst z
        exact (avoids ⟨y,yx⟩).1 (by simpa [f,yx] using eq)
      exact g.valid (show K.Adj ⟨y,yx⟩ ⟨z,zx⟩ from adj) (by rwa [oth yx,oth zx] at eq)),?_⟩
    intro y
    change f y ∉ _
    by_cases h : y = x
    · subst y
      simp only [f,dite_eq_left rfl]
      rintro bad
      obtain ⟨e,_,eq⟩ := mem_image.mp bad
      exact unused e eq
    · rw [oth h]; exact (avoids ⟨y,h⟩).2
  · let row (y : T) := ((atEnds y).image c)ᶜ
    have capacity (y : T) : H.degree y+1 ≤ (row y).card := by
      have small : 2*(atEnds y).card ≤ Fintype.card E+d := le_of_not_gt (fun h => tight ⟨y,h⟩)
      have few := card_image_le (f := c) (s := atEnds y)
      have := max y
      simp only [row,card_compl]; omega
    obtain ⟨f,hf,_⟩ := list_coloring_with_cap H row 1 (Fintype.card T) capacity (by simp)
    exact ⟨f,fun x => mem_compl.mp (hf x)⟩

end Conformability
