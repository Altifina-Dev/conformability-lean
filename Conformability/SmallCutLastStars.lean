import Conformability.SmallCutRequestTable
import Conformability.IncidentPairColoring
import Conformability.PhysicalShoreDegrees

/-! Completing the actual uncolored twin stars in the small-missing-edge case of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V C : Type*} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C] (G : SimpleGraph V)

/-- The last centers have exactly A as their common neighborhood. A partial
coloring away from those centers extends to a total coloring if its remaining
requests have the row sizes and column bounds of §6 Step 2. -/
theorem finish_small_cut_stars (A Y : Finset V) (D : ℕ) (size : A.card=D) (num : Fintype.card C=D+1)
    (dis : Disjoint A Y) (twins : ∀ y ∈ Y, ∀ x, G.Adj y x ↔ x ∈ A)
    (old : (onShore G Yᶜ).Coloring C) (edges : (onShore G Yᶜ).lineGraph.Coloring C)
    (oldValid : ∀ (e : (onShore G Yᶜ).edgeSet) x, x ∈ e.val → old x ≠ edges e)
    (P : A → Finset C) (rows : ∀ a, (P a).card=Y.card)
    (cols : ∀ i, (univ.filter (fun a => i ∈ P a)).card ≤ Y.card)
    (avoidV : ∀ (x : A) (v : (Yᶜ : Finset V)), x.val=v.val → ∀ i ∈ P x, old v ≠ i)
    (avoidE : ∀ (x : A) (v : (Yᶜ : Finset V)), x.val=v.val → ∀ (e : (onShore G Yᶜ).edgeSet), v ∈ e.val →
      ∀ i ∈ P x, edges e ≠ i)
    (spareV : ∀ i, (univ.filter (fun a => i ∈ P a)).card < Y.card →
      ∀ (v : (Yᶜ : Finset V)), v.val ∈ A → old v ≠ i) : Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨tab,extra,injRow,injCol,permit,noExtra,spare⟩ :=
    small_cut_request_table (Y := Y) P (by simpa only [Fintype.card_coe,size] using num)
      (by simpa only [Fintype.card_coe] using rows) (by simpa only [Fintype.card_coe] using cols)
  have miss (v : V) (hv : v ∈ A) : v ∉ Y := fun h => Finset.disjoint_left.mp dis hv h
  let val (x : V) : C := if y : x ∈ Y then extra ⟨x,y⟩ else old ⟨x,mem_compl.mpr y⟩
  let vertex : G.Coloring C := Coloring.mk val (by
    intro x y adj
    by_cases h : x ∈ Y
    · have ha := (twins x h y).mp adj
      have hy := miss y ha
      simpa only [val,dite_eq_left h,dite_eq_right hy] using
        (spareV _ (by simpa only [Fintype.card_coe] using spare ⟨x,h⟩) ⟨y,mem_compl.mpr hy⟩ ha).symm
    · by_cases hy : y ∈ Y
      · have ha := (twins y hy x).mp adj.symm
        simpa only [val,dite_eq_right h,dite_eq_left hy] using
          spareV _ (by simpa only [Fintype.card_coe] using spare ⟨y,hy⟩) ⟨x,mem_compl.mpr h⟩ ha
      · simpa only [val,dite_eq_right h,dite_eq_right hy] using
          old.valid (show (onShore G Yᶜ).Adj ⟨x,mem_compl.mpr h⟩ ⟨y,mem_compl.mpr hy⟩ from adj))
  let oldEdge (x y : (Yᶜ : Finset V)) (h : G.Adj x.val y.val) : (onShore G Yᶜ).edgeSet := ⟨s(x,y),h⟩
  let entry (x y : V) (adj : G.Adj x y) := if hx : x ∈ Y then
    tab ⟨y,(twins x hx y).mp adj⟩ ⟨x,hx⟩ else if hy : y ∈ Y then
    tab ⟨x,(twins y hy x).mp adj.symm⟩ ⟨y,hy⟩ else
    edges (oldEdge ⟨x,mem_compl.mpr hx⟩ ⟨y,mem_compl.mpr hy⟩ adj)
  have sym (x y : V) (h : G.Adj x y) : entry x y h=entry y x h.symm := by
    by_cases hx : x ∈ Y
    · have hy := miss y ((twins x hx y).mp h)
      simp [entry,hx,hy]
    · by_cases hy : y ∈ Y
      · simp [entry,hx,hy]
      · simp only [entry,dite_eq_right hx,dite_eq_right hy]
        apply congrArg edges
        exact Subtype.ext Sym2.eq_swap
  have proper (x y z : V) (xy : G.Adj x y) (xz : G.Adj x z) :
      entry x y xy=entry x z xz → y=z := by
    intro eq
    by_cases hx : x ∈ Y
    · simp only [entry,dite_eq_left hx] at eq
      exact congrArg (fun a : A => a.val) (injCol _ eq)
    · by_cases hy : y ∈ Y <;> by_cases hz : z ∈ Y
      · simp only [entry,dite_eq_right hx,dite_eq_left hy,dite_eq_left hz] at eq
        exact congrArg (fun a : Y => a.val) (injRow _ eq)
      · have xa := (twins y hy x).mp xy.symm
        exact ((avoidE ⟨x,xa⟩ ⟨x,mem_compl.mpr hx⟩ rfl (oldEdge _ ⟨z,mem_compl.mpr hz⟩ xz)
          (Sym2.mem_iff.mpr (Or.inl rfl)) _ (permit _ ⟨y,hy⟩))
          (by simpa only [entry,dite_eq_right hx,dite_eq_left hy,dite_eq_right hz] using eq.symm)).elim
      · have xa := (twins z hz x).mp xz.symm
        exact ((avoidE ⟨x,xa⟩ ⟨x,mem_compl.mpr hx⟩ rfl (oldEdge _ ⟨y,mem_compl.mpr hy⟩ xy)
          (Sym2.mem_iff.mpr (Or.inl rfl)) _ (permit _ ⟨z,hz⟩))
          (by simpa only [entry,dite_eq_right hx,dite_eq_right hy,dite_eq_left hz] using eq)).elim
      · simp only [entry,dite_eq_right hx,dite_eq_right hy,dite_eq_right hz] at eq
        by_contra ne
        apply edges.valid (lineGraph_adj_iff_exists.mpr ⟨?_,⟨x,mem_compl.mpr hx⟩,
          Sym2.mem_iff.mpr (Or.inl rfl),Sym2.mem_iff.mpr (Or.inl rfl)⟩) eq
        intro same
        have h := congrArg (fun e : (onShore G Yᶜ).edgeSet => e.val) same
        have he : y=z ∨ x=z ∧ y=x := by simpa [oldEdge,Sym2.eq_iff] using h
        exact ne (he.elim id fun e => e.2.trans e.1)
  apply total_of_adjacent_pair_colors G D num vertex entry sym proper
  intro x y adj
  by_cases hx : x ∈ Y
  · have xa := (twins x hx y).mp adj
    simpa [vertex,Coloring.mk,val,entry,hx] using (noExtra ⟨y,xa⟩ ⟨x,hx⟩).symm
  · by_cases hy : y ∈ Y
    · have xa := (twins y hy x).mp adj.symm
      simpa [vertex,Coloring.mk,val,entry,hx,hy] using
        avoidV ⟨x,xa⟩ ⟨x,mem_compl.mpr hx⟩ rfl _ (permit _ ⟨y,hy⟩)
    · simpa [vertex,Coloring.mk,val,entry,hx,hy] using
        oldValid (oldEdge _ ⟨y,mem_compl.mpr hy⟩ adj) ⟨x,mem_compl.mpr hx⟩ (Sym2.mem_iff.mpr (Or.inl rfl))

end Conformability.BipartiteAuxiliary
