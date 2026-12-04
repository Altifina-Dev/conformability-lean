import Conformability.TwoColoredPieces

/-! Constructing an edge coloring from symmetric labels on adjacent ordered pairs. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V C : Type*} (G : SimpleGraph V)

theorem total_of_adjacent_pair_colors [Fintype C] (D : ℕ) (size : Fintype.card C=D+1) (vc : G.Coloring C)
    (entry : ∀ x y, G.Adj x y → C) (sym : ∀ x y (h : G.Adj x y), entry x y h=entry y x h.symm)
    (proper : ∀ x y z (xy : G.Adj x y) (xz : G.Adj x z), entry x y xy=entry x z xz → y=z)
    (valid : ∀ x y (h : G.Adj x y), vc x ≠ entry x y h) :
    Nonempty (TotalColoring G (D+1)) := by
  let defaultColor : C := Classical.choice (Fintype.card_pos_iff.mp (by omega))
  let p (x y : V) := if h : G.Adj x y then entry x y h else defaultColor
  have ps (x y : V) : p x y=p y x := by
    by_cases h : G.Adj x y
    · simpa [p,h,h.symm] using sym x y h
    · have h' : ¬G.Adj y x := fun a => h a.symm
      simp [p,h,h']
  let label := Sym2.lift ⟨p,fun x y => ps x y⟩
  let f : G.lineGraph.Coloring C := Coloring.mk (fun e => label e.val) (by
    intro e b adj eq
    obtain ⟨ne,x,xe,xb⟩ := lineGraph_adj_iff_exists.mp adj
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp xe
    obtain ⟨z,bz⟩ := Sym2.mem_iff_exists.mp xb
    have xy : G.Adj x y := by change s(x,y) ∈ G.edgeSet; rw [← ey]; exact e.property
    have xz : G.Adj x z := by change s(x,z) ∈ G.edgeSet; rw [← bz]; exact b.property
    change label e.val=label b.val at eq
    rw [ey,bz] at eq
    have yz := proper x y z xy xz (by simpa [label,p,xy,xz] using eq)
    exact ne (Subtype.ext (ey.trans (yz ▸ bz.symm))))
  apply total_on_color_type G (D+1) size vc f
  intro e x hx
  obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp hx
  have xy : G.Adj x y := by change s(x,y) ∈ G.edgeSet; rw [← ey]; exact e.property
  change vc x ≠ label e.val
  rw [ey]
  simpa [label,p,xy] using valid x y xy

end Conformability.BipartiteAuxiliary
