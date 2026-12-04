import Conformability.ResidualStarPalettes
import Overfull.Palettes

/-! Combining a prescribed star coloring with a coloring of the surviving graph. -/

namespace Conformability.ListEdgeColoring

open Finset SimpleGraph
open scoped Classical

variable {V C : Type*} [Fintype V] {G : SimpleGraph V} {P : V → Finset C}

/-- Convert a proper line-graph coloring allowed at every endpoint into symmetric
labels on adjacent pairs. -/
noncomputable def ofLineGraph [Nonempty C] (f : G.lineGraph.Coloring C)
    (allowed : ∀ x y (h : G.Adj x y), f ⟨s(x,y),h⟩ ∈ P x) : ListEdgeColoring G P := by
  classical
  let g (x y : V) := if h : G.Adj x y then f ⟨s(x,y),h⟩ else Classical.arbitrary C
  have hit {x y : V} (h : G.Adj x y) : g x y = f ⟨s(x,y),h⟩ := by simp [g,h]
  refine ⟨g,?_,?_,fun x y h => (hit h).symm ▸ allowed x y h⟩
  · intro x y
    by_cases h : G.Adj x y
    · rw [hit h,hit h.symm]
      exact congrArg f (Subtype.ext Sym2.eq_swap)
    · have h' : ¬ G.Adj y x := fun a => h a.symm
      simp [g,h,h']
  · intro x y z xy xz eq
    rw [hit xy,hit xz] at eq
    by_contra ne
    apply f.valid (lineGraph_adj_iff_exists.mpr ⟨?_,x,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩) eq
    intro same
    have v := congrArg Subtype.val same
    have split : y = z ∨ x = z ∧ y = x := by simpa using v
    exact ne (split.elim id fun o => o.2.trans o.1)

/-- Reassemble the colored stars and the complement, retaining the supplied colors
on all edges incident to a center. -/
theorem glue_stars {U : Finset V} (p : ListEdgeColoring (touchingCenters G U) P)
    (q : ListEdgeColoring (afterStars G U) (fun x => p.free x.val)) :
    ∃ f : ListEdgeColoring G P, ∀ x y, (touchingCenters G U).Adj x y → f.label x y = p.label x y := by
  classical
  let K := touchingCenters G U
  let g (x y : V) := if h : x ∉ U ∧ y ∉ U then q.label
    ⟨x,mem_compl.mpr h.1⟩ ⟨y,mem_compl.mpr h.2⟩ else p.label x y
  have old {x y : V} (h : K.Adj x y) : g x y = p.label x y := by
    have no : ¬(x ∉ U ∧ y ∉ U) := fun b => h.2.elim b.1 b.2
    simp [g,no]
  have fresh {x y : V} (xy : G.Adj x y) (nk : ¬K.Adj x y) : g x y ∈ p.free x := by
    have away : x ∉ U ∧ y ∉ U := ⟨fun h => nk ⟨xy,.inl h⟩,fun h => nk ⟨xy,.inr h⟩⟩
    have use := q.permitted ⟨x,mem_compl.mpr away.1⟩ ⟨y,mem_compl.mpr away.2⟩ xy
    simpa [g,away] using use
  refine ⟨⟨g,?_,?_,?_⟩,fun _ _ h => old h⟩
  · intro x y
    by_cases h : x ∉ U ∧ y ∉ U
    · simp only [g,dite_eq_left h,dite_eq_left h.symm]
      exact q.symm _ _
    · have back : ¬(y ∉ U ∧ x ∉ U) := fun a => h a.symm
      simp only [g,dite_eq_right h,dite_eq_right back,p.symm x y]
  · intro x y z xy xz eq
    by_cases ky : K.Adj x y <;> by_cases kz : K.Adj x z
    · exact p.proper _ _ _ ky kz (by rwa [old ky,old kz] at eq)
    · exact False.elim ((mem_sdiff.mp (fresh xz kz)).2 (eq ▸ (old ky).symm ▸ p.old_in_used ky))
    · exact False.elim ((mem_sdiff.mp (fresh xy ky)).2 (eq.symm ▸ (old kz).symm ▸ p.old_in_used kz))
    · have nx : x ∉ U := fun h => ky ⟨xy,.inl h⟩
      have ny : y ∉ U := fun h => ky ⟨xy,.inr h⟩
      have nz : z ∉ U := fun h => kz ⟨xz,.inr h⟩
      exact congrArg Subtype.val (q.proper ⟨x,mem_compl.mpr nx⟩ ⟨y,mem_compl.mpr ny⟩
        ⟨z,mem_compl.mpr nz⟩ xy xz (by simpa [g,nx,ny,nz] using eq))
  · intro x y xy
    by_cases k : K.Adj x y
    · exact (old k).symm ▸ p.permitted _ _ k
    · exact (mem_sdiff.mp (fresh xy k)).1

/-- A degree-sized list is fully realized once every edge has an allowed color. -/
theorem realizes (p : ListEdgeColoring G P) (size : ∀ x, (P x).card = G.degree x) :
    ∃ f : G.lineGraph.Coloring C, Overfull.Realizes G (fun x => (P x : Set C)) f := by
  classical
  let color : Sym2 V → C := Sym2.lift ⟨p.label,p.symm⟩
  let f : G.lineGraph.Coloring C := Coloring.mk (fun e => color e.val) (by
    intro e g adj eq
    obtain ⟨ne,x,hx,hy⟩ := lineGraph_adj_iff_exists.mp adj
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨z,gz⟩ := Sym2.mem_iff_exists.mp hy
    have xy : s(x,y) ∈ G.edgeSet := ey ▸ e.property
    have xz : s(x,z) ∈ G.edgeSet := gz ▸ g.property
    change color e.val = color g.val at eq
    rw [ey,gz] at eq
    have yz : y = z := p.proper x y z xy xz eq
    exact ne (Subtype.ext (ey.trans (yz ▸ gz.symm))))
  refine ⟨f,fun x c => ?_⟩
  have all : p.used x = P x := eq_of_subset_of_card_le (p.used_subset x) ((size x).trans (p.used_card x).symm).le
  constructor
  · intro hc
    obtain ⟨w,hw,hcol⟩ := mem_image.mp (show c ∈ p.used x from all.symm ▸ hc)
    exact ⟨⟨s(x,w),(G.mem_neighborFinset x w).mp hw⟩,Sym2.mem_mk_left _ _,hcol⟩
  · rintro ⟨e,he,rfl⟩
    obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp he
    have xw : s(x,w) ∈ G.edgeSet := eq ▸ e.property
    change color e.val ∈ P x
    rw [eq]
    exact p.permitted _ _ xw

end Conformability.ListEdgeColoring
