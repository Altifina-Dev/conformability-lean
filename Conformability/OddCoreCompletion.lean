import Conformability.OddCorePreparation
import Overfull.Palettes

/-! Exact inner palettes and gluing for the odd-core preparation of Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {S U : Type*} [Fintype S] [Fintype U]
variable {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ}

noncomputable def OddCorePreparation.palette (p : OddCorePreparation G D) (s : S) :
    Finset (Fin (D+1)) := (insert (p.inner s) (coreOmissions p.boundary s))ᶜ

/-- Every remaining palette has the inner degree as its size, and every color is
requested at an even number of vertices of the odd core. -/
theorem OddCorePreparation.palette_counts (p : OddCorePreparation G D)
    (cap : ∀ s, (shoreGraph G).degree s ≤ D) (odd : Odd (Fintype.card S)) :
    (∀ s, (p.palette s).card = (shoreGraph G).degree s) ∧
      ∀ i, Even ((univ.filter (fun s => i ∈ p.palette s)).card) := by
  classical
  constructor
  · intro s
    rw [palette,card_compl,card_insert_of_notMem (p.omissions.avoids s),p.omissions.row,
      Fintype.card_fin]
    have := cap s
    omega
  intro i
  let A := univ.filter (fun s => p.inner s = i)
  let B := univ.filter (fun s => i ∈ coreOmissions p.boundary s)
  have dis : Disjoint A B := by
    refine disjoint_left.mpr fun s ha hb => ?_
    exact p.omissions.avoids s ((mem_filter.mp ha).2.symm ▸ (mem_filter.mp hb).2)
  have req : univ.filter (fun s => i ∈ p.palette s) = (A ∪ B)ᶜ := by
    ext s
    simp [A,B,palette,eq_comm]
  rw [req,card_compl,card_union_of_disjoint dis]
  have h := p.omissions.column i
  change B.card = 1 - A.card % 2 at h
  have bound := card_le_univ (A ∪ B)
  rw [card_union_of_disjoint dis] at bound
  obtain ⟨k,hk⟩ := odd
  rw [Nat.even_iff]
  omega

private theorem total_of_incident_labels {V : Type*} {H : SimpleGraph V} {k : ℕ}
    (vertex : H.Coloring (Fin (k+1))) (f : ∀ x y, H.Adj x y → Fin (k+1))
    (symm : ∀ x y h, f x y h = f y x h.symm)
    (proper : ∀ x y z h h', f x y h = f x z h' → y = z)
    (avoids : ∀ x y h, vertex x ≠ f x y h) : Nonempty (TotalColoring H (k+1)) := by
  classical
  let fn (x y : V) := if h : H.Adj x y then f x y h else 0
  have symmetric (x y : V) : fn x y = fn y x := by
    by_cases h : H.Adj x y
    · simpa [fn,h,h.symm] using symm x y h
    · simp [fn,h,show ¬ H.Adj y x from fun a => h a.symm]
  let label : Sym2 V → Fin (k+1) := Sym2.lift ⟨fn,symmetric⟩
  have value (x y : V) (h : H.Adj x y) : label s(x,y) = f x y h := by
    change fn x y = _
    simp [fn,h]
  let edge : H.lineGraph.Coloring (Fin (k+1)) := Coloring.mk (fun e => label e.val) (by
    intro e g adj eq
    obtain ⟨ne,x,xe,xg⟩ := lineGraph_adj_iff_exists.mp adj
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp xe
    obtain ⟨z,gz⟩ := Sym2.mem_iff_exists.mp xg
    have xy : s(x,y) ∈ H.edgeSet := ey ▸ e.property
    have xz : s(x,z) ∈ H.edgeSet := gz ▸ g.property
    change label e.val = label g.val at eq
    rw [ey,gz,value x y xy,value x z xz] at eq
    have yz := proper x y z xy xz eq
    exact ne (Subtype.ext (ey.trans (yz ▸ gz.symm))))
  refine ⟨⟨vertex,edge,?_⟩⟩
  intro e x hx
  obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp hx
  have h : s(x,y) ∈ H.edgeSet := ey ▸ e.property
  change vertex x ≠ label e.val
  rw [ey,value x y h]
  exact avoids x y h

/-- A realizing coloring of the inner graph completes the preparation to a total
coloring of the original graph on both shores. -/
theorem OddCorePreparation.complete (p : OddCorePreparation G D)
    (innerEdges : (shoreGraph G).lineGraph.Coloring (Fin (D+1)))
    (realizes : Overfull.Realizes (shoreGraph G) (fun s => (p.palette s : Set (Fin (D+1))))
      innerEdges) : Nonempty (TotalColoring G (D+1)) := by
  classical
  let inward (s t : S) (h : (shoreGraph G).Adj s t) := innerEdges ⟨s(s,t),h⟩
  let crossing (s : S) (u : U) (h : G.Adj (.inl s) (.inr u)) :=
    p.boundary (.inl ⟨(s,u),h⟩)
  let label (x y : S ⊕ U) (h : G.Adj x y) : Fin (D+1) := match x,y with
    | .inl s,.inl t => inward s t h
    | .inl s,.inr u => crossing s u h
    | .inr u,.inl s => crossing s u h.symm
    | .inr u,.inr v => p.exterior u v
  have imem (s t) (h : (shoreGraph G).Adj s t) : inward s t h ∈ p.palette s :=
    (realizes s _).mpr ⟨⟨s(s,t),h⟩,Sym2.mem_mk_left _ _,rfl⟩
  have cmem (s u) (h : G.Adj (.inl s) (.inr u)) : crossing s u h ∈ coreOmissions p.boundary s :=
    mem_image.mpr ⟨.inl ⟨(s,u),h⟩,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩
  have different (s t u) (h : (shoreGraph G).Adj s t) (h' : G.Adj (.inl s) (.inr u)) :
      inward s t h ≠ crossing s u h' := by
    intro eq
    have a := mem_compl.mp (imem s t h)
    exact a (mem_insert_of_mem (eq ▸ cmem s u h'))
  have diffout (s u v) (h : G.Adj (.inl s) (.inr u)) :
      crossing s u h ≠ p.exterior u v := fun eq =>
    p.exteriorOdd u v (eq ▸ p.assignment.mem (.inl ⟨(s,u),h⟩))
  apply total_of_incident_labels p.col label
  · intro x y h
    cases x with
    | inl s =>
      cases y with
      | inl t =>
        change innerEdges _ = innerEdges _
        exact congrArg innerEdges (Subtype.ext (Sym2.eq_swap : s(s,t) = s(t,s)))
      | inr u => rfl
    | inr u =>
      cases y with
      | inl s => rfl
      | inr v => exact p.exteriorSymm u v
  · intro x y z h h' eq
    cases x with
    | inl s =>
      cases y with
      | inl t =>
        cases z with
        | inl t' =>
          by_contra ne
          have neq : (⟨s(s,t),h⟩ : (shoreGraph G).edgeSet) ≠ ⟨s(s,t'),h'⟩ := by
            intro same
            have val := congrArg Subtype.val same
            have ors : t = t' ∨ s = t' ∧ t = s := by simpa using val
            have tt : t = t' := ors.elim id fun z => z.2.trans z.1
            exact ne (tt ▸ rfl)
          exact innerEdges.valid (lineGraph_adj_iff_exists.mpr
            ⟨neq,s,Sym2.mem_mk_left _ _,Sym2.mem_mk_left _ _⟩) eq
        | inr u => exact False.elim (different s t u h h' eq)
      | inr u =>
        cases z with
        | inl t => exact False.elim (different s t u h' h eq.symm)
        | inr v =>
          have pairs := Sum.inl.inj (p.assignment.inj eq)
          exact congrArg Sum.inr (congrArg Prod.snd (congrArg Subtype.val pairs))
    | inr u =>
      cases y with
      | inl s =>
        cases z with
        | inl t =>
          have pairs := Sum.inl.inj (p.assignment.inj eq)
          exact congrArg Sum.inl (congrArg Prod.fst (congrArg Subtype.val pairs))
        | inr v => exact False.elim (diffout s u v h.symm eq)
      | inr v =>
        cases z with
        | inl s => exact False.elim (diffout s u v h'.symm eq.symm)
        | inr w => exact congrArg Sum.inr (p.exteriorProper u eq)
  · intro x y h
    cases x with
    | inl s =>
      rw [p.agrees]
      cases y with
      | inl t =>
        intro eq
        have he : inward s t h = p.inner s := eq.symm
        exact mem_compl.mp (imem s t h) (mem_insert.mpr (.inl he))
      | inr u => exact (p.assignment.proper (.inl ⟨(s,u),h⟩)).symm
    | inr u =>
      cases y with
      | inl s => exact (p.boundaryOuterProper ⟨(s,u),h.symm⟩).symm
      | inr v => exact (p.exteriorVertex u v).symm

end Conformability
