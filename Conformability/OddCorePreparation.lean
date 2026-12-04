import Conformability.OddCoreBoundary
import Conformability.OddCoreExterior
import Conformability.Exchange

/-! Boundary preparation of an extremal odd core, Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {S U : Type*} [Fintype S] [Fintype U]

/-- The induced inner graph in a graph presented on the two shores. -/
abbrev shoreGraph (G : SimpleGraph (S ⊕ U)) := G.comap (Sum.inl : S → S ⊕ U)

/-- A distinct private leaf for each unit of ambient deficiency at an inner vertex. -/
abbrev CorePrivateLeaf (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ) :=
  (s : S) × Fin (D - G.degree (.inl s))

abbrev CoreBoundaryEdge (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ) :=
  BoundaryWithLeaves G (CorePrivateLeaf G D)

def coreBoundaryInner {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ}
    (e : CoreBoundaryEdge G D) : S := boundaryInner Sigma.fst e

private theorem splitDegree (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (s : S) :
    G.degree (.inl s) = (shoreGraph G).degree s +
      Fintype.card {u : U // G.Adj (.inl s) (.inr u)} := by
  have split := Fintype.card_congr (Equiv.subtypeSum (p := G.Adj (.inl s)))
  rw [Fintype.card_sum] at split
  rw [← G.card_neighborSet_eq_degree,← (shoreGraph G).card_neighborSet_eq_degree]
  calc _ = Fintype.card {z // G.Adj (.inl s) z} := Fintype.card_congr (Equiv.refl _)
       _ = _ := split
       _ = _ := congrArg (· + Fintype.card {u : U // G.Adj (.inl s) (.inr u)})
         (Fintype.card_congr (Equiv.refl _))

private def fiberEquiv (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ) (s : S) :
    {e : CoreBoundaryEdge G D // coreBoundaryInner e = s} ≃
    {u : U // G.Adj (.inl s) (.inr u)} ⊕ Fin (D-G.degree (.inl s)) where
  toFun := by
    rintro ⟨e,he⟩
    rcases e with ⟨⟨t,u⟩,ad⟩ | ⟨t,k⟩ <;> change t = s at he <;> subst t
    · exact .inl ⟨u,ad⟩
    · exact .inr k
  invFun := by
    rintro (⟨u,ad⟩ | k)
    · exact ⟨.inl ⟨(s,u),ad⟩,rfl⟩
    · exact ⟨.inr ⟨s,k⟩,rfl⟩
  left_inv := by
    rintro ⟨e,he⟩
    rcases e with ⟨⟨t,u⟩,ad⟩ | ⟨t,k⟩ <;> change t = s at he <;> subst t <;> rfl
  right_inv := by rintro (⟨u,h⟩ | k) <;> rfl

/-- The actual cut and private edges at an inner vertex account for exactly its
deficiency inside the core. -/
theorem coreBoundary_fiber_card (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj]
    {D : ℕ} (cap : ∀ v, G.degree v ≤ D) (s : S) :
    (univ.filter (fun e : CoreBoundaryEdge G D => coreBoundaryInner e = s)).card =
      D - (shoreGraph G).degree s := by
  have h := Fintype.card_congr (fiberEquiv G D s)
  rw [Fintype.card_subtype,Fintype.card_sum,Fintype.card_fin] at h
  have := splitDegree G s
  have := cap (.inl s)
  omega

noncomputable def coreOmissions {G : SimpleGraph (S ⊕ U)} [DecidableRel G.Adj] {D : ℕ}
    (label : CoreBoundaryEdge G D → Fin (D+1)) (s : S) :=
  (univ.filter (fun e : CoreBoundaryEdge G D => coreBoundaryInner e = s)).image label

noncomputable def coreEvenColors {G : SimpleGraph (S ⊕ U)} {D : ℕ}
    (c : (shoreGraph G).Coloring (Fin (D+1))) :=
  univ.filter fun i => colorClassSize (fun v => c v) i % 2 = 0

noncomputable def coreDeficient (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ) :=
  univ.filter fun s => (shoreGraph G).degree s < D

/-- The data supplied by the preparation, including the boundary labels which induce the
legal omissions. Exterior edge labels are symmetric and proper even on the complete exterior. -/
structure OddCorePreparation (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj] (D : ℕ) where
  inner : (shoreGraph G).Coloring (Fin (D+1))
  extremal : ExtremalSaturated (coreDeficient G D) inner
  col : G.Coloring (Fin (D+1))
  agrees : ∀ s, col (.inl s) = inner s
  exteriorInjective : Function.Injective (fun u => col (.inr u))
  boundary : CoreBoundaryEdge G D → Fin (D+1)
  assignment : BoundaryAssignment (fun e => inner (coreBoundaryInner e)) (coreEvenColors inner) boundary
  boundaryOuterProper : ∀ p : CrossingAt G, boundary (.inl p) ≠ col (.inr p.val.2)
  omissions : LegalOmissions inner (coreOmissions boundary)
  exterior : U → U → Fin (D+1)
  exteriorOdd : ∀ u v, exterior u v ∉ coreEvenColors inner
  exteriorSymm : ∀ u v, exterior u v = exterior v u
  exteriorProper : ∀ u, Function.Injective (exterior u)
  exteriorVertex : ∀ u v, exterior u v ≠ col (.inr u)

/-- The boundary and exterior conclusions of Lemma 5.2 from the supplied extremal coloring.
The extremal inner coloring may be exchanged before the boundary edges are assigned. -/
theorem odd_core_preparation_of_extremal (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj]
    {D : ℕ} (cap : ∀ v, G.degree v ≤ D) (room : D+1+deficiency (shoreGraph G) D ≤ Fintype.card S)
    (order : Fintype.card S + Fintype.card U + 1 ≤ 2*D)
    (given : (shoreGraph G).Coloring (Fin (D+1))) (h : ExtremalSaturated (coreDeficient G D) given) :
    ∃ prep : OddCorePreparation G D, ∀ i, colorClassSize (fun s => prep.inner s) i =
      colorClassSize (fun s => given s) i := by
  classical
  let J := shoreGraph G
  let E := CoreBoundaryEdge G D
  let atS : E → S := coreBoundaryInner
  let Y := coreDeficient G D
  change D+1+deficiency J D ≤ Fintype.card S at room
  have row (s : S) : (univ.filter (fun e => atS e = s)).card = D - J.degree s :=
    coreBoundary_fiber_card G cap s
  have total : Fintype.card E = deficiency J D := by
    have count := sum_card_fiberwise_eq_card_filter (univ : Finset E) (univ : Finset S) atS
    simp at count
    rw [← count]
    exact sum_congr rfl fun s _ => row s
  have innerCap (s : S) : J.degree s ≤ D := by
    change (shoreGraph G).degree s ≤ D
    have := splitDegree G s
    have := cap (.inl s)
    omega
  obtain ⟨c,hc,sizes,i,hi,free⟩ := odd_class_off_support Y given h innerCap
    (fun s hs => (mem_filter.mp hs).2) room (by omega)
  let I := coreEvenColors c
  have ecount : I.card = deficiency J D := by
    have sat := hc.1.1
    change (∑ l, evenClassIndicator (colorClassSize (fun s => c s) l)) = _ at sat
    change (univ.filter _).card = _
    rw [card_filter,← sat]
    apply sum_congr rfl
    intro l _
    by_cases hel : colorClassSize (fun s => c s) l % 2 = 0
    · simp [hel,evenClassIndicator]
    · simp [hel,evenClassIndicator]
      omega
  have allow (j : Fin (D+1)) (hj : j ∈ I) : ∃ e : E, c (atS e) ≠ j := by
    obtain ⟨s,hs,cs⟩ := hc.1.2 j (mem_filter.mp hj).2
    have ds : J.degree s < D := (mem_filter.mp hs).2
    obtain ⟨e,he⟩ := card_pos.mp (show 0 < (univ.filter (fun e => atS e = s)).card by
      rw [row]; omega)
    exact ⟨e,((mem_filter.mp he).2.symm ▸ cs)⟩
  have cut : Fintype.card (CrossingAt G) + 2 ≤ Fintype.card (Fin (D+1)) := by
    have ne := Fintype.card_le_of_injective (Sum.inl : CrossingAt G → E) Sum.inl_injective
    change Fintype.card (CrossingAt G) ≤ Fintype.card E at ne
    rw [total] at ne
    simp only [Fintype.card_fin]
    omega
  obtain ⟨col,label,agrees,vinj,a,bproper⟩ := (graph_boundary_extension_iff G
    (Sigma.fst : CorePrivateLeaf G D → S) c I (ecount.trans total.symm)
    (by simp only [Fintype.card_fin]; omega) cut allow).mpr (by
      intro u _
      refine ⟨i,fun mem => ?_,?_⟩
      · have bad := (mem_filter.mp mem).2
        omega
      · intro s hs
        have pos : 0 < Fintype.card {u : U // G.Adj (.inl s) (.inr u)} :=
          Fintype.card_pos_iff.mpr ⟨⟨u,hs⟩⟩
        have split := splitDegree G s
        have bound := cap (.inl s)
        exact (free s (mem_filter.mpr ⟨mem_univ _,by dsimp [J] at *; omega⟩)).symm)
  have legal : LegalOmissions c (coreOmissions label) := by
    refine ⟨?_,?_,?_⟩
    · intro s
      exact (card_image_of_injective _ a.inj).trans (row s)
    · intro l
      by_cases hl : l ∈ I
      · obtain ⟨e,he⟩ := a.onto l hl
        have eq : univ.filter (fun s => l ∈ coreOmissions label s) = {atS e} := by
          ext s
          simp only [mem_filter,mem_univ,true_and,coreOmissions,mem_image,mem_singleton]
          constructor
          · rintro ⟨f,hf,lf⟩
            have fe := a.inj (lf.trans he.symm)
            exact hf.symm.trans (congrArg atS fe)
          · rintro rfl
            exact ⟨e,rfl,he⟩
        rw [eq,card_singleton]
        have mod := (mem_filter.mp hl).2
        change 1 = 1 - colorClassSize (fun s => c s) l % 2
        omega
      · have out (s : S) : l ∉ coreOmissions label s := by
          intro mem
          obtain ⟨e,_,he⟩ := mem_image.mp mem
          exact hl (he ▸ a.mem e)
        have mod : colorClassSize (fun s => c s) l % 2 ≠ 0 :=
          fun eq => hl (mem_filter.mpr ⟨mem_univ _,eq⟩)
        simp only [out,filter_false,card_empty]
        change 0 = 1 - colorClassSize (fun s => c s) l % 2
        omega
    · intro s mem
      obtain ⟨e,he,eq⟩ := mem_image.mp mem
      exact a.proper e (eq.trans (congrArg (fun t => c t) (mem_filter.mp he).2.symm))
  have oddRoom : Fintype.card U < Iᶜ.card := by
    rw [card_compl,Fintype.card_fin,ecount]
    omega
  obtain ⟨outside,odd,symm,proper,vertex⟩ :=
    exterior_edges_from_palette (⟨fun u => col (.inr u),vinj⟩ : U ↪ Fin (D+1)) Iᶜ oddRoom
  exact ⟨⟨c,hc,col,agrees,vinj,label,a,bproper,legal,outside,fun u v =>
    mem_compl.mp (odd u v),symm,proper,vertex⟩,sizes⟩

end Conformability
