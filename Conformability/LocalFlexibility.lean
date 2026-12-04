import Conformability.ExceptionalNeighborCounts

/-! A nonzero free incidence at a center makes all integer weights between the endpoints attainable. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical
open private filters_cover filter_split value_at_exceptional from Conformability.ExceptionalEdges

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

theorem flexible_center (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card < k) (cap₂ : k + U.card < q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0)
    (witness : ∃ u ∈ U, ∃ v, J.Adj u v ∧ sign v ≠ 0) :
    let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁.le cap₂.le neutral
    (∑ u : U, (s u).lower) < ∑ u : U, (s u).upper := by
  intro s
  obtain ⟨x,hx,y,adj,ny⟩ := witness
  let u : U := ⟨x,hx⟩
  let T := free J U x
  let w := signedEdge sign
  let I := J.incidenceFinset x
  have zero := zeroU x hx
  have edge : s(x,y) ∈ T := by
    refine mem_sdiff.mpr ⟨J.mem_incidenceFinset.mpr ⟨adj,Sym2.mem_iff.mpr (Or.inl rfl)⟩,?_⟩
    intro h
    exact ny (zeroU y ((mem_filter.mp h).2 (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))))
  have evalue : w s(x,y) = sign y := by simp [w,signedEdge,zero]
  have spread := bounds y
  have signed : 0 < (s u).neg.card+(s u).pos.card := by
    rcases (show sign y = -1 ∨ sign y = 1 by omega) with hn|hp
    · have h : s(x,y) ∈ (s u).neg := mem_filter.mpr ⟨edge,evalue.trans hn⟩
      have := card_pos.mpr ⟨_,h⟩
      omega
    · have h : s(x,y) ∈ (s u).pos := mem_filter.mpr ⟨edge,evalue.trans hp⟩
      have := card_pos.mpr ⟨_,h⟩
      omega
  have fixedCap := card_inner_incidence_le J U x
  have fixedSub : I ∩ S ⊆ I ∩ inner J U :=
    fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).1,chosen (mem_inter.mp he).2⟩
  have fixedCount := card_le_card fixedSub
  have all := card_sdiff_add_card_inter I (inner J U)
  rw [show I.card = q from (J.card_incidenceFinset_eq_degree x).trans (degree x hx)] at all
  have eq := congrArg Finset.card (filters_cover T w
    (value_at_exceptional J sign bounds zero (U := U)))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨filter_split T w (a := -1) (b := 1) (by decide),filter_split T w (a := 0) (b := 1) (by decide)⟩),
    card_union_of_disjoint (filter_split T w (a := -1) (b := 0) (by decide))] at eq
  change (s u).neg.card+(s u).zero.card+(s u).pos.card=T.card at eq
  change T.card + (I ∩ inner J U).card = q at all
  change (I ∩ inner J U).card ≤ U.card at fixedCap
  have quota : (s u).quota = k-(I ∩ S).card := rfl
  have strict := (s u).lower_lt_upper (by omega) (by omega) signed
  exact sum_lt_sum (fun z _ => (s z).lower_le_upper) ⟨u,mem_univ _,strict⟩

end Conformability.ExceptionalEdges
