import Conformability.BipartiteAllocation
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Bounds for the signed weight of an already constructed allocation. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical
open private filters_cover filter_split value_at_exceptional from Conformability.ExceptionalEdges

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

private theorem signed_sum {E : Type*} (T : Finset E) (w : E → ℤ)
    (bounds : ∀ e ∈ T, -2 ≤ w e ∧ w e ≤ 2) :
    (∑ e ∈ T, w e) = ((T.filter fun e => w e = 1).card : ℤ) - (T.filter fun e => w e = -1).card +
      2*((T.filter fun e => w e = 2).card : ℤ) - 2*(T.filter fun e => w e = -2).card := by
  let mark (a : ℤ) (e : E) : ℤ := if w e = a then 1 else 0
  have count (a : ℤ) : (∑ e ∈ T, mark a e) = (T.filter fun e => w e = a).card := by
    unfold mark
    rw [← sum_filter]
    simp
  have row (e) (he : e ∈ T) : w e = mark 1 e - mark (-1) e + 2*mark 2 e - 2*mark (-2) e := by
    have := bounds e he
    unfold mark
    split_ifs <;> omega
  rw [sum_congr rfl row]
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum, count]

private theorem ordinary_bounds (U : Finset V) (sign : V → ℤ)
    (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (T : Finset (Sym2 V)) (sub : T ⊆ ordinary J U) :
    -((bucket J U sign (-1)).card : ℤ)-2*(bucket J U sign (-2)).card ≤
      ∑ e ∈ T, signedEdge sign e ∧
      (∑ e ∈ T, signedEdge sign e) ≤ (bucket J U sign 1).card + 2*(bucket J U sign 2).card := by
  have row (e : Sym2 V) : -2 ≤ signedEdge sign e ∧ signedEdge sign e ≤ 2 := by
    induction e using Sym2.inductionOn with
    | _ a b => have := bounds a; have := bounds b; simp only [signedEdge, Sym2.lift_mk]; omega
  have size (a : ℤ) : (T.filter fun e => signedEdge sign e = a).card ≤ (bucket J U sign a).card :=
    card_le_card (filter_subset_filter _ sub)
  have sum := signed_sum T (signedEdge sign) (fun e _ => row e)
  have := size (-2)
  have := size (-1)
  have := size 1
  have := size 2
  omega

private theorem sum_split_centers (U : Finset V) (F : Finset (Sym2 V)) (sub : F ⊆ J.edgeFinset)
    (sign : V → ℤ) (zeroU : ∀ u ∈ U, sign u = 0) :
    (∑ e ∈ F, signedEdge sign e) =
      (∑ u : U, ∑ e ∈ F ∩ free J U u.val, signedEdge sign e) +
        ∑ e ∈ F ∩ ordinary J U, signedEdge sign e := by
  let w := signedEdge sign
  have eq (e : Sym2 V) (he : e ∈ F) : w e =
      (∑ u : U, if e ∈ free J U u.val then w e else 0) +
        (if e ∈ ordinary J U then w e else 0) := by
    by_cases inside : e ∈ inner J U
    · have z : w e = 0 := inner_weight J sign zeroU inside
      simp [z]
    by_cases outside : e ∈ ordinary J U
    · have no (u : U) : e ∉ free J U u.val := by
        intro h
        have inc := (J.mem_incidenceFinset.mp (mem_sdiff.mp h).1).2
        exact Finset.disjoint_left.mp (mem_filter.mp outside).2 (Sym2.mem_toFinset.mpr inc) u.property
      simp [no, outside]
    have present : ∃ u ∈ U, u ∈ e := by
      by_contra! h
      apply outside (mem_filter.mpr ⟨sub he, ?_⟩)
      exact Finset.disjoint_left.mpr fun u hu hi => h u hi (Sym2.mem_toFinset.mp hu)
    obtain ⟨u, hu, inc⟩ := present
    let c : U := ⟨u,hu⟩
    have selected : e ∈ free J U c.val :=
      mem_sdiff.mpr ⟨J.mem_incidenceFinset.mpr ⟨J.mem_edgeFinset.mp (sub he),inc⟩,inside⟩
    have uniq (v : U) (hne : v ≠ c) : e ∉ free J U v.val := fun h =>
      Finset.disjoint_left.mp (free_disjoint J v.property c.property (fun eq => hne (Subtype.ext eq))) h selected
    rw [sum_eq_single c, ite_eq_left selected, ite_eq_right outside, add_zero]
    · intro v _ hne
      simp [uniq v hne]
    · simp
  rw [sum_congr rfl eq, sum_add_distrib, sum_comm]
  simp only [← sum_filter, filter_mem_eq_inter]
  rfl

private theorem measured_star (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0)
    (F : Finset (Sym2 V)) (fixed : F ∩ inner J U = S)
    (quota : ∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k) (u : U) :
    let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral u
    let w := ∑ e ∈ F ∩ free J U u.val, signedEdge sign e
    s.lower ≤ w ∧ w ≤ s.upper := by
  let T := F ∩ free J U u.val
  let w := signedEdge sign
  let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral u
  change s.lower ≤ ∑ e ∈ T, w e ∧ (∑ e ∈ T, w e) ≤ s.upper
  apply (s.realizes_iff _).mp
  have val (e) (he : e ∈ T) : w e = -1 ∨ w e = 0 ∨ w e = 1 :=
    value_at_exceptional J sign bounds (zeroU _ u.property) e (mem_inter.mp he).2
  refine ⟨T.filter (fun e => w e = -1), filter_subset_filter _ inter_subset_right,
    T.filter (fun e => w e = 0), filter_subset_filter _ inter_subset_right,
    T.filter (fun e => w e = 1), filter_subset_filter _ inter_subset_right, ?_, ?_⟩
  · have c := congrArg Finset.card (filters_cover T w val)
    rw [card_union_of_disjoint (disjoint_union_left.mpr
      ⟨filter_split T w (a := -1) (b := 1) (by decide),filter_split T w (a := 0) (b := 1) (by decide)⟩),
      card_union_of_disjoint (filter_split T w (a := -1) (b := 0) (by decide))] at c
    rw [c]
    have a : T = (J.incidenceFinset u.val ∩ F) \ inner J U := by
      ext e
      simp only [T, free, mem_inter, mem_sdiff]
      tauto
    have b : (J.incidenceFinset u.val ∩ F) ∩ inner J U = J.incidenceFinset u.val ∩ S := by
      rw [inter_assoc, fixed]
    have e := card_sdiff_add_card_inter (J.incidenceFinset u.val ∩ F) (inner J U)
    rw [← a, b, quota _ u.property] at e
    change T.card = k - (J.incidenceFinset u.val ∩ S).card
    omega
  · have eq := signed_sum T w (fun e he => by have := val e he; omega)
    have no (a : ℤ) (ha : a < -1 ∨ 1 < a) : T.filter (fun e => w e = a) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro e he
      have := val e he
      omega
    simpa [no 2 (by decide), no (-2) (by decide)] using eq

/-- Every physical allocation satisfying the fixed-edge requirement and the quotas
lies between the two computed endpoints. A construction on the actual graph can
therefore witness either side of the bracket for interpolation. -/
theorem bounds_of_allocation (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0)
    (F : Finset (Sym2 V)) (sub : F ⊆ J.edgeFinset) (fixed : F ∩ inner J U = S)
    (quota : ∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k) :
    let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
    let w := ∑ e ∈ F, signedEdge sign e
    (∑ u : U, (s u).lower) - (bucket J U sign (-1)).card - 2*(bucket J U sign (-2)).card ≤ w ∧
      w ≤ (∑ u : U, (s u).upper) + (bucket J U sign 1).card + 2*(bucket J U sign 2).card := by
  dsimp only
  have row := measured_star J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral F fixed quota
  have low := sum_le_sum (s := (univ : Finset U)) (fun u _ => (row u).1)
  have high := sum_le_sum (s := (univ : Finset U)) (fun u _ => (row u).2)
  have both := ordinary_bounds J U sign bounds (F ∩ ordinary J U) inter_subset_right
  rw [sum_split_centers J U F sub sign zeroU]
  omega

end Conformability.ExceptionalEdges
