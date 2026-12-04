import Conformability.BipartiteIncidences
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Missing crossing-edge counts for the upper allocation of §6, Step 3. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (M : SimpleGraph V) [DecidableRel M.Adj]

/-- In the missing-edge graph, an edge meeting two charged centers contributes one
extra incidence. All other missing edges contribute at most one. -/
theorem missing_incidence_bound (T : Finset V) :
    (∑ u ∈ T, (M.degree u : ℤ)) ≤ M.edgeFinset.card + ((inner M T).card : ℤ) := by
  let mark (u : V) : ℤ := if u ∈ T then 1 else 0
  have eq := BipartiteAuxiliary.sum_edge_weights M mark
  have total : (∑ v, (M.degree v : ℤ)*mark v) = ∑ v ∈ T, (M.degree v : ℤ) := by
    simp [mark, mul_ite]
  have each (e : Sym2 V) (he : e ∈ M.edgeFinset) :
      signedEdge mark e ≤ 1 + (if e.toFinset ⊆ T then 1 else 0) := by
    obtain ⟨⟨a,b⟩, rfl⟩ := Sym2.mk_surjective e
    have both : s(a,b).toFinset ⊆ T ↔ a ∈ T ∧ b ∈ T := by
      constructor
      · intro sub
        exact ⟨sub (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))),
          sub (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))⟩
      · intro h x hx
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hx) with rfl | rfl <;> tauto
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T <;> simp [signedEdge, mark, both, ha, hb]
  rw [← total, ← eq]
  calc
    _ ≤ _ := sum_le_sum each
    _ = _ := by simp [sum_add_distrib, inner]

/-- In particular, two different exceptional centers have at most one common missing edge. -/
theorem pair_missing_incidence_bound {u v : V} (hne : u ≠ v) :
    (M.degree u : ℤ) + M.degree v ≤ M.edgeFinset.card + (1 : ℤ) := by
  have h := missing_incidence_bound M {u,v}
  have sub : inner M {u,v} ⊆ {s(u,v)} := by
    intro e he
    obtain ⟨⟨a,b⟩, rfl⟩ := Sym2.mk_surjective e
    obtain ⟨edge, inside⟩ := mem_filter.mp he
    have a := inside (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl)))
    have b := inside (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))
    have ne := (M.mem_edgeFinset.mp edge).ne
    simp only [mem_insert, mem_singleton] at a b
    rcases a with rfl | rfl <;> rcases b with rfl | rfl <;> simp_all [Sym2.eq_swap]
  have one := card_le_card sub
  simp only [card_singleton] at one
  simp [hne] at h
  omega

/-- The double counts at a set of moved centers are bounded by the ordered pairs of centers. -/
theorem missing_incidence_le_product (T U : Finset V) (sub : T ⊆ U) :
    (∑ u ∈ T, (M.degree u : ℤ)) ≤ M.edgeFinset.card + (U.card : ℤ)*T.card := by
  have h : inner M T ⊆ (U ×ˢ T).image (fun p => s(p.1,p.2)) := by
    intro e he
    obtain ⟨⟨a,b⟩, rfl⟩ := Sym2.mk_surjective e
    have inside := (mem_filter.mp he).2
    exact mem_image.mpr ⟨(a,b), mem_product.mpr ⟨sub (inside
      (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl)))),
      inside (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl)))⟩,rfl⟩
  have bound := (card_le_card h).trans card_image_le
  rw [card_product] at bound
  have : ((inner M T).card : ℤ) ≤ (U.card : ℤ)*T.card := by exact_mod_cast bound
  exact (missing_incidence_bound M T).trans (add_le_add_right this _)

/-- When at least two centers move edges, their total signed loss is at most `m-r`. -/
theorem loss_of_many_centers (T U : Finset V) (sub : T ⊆ U) (many : 2 ≤ T.card) (r : ℤ)
    (gap : 6*(U.card : ℤ) ≤ r) (loss : V → ℤ)
    (atCenter : ∀ u ∈ T, loss u ≤ M.degree u - r + 2*(U.card : ℤ)) :
    (∑ u ∈ T, loss u) ≤ M.edgeFinset.card - r := by
  have h := sum_le_sum atCenter
  have count := missing_incidence_le_product M T U sub
  simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul] at h
  have hc : 0 ≤ (T.card : ℤ) - 2 := by omega
  have hg : 0 ≤ r - 3*(U.card : ℤ) := by omega
  nlinarith only [h, count, mul_nonneg hc hg, gap]

end Conformability.ExceptionalEdges
