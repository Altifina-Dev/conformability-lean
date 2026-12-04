import Conformability.CrossingPathColoring
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Coloring the remaining direct edges between two cores with bounded
multiplicity. At every step at least k colors survive the local constraints.
If all k were already full, the earlier edges alone would exhaust the budget. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E C : Type*} [Fintype E] [Fintype C] [DecidableEq C] [Nonempty C]

/-- A conflict graph with lists. Degree plus k permitted labels per vertex
suffices to color it properly using each label at most b times when kb covers
the number of vertices. -/
theorem list_coloring_with_cap (H : SimpleGraph E) [DecidableRel H.Adj] (row : E → Finset C)
    (k b : ℕ) (rows : ∀ e, H.degree e + k ≤ (row e).card) (budget : Fintype.card E ≤ k*b) :
    ∃ f : H.Coloring C, (∀ e, f e ∈ row e) ∧ ∀ c, (univ.filter fun e => f e = c).card ≤ b := by
  classical
  have build (s : Finset E) : ∃ f : E → C, (∀ e ∈ s, f e ∈ row e) ∧
      (∀ e ∈ s, ∀ e' ∈ s, H.Adj e e' → f e ≠ f e') ∧
      ∀ c, (s.filter fun e => f e = c).card ≤ b := by
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => Classical.arbitrary C, by simp, by simp, by simp⟩
    | @insert e s new ih =>
      obtain ⟨f, allowed, proper, cap⟩ := ih
      let count (c : C) := (s.filter fun x => f x = c).card
      let full := univ.filter fun c => b ≤ count c
      let used := (H.neighborFinset e).image f
      let free := row e \ used
      have total : ∑ c, count c = s.card := by
        simpa [count] using sum_card_fiberwise_eq_card_filter s univ f
      have spent : full.card * b ≤ s.card := calc
        _ = ∑ _c ∈ full, b := by simp
        _ ≤ ∑ c ∈ full, count c := sum_le_sum fun _ hc => (mem_filter.mp hc).2
        _ ≤ ∑ c, count c := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
        _ = _ := total
      have left : s.card < Fintype.card E := by
        have h := card_le_univ (insert e s)
        rwa [card_insert_of_notMem new, Nat.add_one_le_iff] at h
      have few : full.card < k := by
        by_contra! h
        have := Nat.mul_le_mul_right b h
        omega
      have usable : k ≤ free.card := by
        have h : used.card ≤ H.degree e :=
          card_image_le.trans (H.card_neighborFinset_eq_degree e).le
        have parts := card_inter_add_card_sdiff (row e) used
        have inside : (row e ∩ used).card ≤ used.card := card_le_card inter_subset_right
        have := rows e
        change k ≤ (row e \ used).card
        omega
      obtain ⟨c, hc, space⟩ := exists_mem_notMem_of_card_lt_card (few.trans_le usable)
      obtain ⟨hr, hn⟩ := mem_sdiff.mp hc
      have extra : count c < b := by simpa [full] using space
      have avoids (x : E) (adj : H.Adj e x) : c ≠ f x :=
        fun eq => hn (eq ▸ mem_image_of_mem f ((H.mem_neighborFinset e x).mpr adj))
      let g := Function.update f e c
      have same {x} (hx : x ∈ s) : g x = f x :=
        Function.update_of_ne (show x ≠ e from fun h => new (h ▸ hx)) ..
      refine ⟨g, ?_, ?_, ?_⟩
      · intro x hx
        rcases mem_insert.mp hx with rfl | old
        · simpa [g] using hr
        · simpa [same old] using allowed _ old
      · intro x hx y hy adj
        by_cases xe : x = e
        · subst x
          simpa [g, Function.update_of_ne adj.ne.symm] using avoids _ adj
        have xs := (mem_insert.mp hx).resolve_left xe
        by_cases ye : y = e
        · subst y
          rw [same xs]
          simpa [g] using (avoids _ adj.symm).symm
        have ys := (mem_insert.mp hy).resolve_left ye
        simpa [same xs, same ys] using proper x xs y ys adj
      · intro j
        have filter_eq : (s.filter fun x => g x = j) = s.filter fun x => f x = j :=
          filter_congr fun x hx => by rw [same hx]
        rw [filter_insert, filter_eq]
        by_cases cj : c = j
        · subst j
          have out : e ∉ s.filter fun x => f x = c := fun h => new (mem_filter.mp h).1
          simpa [g, out, count] using extra
        · simpa [g, cj] using cap j
  obtain ⟨f, allowed, proper, cap⟩ := build univ
  let col := Coloring.mk (G := H) f (fun {x y} adj => proper x (mem_univ _) y (mem_univ _) adj)
  exact ⟨col, fun e => allowed e (mem_univ _), cap⟩

end Conformability
