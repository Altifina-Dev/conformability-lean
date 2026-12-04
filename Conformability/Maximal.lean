import Conformability.Statements
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Order.Minimal

/-! The maximal admissible extension in the proof of Theorem 1.1. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

theorem bounded_after_addition {V : Type*} [Fintype V] (H : SimpleGraph V)
    {D : ℕ} (bound : ∀ v, H.degree v ≤ D) {u v : V}
    (huv : u ≠ v) (hu : H.degree u < D) (hv : H.degree v < D) :
    ∀ x, (H ⊔ edge u v).degree x ≤ D := by
  intro x
  let K := H ⊔ edge u v
  have adj (x y) : K.Adj x y ↔ H.Adj x y ∨
      ((x = u ∧ y = v ∨ x = v ∧ y = u) ∧ x ≠ y) := by
    rw [show K = H ⊔ edge u v from rfl, sup_adj, edge_adj]
  by_cases xu : x = u
  · subst x
    have sub : K.neighborFinset u ⊆ insert v (H.neighborFinset u) := by
      intro y hy
      simp only [mem_insert, mem_neighborFinset] at *
      have h := (adj u y).mp hy
      tauto
    have h := Finset.card_le_card sub
    have h' := Finset.card_insert_le v (H.neighborFinset u)
    rw [card_neighborFinset_eq_degree] at h h'
    exact h.trans (h'.trans hu)
  by_cases xv : x = v
  · subst x
    have sub : K.neighborFinset v ⊆ insert u (H.neighborFinset v) := by
      intro y hy
      simp only [mem_insert, mem_neighborFinset] at *
      have h := (adj v y).mp hy
      tauto
    have h := Finset.card_le_card sub
    have h' := Finset.card_insert_le u (H.neighborFinset v)
    rw [card_neighborFinset_eq_degree] at h h'
    exact h.trans (h'.trans hv)
  have sub : K.neighborFinset x ⊆ H.neighborFinset x := by
    intro y hy
    simp only [mem_neighborFinset] at *
    have h := (adj x y).mp hy
    tauto
  simpa only [card_neighborFinset_eq_degree] using (Finset.card_le_card sub).trans
    (show (H.neighborFinset x).card ≤ D by simpa using bound x)

/-- Every admissible counterexample has an admissible extension on the same vertices
in which adding any missing edge between two deficient vertices destroys admissibility. -/
theorem maximal_counterexample {V : Type*} [Fintype V] (G : SimpleGraph V) (D : ℕ)
    (adm : Admissible G D) (deg : ∀ v, G.degree v ≤ D)
    (fails : ¬ Nonempty (TotalColoring G (D + 1))) :
    ∃ H : SimpleGraph V, G ≤ H ∧ Admissible H D ∧ (∀ v, H.degree v ≤ D) ∧
      (¬ Nonempty (TotalColoring H (D + 1))) ∧
      ∀ u v, u ≠ v → ¬ H.Adj u v → H.degree u < D → H.degree v < D →
        ¬ Admissible (H ⊔ edge u v) D := by
  let good (K : SimpleGraph V) := Admissible K D ∧ ∀ v, K.degree v ≤ D
  obtain ⟨H, sub, hmax⟩ := exists_maximal_ge_of_wellFoundedGT good G ⟨adm, deg⟩
  have ok := hmax.prop
  refine ⟨H, sub, ok.1, ok.2, ?_, ?_⟩
  · rintro ⟨c⟩
    exact fails (c.of_occurs ⟨Function.Embedding.refl V, fun {_ _} hadj => sub hadj⟩)
  · intro u v huv absent hu hv added
    have good' : good (H ⊔ edge u v) := by
      refine ⟨added, fun x => ?_⟩
      convert! bounded_after_addition H ok.2 huv hu hv x using 1
      congr 1
      exact Subsingleton.elim _ _
    have back : H ⊔ edge u v ≤ H := hmax.2 good' le_sup_left
    apply absent
    apply back
    rw [sup_adj, edge_adj]
    exact Or.inr ⟨Or.inl ⟨rfl, rfl⟩, huv⟩

end Conformability
