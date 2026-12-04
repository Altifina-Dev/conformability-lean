import Conformability.BipartiteOrdinaryDegrees
import Conformability.Walks
import Mathlib.Tactic.Linarith

/-! The minimum degree and three-walk condition on the actual uncolored graph of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Ordinary (U : Finset V) := {v : V // v ∉ U}

abbrev core (A U : Finset V) : SimpleGraph (Ordinary U) :=
  (remaining G A U).induce {x | x ∉ U}

def shore (A U : Finset V) : Finset (Ordinary U) := A.subtype (fun x => x ∉ U)

omit [Fintype V] in
@[simp] theorem mem_shore {A U : Finset V} {u : Ordinary U} : u ∈ shore A U ↔ u.val ∈ A := by
  simp [shore]

omit [Fintype V] in
@[simp] theorem card_shore (A U : Finset V) : (shore A U).card = (A \ U).card := by
  rw [shore, card_subtype]
  congr 1
  ext u
  simp

omit [DecidableRel G.Adj] in
theorem core_bipartite (A U : Finset V) :
    (core G A U).IsBipartiteWith (shore A U : Set (Ordinary U)) (shore Aᶜ U : Set (Ordinary U)) := by
  constructor
  · exact Set.disjoint_left.mpr fun x h₁ h₂ =>
      (mem_compl.mp (mem_shore.mp h₂)) (mem_shore.mp h₁)
  · intro x y h
    change G.Adj x.val y.val ∧ x.val ∉ U ∧ y.val ∉ U ∧ ¬(x.val ∈ A ↔ y.val ∈ A) at h
    simp only [mem_coe, mem_shore, mem_compl]
    tauto

omit [DecidableRel G.Adj] in
theorem core_degree (A U : Finset V) (x : Ordinary U) :
    (core G A U).degree x = (remaining G A U).degree x.val :=
  degree_induce_of_neighborSet_subset (fun _ h => h.2.2.1)

theorem core_degree_lower (A U : Finset V) (D t : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (small : ∀ v ∉ U, D - (crossNeighbors G A v).card ≤ t) (u : Ordinary U) :
    D - t - U.card ≤ (core G A U).degree u := by
  have bound := ordinary_degree_le G A U D cap u.property
  have sum := ordinary_degree_add_remaining G A U D cap u.val u.property
  have := small u.val u.property
  rw [core_degree]
  omega

/-- Under the ordinary crossing-deficit and shore-size bounds, the remaining graph
has at least half the square of the larger shore size in three-walks between any
two opposite vertices, as required by the bipartite palette theorem. -/
theorem core_half_walks (A U : Finset V) (D t : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (small : ∀ v ∉ U, D - (crossNeighbors G A v).card ≤ t)
    (dense : 5 * max (A \ U).card (Aᶜ \ U).card ≤ 6 * (D-t-U.card))
    {u v : Ordinary U} (hu : u.val ∈ A) (hv : v.val ∉ A) :
    (1/2 : ℝ) * ((max (A \ U).card (Aᶜ \ U).card : ℕ) : ℝ)^2 ≤
      ((core G A U).finsetWalkLength 3 u v).card := by
  let R := core G A U
  let s := max (A \ U).card (Aᶜ \ U).card
  let _ : Nonempty (Ordinary U) := ⟨u⟩
  obtain ⟨z,hz⟩ := R.exists_minimal_degree_vertex
  have bound : D-t-U.card ≤ R.minDegree :=
    hz.symm ▸ core_degree_lower G A U D t cap small z
  have walks := bipartite_three_walks_lower_bound R _ _ (core_bipartite G A U)
    (mem_shore.mpr hu) (mem_shore.mpr (mem_compl.mpr hv))
  rw [card_shore,card_shore] at walks
  change R.minDegree*(2*R.minDegree-s) ≤ (R.finsetWalkLength 3 u v).card at walks
  change 5*s ≤ 6*(D-t-U.card) at dense
  have h₁ : 5*s ≤ 6*R.minDegree := by omega
  have h₂ : 2*s ≤ 3*(2*R.minDegree-s) := by omega
  have prod := Nat.mul_le_mul h₁ h₂
  have twice : s^2 ≤ 2*(R.finsetWalkLength 3 u v).card := by
    nlinarith only [prod, walks]
  change (1/2 : ℝ)*(s:ℝ)^2 ≤ ((R.finsetWalkLength 3 u v).card : ℝ)
  have h : (s:ℝ)^2 ≤ 2*((R.finsetWalkLength 3 u v).card:ℝ) := by exact_mod_cast twice
  linarith

end Conformability.BipartiteAuxiliary
