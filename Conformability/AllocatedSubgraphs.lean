import Conformability.BipartiteOrdinaryDegrees

/-! The two edge allocations have their own prescribed maximal degrees. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

def part (F : Finset (Sym2 V)) : SimpleGraph V where
  Adj x y := J.Adj x y ∧ s(x,y) ∈ F
  symm := by
    constructor
    rintro x y ⟨a,b⟩
    exact ⟨a.symm, by rwa [Sym2.eq_swap]⟩
  loopless := ⟨fun x h => J.loopless.irrefl x h.1⟩

omit [Fintype V] [DecidableEq V] [DecidableRel J.Adj] in
theorem part_le (F : Finset (Sym2 V)) : part J F ≤ J := fun _ _ h => h.1

theorem part_incidence (F : Finset (Sym2 V)) (v : V) :
    (part J F).incidenceFinset v = J.incidenceFinset v ∩ F := by
  ext e
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
  simp only [mem_inter, mem_incidenceFinset]
  change ((J.Adj a b ∧ s(a,b) ∈ F) ∧ v ∈ s(a,b)) ↔ (J.Adj a b ∧ v ∈ s(a,b)) ∧ s(a,b) ∈ F
  tauto

theorem part_degree (F : Finset (Sym2 V)) (v : V) :
    (part J F).degree v = (J.incidenceFinset v ∩ F).card := by
  rw [← card_incidenceFinset_eq_degree, part_incidence]

theorem complementary_degrees (F : Finset (Sym2 V)) (v : V) :
    (part J F).degree v + (part J (J.edgeFinset \ F)).degree v = J.degree v := by
  have eq : J.incidenceFinset v ∩ (J.edgeFinset \ F) = J.incidenceFinset v \ F := by
    ext e
    simp only [mem_inter, mem_sdiff]
    exact ⟨fun h => ⟨h.1,h.2.2⟩, fun h => ⟨h.1,J.incidenceFinset_subset v h.1,h.2⟩⟩
  rw [part_degree, part_degree, eq, ← card_incidenceFinset_eq_degree]
  have := card_sdiff_add_card_inter (J.incidenceFinset v) F
  omega

/-- Every allocation side has degree equal to its number of colors at exceptional
vertices, and ordinary degrees stay under the original bound. -/
theorem assigned_degrees (U : Finset V) (q k d : ℕ) (F : Finset (Sym2 V))
    (high : ∀ u ∈ U, J.degree u = q) (low : ∀ u ∉ U, J.degree u ≤ d)
    (quota : ∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k) :
    (∀ u ∈ U, (part J F).degree u = k ∧ (part J (J.edgeFinset \ F)).degree u = q-k) ∧
      ∀ u ∉ U, (part J F).degree u ≤ d ∧ (part J (J.edgeFinset \ F)).degree u ≤ d := by
  constructor
  · intro u hu
    have a : (part J F).degree u = k := (part_degree J F u).trans (quota u hu)
    have b := complementary_degrees J F u
    rw [high u hu, a] at b
    exact ⟨a, by omega⟩
  · intro u hu
    exact ⟨((part J F).degree_le_of_le (v := u) (part_le J _)).trans (low u hu),
      ((part J (J.edgeFinset \ F)).degree_le_of_le (v := u) (part_le J _)).trans (low u hu)⟩

end Conformability.ExceptionalEdges
