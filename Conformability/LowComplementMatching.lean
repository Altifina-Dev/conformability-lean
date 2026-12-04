import Conformability.VizingLowPairs
import Conformability.CoreBoundaryMove

/-! Degree estimates for the actual complement induced on low inner vertices. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private count_le_degree from Conformability.CoreBoundaryMove

/-- In the low complement, every degree is between m−|Z| and m+t,
where t bounds the original boundary load of a low vertex. -/
theorem low_complement_degree {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (m D t : ℕ) (size : Fintype.card V = D+1+m) (cap : ∀ v, J.degree v ≤ D)
    (low : ∀ v ∉ Z, D-J.degree v ≤ t) (v : ↥Zᶜ) :
    m-Z.card ≤ (Jᶜ.induce (Zᶜ : Finset V)).degree v ∧ (Jᶜ.induce (Zᶜ : Finset V)).degree v ≤ m+t := by
  have full := J.degree_compl v.val
  have localCap := cap v.val
  have deficit := low v.val (mem_compl.mp v.property)
  have upper := count_le_degree Jᶜ Zᶜ v.val
  have inc : Jᶜ.neighborFinset v.val ⊆ Zᶜ.filter (Jᶜ.Adj v.val) ∪ Z := by
    intro w hw
    by_cases hz : w ∈ Z
    · exact mem_union_right _ hz
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hz,(Jᶜ.mem_neighborFinset _ _).mp hw⟩)
  have lower := (card_le_card inc).trans (card_union_le _ _)
  rw [card_neighborFinset_eq_degree] at lower
  change Jᶜ.degree v.val ≤ degreeInto Jᶜ Zᶜ v.val+Z.card at lower
  rw [degreeInto_induce]
  omega

/-- Obtain distinct low independent pairs directly from the core graph,
in the ratio range used in the large-exterior case. -/
theorem low_complement_matching {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]
    (Z : Finset V) (m D t need : ℕ) (size : Fintype.card V = D+1+m) (cap : ∀ v, J.degree v ≤ D)
    (low : ∀ v ∉ Z, D-J.degree v ≤ t)
    (room : 2*(m+t+1)*need < (Fintype.card V-Z.card)*(m-Z.card)) :
    ∃ k, need < k ∧ ∃ e : Fin k × Bool ↪ V,
      (∀ a, e a ∉ Z) ∧ ∀ i, ¬J.Adj (e (i,false)) (e (i,true)) := by
  let R := Jᶜ.induce (Zᶜ : Finset V)
  have order : Fintype.card ↥((Zᶜ : Finset V) : Set V) = Fintype.card V-Z.card :=
    (Fintype.card_coe _).trans (card_compl _)
  have constraints := low_complement_degree J Z m D t size cap low
  obtain ⟨k,big,ends,pairs⟩ := numerous_low_pairs R m Z.card t need
    (fun x => (constraints x).1) (fun x => (constraints x).2) (by rwa [order])
  let e := ends.trans (Function.Embedding.subtype (fun v => v ∈ Zᶜ))
  exact ⟨k,big,e,fun a => mem_compl.mp (ends a).property,fun i => (pairs i).2⟩

end Conformability
