import Conformability.Parity
import Mathlib.Combinatorics.SimpleGraph.Operations

/-! Changing membership of one vertex in the one-core boundary, §§3 and 5.5. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def degreeInto (S : Finset V) (v : V) := (S.filter (G.Adj v)).card

/-- Degree of an original vertex in the cut graph with private deficiency edges. -/
def boundaryLoad (D : ℕ) (S : Finset V) (v : V) :=
  if v ∈ S then D-degreeInto G S v else degreeInto G S v

omit [Fintype V] [DecidableEq V] in
theorem degreeInto_induce (S : Finset V) (v : S) : (G.induce (S : Set V)).degree v = degreeInto G S v.val := by
  classical
  let e : (G.induce (S : Set V)).neighborSet v ≃ ↥(S.filter (G.Adj v.val)) := {
    toFun := fun w => ⟨w.val.val,mem_filter.mpr ⟨w.val.property,w.property⟩⟩
    invFun := fun w => ⟨⟨w.val,(mem_filter.mp w.property).1⟩,(mem_filter.mp w.property).2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  rw [← card_neighborSet_eq_degree]
  exact (Fintype.card_congr e).trans (Fintype.card_coe _)

omit [Fintype V] [DecidableEq V] in
theorem induced_deficiency_formula (D : ℕ) (S : Finset V) :
    deficiency (G.induce (S : Set V)) D = ∑ v ∈ S, (D-degreeInto G S v) := by
  unfold deficiency
  simp_rw [degreeInto_induce G S]
  exact sum_bij (fun v _ => v.val) (fun v _ => v.property)
    (fun _ _ _ _ h => Subtype.ext h) (fun v hv => ⟨⟨v,hv⟩,mem_univ _,rfl⟩) (fun _ _ => rfl)

omit [DecidableEq V] in
private theorem count_le_degree (S : Finset V) (v : V) : degreeInto G S v ≤ G.degree v :=
  card_le_card (fun w hw => (G.mem_neighborFinset v w).mpr (mem_filter.mp hw).2)

omit [Fintype V] in
private theorem count_insert (S : Finset V) {v : V} (out : v ∉ S) (w : V) :
    degreeInto G (insert v S) w = degreeInto G S w + if G.Adj w v then 1 else 0 := by
  unfold degreeInto
  rw [filter_insert]
  split
  · rw [card_insert_of_notMem (fun h => out (mem_filter.mp h).1)]
  · simp

private theorem insert_deficiency (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (S : Finset V) (v : V) (out : v ∉ S) :
    deficiency (G.induce (insert v S : Finset V)) D + 2*degreeInto G S v = deficiency (G.induce (S : Set V)) D + D := by
  classical
  have align (w : V) : D-degreeInto G (insert v S) w + (if G.Adj v w then 1 else 0) = D-degreeInto G S w := by
    have count := count_insert G S out w
    have bound := (count_le_degree G (insert v S) w).trans (cap w)
    by_cases h : G.Adj v w
    · rw [ite_eq_left h.symm] at count
      rw [ite_eq_left h]; omega
    · rw [ite_eq_right (fun a : G.Adj w v => h a.symm)] at count
      simp [h,count]
  have sums := sum_congr (s₁ := S) rfl (fun w _ => align w)
  rw [sum_add_distrib,← card_filter] at sums
  have center : degreeInto G (insert v S) v = degreeInto G S v := by
    rw [count_insert G S out]; simp
  have spare := (count_le_degree G S v).trans (cap v)
  rw [induced_deficiency_formula,induced_deficiency_formula,sum_insert out,center]
  change _ + degreeInto G S v = _ at sums
  omega

def switchCore (S : Finset V) (v : V) := if v ∈ S then S.erase v else insert v S

/-- The boundary move identity uses natural numbers without truncating its signed
change. Every admissible move minimizing deficiency has auxiliary degree at most Δ/2. -/
theorem switch_core_deficiency (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (S : Finset V) (v : V) :
    deficiency (G.induce (switchCore S v : Finset V)) D + 2*boundaryLoad G D S v =
      deficiency (G.induce (S : Set V)) D + D := by
  classical
  by_cases inside : v ∈ S
  · have eq := insert_deficiency G D cap (S.erase v) v (notMem_erase v S)
    rw [insert_erase inside] at eq
    have count := count_insert G (S.erase v) (notMem_erase v S) v
    rw [insert_erase inside] at count
    simp at count
    have bd := (count_le_degree G S v).trans (cap v)
    have moved : switchCore S v = S.erase v := by simp [switchCore,inside]
    rw [moved]
    simp only [boundaryLoad,ite_eq_left inside]
    omega
  · have moved : switchCore S v = insert v S := by simp [switchCore,inside]
    rw [moved]
    simpa only [boundaryLoad,ite_eq_right inside] using insert_deficiency G D cap S v inside

theorem total_boundary_load (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (S : Finset V) :
    ∑ v, boundaryLoad G D S v ≤ 2*deficiency (G.induce (S : Set V)) D := by
  classical
  have cut : (∑ v ∈ Sᶜ,degreeInto G S v) = ∑ w ∈ S,degreeInto G Sᶜ w := by
    unfold degreeInto
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    exact sum_congr rfl (fun v _ => by by_cases h : G.Adj v w
                                       · simp [h,h.symm]
                                       · simp [h,show ¬ G.Adj w v from fun a => h a.symm])
  have both (w : V) : degreeInto G Sᶜ w + degreeInto G S w = G.degree w := by
    unfold degreeInto
    simp only [card_filter]
    rw [add_comm,sum_add_sum_compl,← card_filter]
    apply congrArg Finset.card
    ext v
    simp
  have interior : (∑ v ∈ S,boundaryLoad G D S v) = deficiency (G.induce (S : Set V)) D := by
    rw [induced_deficiency_formula]
    exact sum_congr rfl (fun v hv => by simp [boundaryLoad,hv])
  have outside : (∑ v ∈ Sᶜ,boundaryLoad G D S v) = ∑ v ∈ Sᶜ,degreeInto G S v :=
    sum_congr rfl (fun v hv => by simp [boundaryLoad,mem_compl.mp hv])
  rw [← sum_add_sum_compl S,interior,outside,cut]
  have upper : (∑ w ∈ S,degreeInto G Sᶜ w) ≤ deficiency (G.induce (S : Set V)) D := by
    rw [induced_deficiency_formula]
    exact sum_le_sum (fun w _ => by have := both w; have := cap w; omega)
  omega

end Conformability
