import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Distinct prescribed independent subsets among the nonneighbors of exceptional vertices
in §6, Step 5. Candidate sets can exclude precolored incidences and a reserved pair. -/

namespace Conformability.ExceptionalLabels

open Finset SimpleGraph

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
  (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem independent_subset (S : Finset V) (k d : ℕ)
    (degree : ∀ v ∈ S, (G.neighborFinset v ∩ S).card ≤ d) (size : k*(d+1) ≤ S.card) :
    ∃ T ⊆ S, T.card = k ∧ ∀ x ∈ T, ∀ y ∈ T, ¬G.Adj x y := by
  induction k generalizing S with
  | zero => exact ⟨∅,empty_subset _,rfl,by simp⟩
  | succ k ih =>
    have pos : 0 < S.card := by rw [Nat.succ_mul] at size; omega
    obtain ⟨a, ha⟩ := card_pos.mp pos
    let N := insert a (G.neighborFinset a ∩ S)
    let P := S \ N
    have loss : N.card ≤ d+1 := by
      calc N.card ≤ (G.neighborFinset a ∩ S).card+1 := card_insert_le ..
           _ ≤ _ := Nat.add_le_add_right (degree a ha) _
    have overlap : (N ∩ S).card ≤ N.card := card_le_card inter_subset_left
    have psize : k*(d+1) ≤ P.card := by
      unfold P
      rw [card_sdiff]
      rw [Nat.succ_mul] at size
      omega
    obtain ⟨T, sub, card, indep⟩ := ih P (fun v hv =>
      (card_le_card (show G.neighborFinset v ∩ P ⊆ G.neighborFinset v ∩ S from
        fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1, (mem_sdiff.mp (mem_inter.mp h).2).1⟩)).trans
        (degree v (mem_sdiff.mp hv).1)) psize
    have avoids (v : V) (hv : v ∈ T) : v ≠ a ∧ ¬G.Adj a v := by
      obtain ⟨vs, off⟩ := mem_sdiff.mp (sub hv)
      exact ⟨fun eq => off (eq ▸ mem_insert_self ..), fun edge =>
        off (mem_insert_of_mem (mem_inter.mpr ⟨(G.mem_neighborFinset a v).mpr edge,vs⟩))⟩
    have aT : a ∉ T := fun h => (avoids a h).1 rfl
    refine ⟨insert a T, insert_subset ha (sub.trans sdiff_subset), ?_, ?_⟩
    · rw [card_insert_of_notMem aT,card]
    · intro x hx y hy
      rcases mem_insert.mp hx with rfl | xT <;> rcases mem_insert.mp hy with rfl | yT
      · exact G.loopless.irrefl _
      · exact (avoids y yT).2
      · exact fun edge => (avoids x xT).2 edge.symm
      · exact indep _ xT _ yT

/-- Every label receives the required number of vertices from its own candidate set.
Different labels receive disjoint sets and each set is independent in the actual graph. -/
theorem choose_disjoint_independent (labels : Finset I) (candidate : I → Finset V)
    (need : I → ℕ) (d : ℕ)
    (degree : ∀ i ∈ labels, ∀ v ∈ candidate i, (G.neighborFinset v ∩ candidate i).card ≤ d)
    (room : ∀ i ∈ labels, (∑ j ∈ labels, need j) + need i*d ≤ (candidate i).card) :
    ∃ T : I → Finset V,
      (∀ i ∈ labels, T i ⊆ candidate i ∧ (T i).card = need i ∧
        ∀ x ∈ T i, ∀ y ∈ T i, ¬G.Adj x y) ∧
      ∀ i ∈ labels, ∀ j ∈ labels, i ≠ j → Disjoint (T i) (T j) := by
  classical
  induction labels using Finset.induction_on with
  | empty => exact ⟨fun _ => ∅,by simp,by simp⟩
  | @insert a s off ih =>
    have smallroom (i) (hi : i ∈ s) :
        (∑ j ∈ s, need j) + need i*d ≤ (candidate i).card := by
      have h := room i (mem_insert_of_mem hi)
      rw [sum_insert off] at h
      omega
    obtain ⟨T, prop, apart⟩ := ih (fun i hi => degree i (mem_insert_of_mem hi)) smallroom
    let used := s.biUnion T
    have usedBound : used.card ≤ ∑ j ∈ s, need j := by
      calc
        _ ≤ ∑ j ∈ s, (T j).card := card_biUnion_le
        _ = _ := sum_congr rfl fun j hj => (prop j hj).2.1
    let P := candidate a \ used
    have aIn : a ∈ insert a s := mem_insert_self ..
    have pSize : need a * (d+1) ≤ P.card := by
      have h := room a aIn
      rw [sum_insert off] at h
      have inter : (used ∩ candidate a).card ≤ used.card := card_le_card inter_subset_left
      unfold P
      rw [card_sdiff,Nat.mul_add]
      omega
    obtain ⟨T₀, sub, c₀, independent⟩ := independent_subset G P (need a) d (fun v hv =>
      (card_le_card (show G.neighborFinset v ∩ P ⊆ G.neighborFinset v ∩ candidate a from
        fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩)).trans
        (degree a aIn v (mem_sdiff.mp hv).1)) pSize
    have separate (j) (hj : j ∈ s) : Disjoint T₀ (T j) :=
      Finset.disjoint_left.mpr fun _ hr ht =>
        (mem_sdiff.mp (sub hr)).2 (mem_biUnion.mpr ⟨j,hj,ht⟩)
    let pick (i : I) := if i = a then T₀ else T i
    refine ⟨pick, ?_, ?_⟩
    · intro i hi
      rcases mem_insert.mp hi with rfl | hi
      · simpa [pick] using And.intro (sub.trans sdiff_subset) (And.intro c₀ independent)
      · simpa [pick, ne_of_mem_of_not_mem hi off] using prop i hi
    · intro i hi j hj ne
      rcases mem_insert.mp hi with rfl | iS <;> rcases mem_insert.mp hj with rfl | jS
      · exact (ne rfl).elim
      · simpa [pick, ne.symm] using separate j jS
      · simpa [pick, ne] using (separate i iS).symm
      · simpa [pick, ne_of_mem_of_not_mem iS off, ne_of_mem_of_not_mem jS off] using apart i iS j jS ne

end Conformability.ExceptionalLabels
