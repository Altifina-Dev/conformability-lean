import Conformability.EvenCoreSupport
import Conformability.Maximal

/-! The three-pair coloring for the degree-two case at order Δ+4 in Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

set_option maxHeartbeats 1000000 in

/-- In the order-Δ+4 case, the two neighbors receive different colors and the
degree-two vertex receives a paired color. -/
theorem degree_two_three_pairs (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ)
    (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card V = D+4) (large : 6 ≤ D)
    (x y z : V) (yz : y ≠ z) (neigh : G.neighborFinset x = {y,z}) :
    ∃ c : G.Coloring (Fin (D+1)), (∀ i, colorClassSize (fun v => c v) i ≤ 2) ∧
      classesOfSize c 1 = D-2 ∧ colorClassSize (fun v => c v) (c x) = 2 ∧ c y ≠ c z := by
  classical
  have xy : G.Adj x y := (G.mem_neighborFinset x y).mp (neigh ▸ mem_insert_self _ _)
  have xz : G.Adj x z := (G.mem_neighborFinset x z).mp (neigh ▸ mem_insert_of_mem (mem_singleton_self _))
  let a : Away x := ⟨y,xy.ne.symm⟩
  let d : Away x := ⟨z,xz.ne.symm⟩
  have ad : a ≠ d := fun h => yz (congrArg Subtype.val h)
  let H := awayGraph G x ⊔ edge a d
  have degree (w : Away x) : (awayGraph G x).degree w ≤ D := by
    have := away_degree G x w
    have := cap w.val
    omega
  have lower (w : Away x) (h : G.Adj w.val x) : (awayGraph G x).degree w < D := by
    have eq := away_degree G x w
    rw [ite_eq_left h] at eq
    have := cap w.val
    omega
  have hdeg := bounded_after_addition (awayGraph G x) (D := D)
    (fun w => le_trans (le_of_eq (by congr 1; exact Subsingleton.elim _ _)) (degree w)) ad
    (lt_of_eq_of_lt (by congr 1; exact Subsingleton.elim _ _) (lower a xy.symm))
    (lt_of_eq_of_lt (by congr 1; exact Subsingleton.elim _ _) (lower d xz.symm))
  have size : Fintype.card (Away x) = D+3 := by
    have h := Fintype.card_congr (Equiv.optionSubtypeNe x)
    rw [Fintype.card_option] at h
    change Fintype.card (Away x)+1 = _ at h
    omega
  have hg (w : Away x) : H.degree w < D+1 := lt_of_eq_of_lt
    (by congr 1; exact Subsingleton.elim _ _) (Nat.lt_succ_of_le (hdeg w))
  have limit : Fintype.card (Away x) ≤ 2*(D+1) := by omega
  obtain ⟨p,_,single,_,bound⟩ := @pairSingletonColoring (Away x) H
    (inferInstance : Fintype (Away x)) (inferInstance : DecidableRel H.Adj) (D+1) (by omega) hg limit
  let A := univ.filter (fun i => colorClassSize (fun v => p v) i = 1)
  have align : A.card = classesOfSize p 1 :=
    (congrArg Finset.card (filter_congr_decidable _ _ _)).trans (classesOfSize_eq_card p 1).symm
  have singles : A.card = D-1 := by rw [align,single,size]; omega
  let used : Finset (Fin (D+1)) := {p a,p d}
  have small : used.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  obtain ⟨i,hi,unused⟩ := exists_mem_notMem_of_card_lt_card (show used.card < A.card by omega)
  have pi : colorClassSize (fun v => p v) i = 1 := (mem_filter.mp hi).2
  have avoids (w : Away x) (adj : G.Adj x w.val) : i ≠ p w := by
    have h := (G.mem_neighborFinset x w.val).mpr adj
    rw [neigh,mem_insert,mem_singleton] at h
    rcases h with ha | hd
    · have eq : w = a := Subtype.ext ha
      exact fun yes => unused (mem_insert.mpr (.inl (yes.trans (congrArg p eq))))
    · have eq : w = d := Subtype.ext hd
      exact fun yes => unused (mem_insert_of_mem (mem_singleton.mpr (yes.trans (congrArg p eq))))
  let paint (v : V) := if h : v = x then i else p ⟨v,h⟩
  have painted : paint x = i := by simp [paint]
  have rest (w : Away x) : paint w.val = p w := by simp [paint,w.property]
  let c : G.Coloring (Fin (D+1)) := Coloring.mk paint (by
    intro u v uv
    by_cases ux : u = x
    · subst u; rw [painted,rest ⟨v,uv.ne.symm⟩]; exact avoids _ uv
    by_cases vx : v = x
    · subst v; rw [painted,rest ⟨u,uv.ne⟩]; exact (avoids _ uv.symm).symm
    exact (rest ⟨u,ux⟩).symm ▸ (rest ⟨v,vx⟩).symm ▸ p.valid (show H.Adj ⟨u,ux⟩ ⟨v,vx⟩ from .inl uv))
  have count (j : Fin (D+1)) : colorClassSize (fun v => c v) j =
      colorClassSize (fun v => p v) j + if i = j then 1 else 0 := by
    have h := card_after_deleting_vertex x (fun v => paint v = j)
    simp only [rest,painted] at h
    exact h
  refine ⟨c,fun j => ?_,?_,?_,?_⟩
  · rw [count]
    by_cases eq : i = j
    · subst j; simp [pi]
    · have := bound j
      simp [eq]
      exact this
  · rw [classesOfSize_eq_card]
    have setEq : univ.filter (fun j => colorClassSize (fun v => c v) j = 1) = A.erase i := by
      ext j
      by_cases ji : j = i
      · subst j; simp [count,pi]
      · have ij : i ≠ j := fun eq => ji eq.symm
        simp [A,count,ji,ij]
    rw [setEq,card_erase_of_mem hi,singles]
    omega
  · change colorClassSize (fun v => c v) (paint x) = 2
    simp [painted,count,pi]
  · change paint y ≠ paint z
    rw [rest a,rest d]
    exact p.valid (show H.Adj a d from .inr ((edge_adj _ _ _ _).mpr ⟨.inl ⟨rfl,rfl⟩,ad⟩))

end Conformability
