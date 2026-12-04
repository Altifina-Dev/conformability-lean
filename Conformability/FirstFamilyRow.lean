import Conformability.TransferredRowWeight

/-! The selected own-family row has exactly the required first-family degree. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def ownFamily (A : Finset V) (x : V) (D k : ℕ) := if x ∈ A then k else D+1-k

/-- Convert the own-family edge subset to first-family membership; the complement
on the second shore includes its dummy edge and preserves the center quota. -/
theorem first_quota (A U : Finset V) (D k : ℕ) (z : Option V) (x : V) (hx : x ∈ U)
    (cap : ∀ v, G.degree v ≤ D) (kcap : k ≤ D+1) (row : Finset (Sym2 (Vertex G D)))
    (sub : row ⊆ free (graph G A U D) (exceptional G U D) (.inl x))
    (count : (ownFixed G A U D z x).card+row.card=ownFamily A x D k) :
    let J := graph G A U D
    let C := exceptional G U D
    let S := fixedFirst G A U D z
    let T := free J C (.inl x)
    (J.incidenceFinset (.inl x) ∩ S).card+(if x ∈ A then row else T \ row).card=k := by
  intro J C S T
  let I := J.incidenceFinset (.inl x)
  let B := fixedAt G A U D x
  have cf : S ⊆ inner J C := filter_subset _ _
  have subF : I ∩ S ⊆ B := fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,cf (mem_inter.mp h).2⟩
  have total := card_sdiff_add_card_inter I (inner J C)
  have size := exceptional_degree G A U D cap (.inl x) (mem_map.mpr ⟨x,hx,rfl⟩)
  change J.degree (.inl x) = D+1 at size
  have ic : I.card = D+1 := (J.card_incidenceFinset_eq_degree _).trans size
  rw [ic] at total
  change T.card+B.card=D+1 at total
  change (I ∩ S).card+_ = k
  by_cases a : x ∈ A
  · have eq : ownFixed G A U D z x = I ∩ S := by
      ext e
      simp only [ownFixed,mem_filter,a,iff_true,mem_inter]
      exact ⟨fun h => ⟨(mem_inter.mp h.1).1,h.2⟩,fun h => ⟨subF (mem_inter.mpr h),h.2⟩⟩
    rw [eq,ownFamily,ite_eq_left a] at count
    simpa [a] using count
  · have eq : ownFixed G A U D z x = B \ (I ∩ S) := by
      ext e
      simp only [ownFixed,mem_filter,a,iff_false,mem_sdiff,mem_inter]
      constructor
      · exact fun h => ⟨h.1,fun v => h.2 v.2⟩
      · exact fun h => ⟨h.1,fun v => h.2 ⟨(mem_inter.mp h.1).1,v⟩⟩
    rw [eq,ownFamily,ite_eq_right a] at count
    rw [ite_eq_right a]
    have r := card_sdiff_add_card_eq_card sub
    change (T \ row).card+row.card=T.card at r
    have d := card_sdiff_add_card_eq_card subF
    omega

end Conformability.BipartiteAuxiliary
