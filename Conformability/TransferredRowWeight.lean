import Conformability.InitialStarWeight

/-! Translating own-family transfer into the signed first-family count on both shores. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Passing from its own-family row to the first-family row preserves the transfer
loss on either shore. On the second shore the first family receives the complement;
unchosen crossing edges have weight zero and its dummy has weight minus one. -/
theorem first_row_after_transfer (A U : Finset V) (D : ℕ) (x : V) (hx : x ∈ U)
    (row : Finset (Sym2 (Vertex G D)))
    (sub : row ⊆ free (graph G A U D) (exceptional G U D) (.inl x)) (loss : ℕ)
    (cost : (∑ e ∈ privateRow G A U D x ∪ internalRow G A U D x, centerWeight G A D x e) =
      (∑ e ∈ row, centerWeight G A D x e)+loss) :
    let T := free (graph G A U D) (exceptional G U D) (.inl x)
    let w := signedEdge (sign G A ∅ D)
    let new := if x ∈ A then row else T \ row
    (∑ e ∈ upperBase G A U D ∩ T,w e) = (∑ e ∈ new,w e)+loss := by
  intro T w new
  rw [base_star G A U D x hx]
  by_cases a : x ∈ A
  · have eq (e) : centerWeight G A D x e = w e := by simp [centerWeight,ownSign,w,a]
    simpa [eq,new,a] using cost
  · let Q := privateRow G A U D x ∪ internalRow G A U D x
    let X := crossingRow G A U D x
    let z := zEdge G D x
    have eq (e) : centerWeight G A D x e = -w e := by simp [centerWeight,ownSign,w,a]
    simp_rw [eq,sum_neg_distrib] at cost
    change -(∑ e ∈ Q,w e) = -(∑ e ∈ row,w e)+loss at cost
    have parts := center_row_partition G A U D x hx
    obtain ⟨decomp,_,px,mx,_⟩ := parts
    change Q ∪ X = T.erase z at decomp
    have dis : Disjoint Q X := disjoint_union_left.mpr ⟨px,mx⟩
    have zero : ∑ e ∈ X,w e = 0 := by
      apply sum_eq_zero
      intro e he
      have value : centerWeight G A D x e=0 := (mem_filter.mp he).2
      rw [eq] at value
      omega
    have dum := dummy_free G A U D x hx
    have tot := sum_erase_add (s := T) w (a := z) dum.1
    rw [← decomp,sum_union dis,zero,add_zero] at tot
    have split := sum_sdiff_eq_sub (f := w) sub
    change (∑ e ∈ T \ row,w e) = (∑ e ∈ T,w e)-(∑ e ∈ row,w e) at split
    simp only [new,a,ite_false,sum_singleton]
    change w z = (∑ e ∈ T \ row,w e)+loss
    omega

end Conformability.BipartiteAuxiliary
