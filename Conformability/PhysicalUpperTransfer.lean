import Conformability.CenterRowCounts

/-! Upper allocation at a physical center, with signed charge in original missing degrees. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Independently at each actual exceptional center, select its free edges for its
own family. The quota counts both the selected edges and its already fixed inner
edges. If any signed weight is lost, the loss is bounded by the missing-degree
estimate of Step 3. -/
theorem physical_center_selection (A U : Finset V) (D c r h own : ℕ) (z : Option V) (x : V)
    (hx : x ∈ U) (cap : ∀ v, G.degree v ≤ D)
    (lo : U.card ≤ own) (hi : own+U.card ≤ D) (family : c+r ≤ own)
    (ins : ((G.neighborFinset x).filter (fun v => x ∈ A ↔ v ∈ A)).card ≤ own)
    (gap : D-(crossNeighbors G A x).card ≤ c+h) :
    let fixed := ownFixed G A U D z x
    let T := free (graph G A U D) (exceptional G U D) (.inl x)
    let w := centerWeight G A D x
    ∃ row ⊆ T, fixed.card+row.card=own ∧
      ∃ loss : ℕ, (∑ e ∈ privateRow G A U D x ∪ internalRow G A U D x,w e) =
        (∑ e ∈ row,w e)+loss ∧
        (0 < loss → (loss:ℤ) ≤ (h:ℤ)-r+2*(crossFixed G A U D z x).card) := by
  intro fixed T w
  let J := graph G A U D
  let C := exceptional G U D
  let P := privateRow G A U D x
  let M := internalRow G A U D x
  let X := crossingRow G A U D x
  let n := (crossFixed G A U D z x).card
  have capF := ownFixed_le G A U D z x
  change fixed.card ≤ U.card at capF
  have partition := center_row_partition G A U D x hx
  obtain ⟨_,pm,px,mx,sumRows⟩ := partition
  change P.card+M.card+X.card+1=T.card at sumRows
  have fixedCap := card_inner_incidence_le J C (.inl x)
  have size := card_sdiff_add_card_inter (J.incidenceFinset (.inl x)) (inner J C)
  have dc := exceptional_degree G A U D cap (.inl x) (mem_map.mpr ⟨x,hx,rfl⟩)
  change J.degree (.inl x) = D+1 at dc
  rw [card_incidenceFinset_eq_degree,dc] at size
  change T.card + (J.incidenceFinset (.inl x) ∩ inner J C).card = D+1 at size
  have sizeC : C.card=U.card := card_map _
  rw [sizeC] at fixedCap
  have inside := center_internal_count G A U D z x hx
  change fixed.card+M.card = _+n at inside
  have avail : own ≤ fixed.card+P.card+M.card+X.card := by omega
  have int : fixed.card+M.card ≤ own+n := by omega
  have pSub : P ⊆ T := (filter_subset _ _).trans (erase_subset _ _)
  have mSub : M ⊆ T := filter_subset _ _
  have xSub : X ⊆ T := filter_subset _ _
  obtain ⟨row,sub,quota,loss,weight,bound,moved⟩ :=
    select_center_own J C (.inl x) P M X pSub mSub xSub pm px mx w
      (fun _ hp => (mem_filter.mp hp).2) (fun _ hm => (mem_filter.mp hm).2)
      (fun _ hh => (mem_filter.mp hh).2) fixed.card own n (capF.trans lo) avail int
  refine ⟨row,sub,quota,loss,weight,?_⟩
  intro pos
  have initial := center_initial_count G A U D z x hx (cap x)
  change fixed.card+P.card+M.card = (D-(crossNeighbors G A x).card)+n at initial
  have active := moved pos
  change (loss:ℤ) ≤ (h:ℤ)-r+2*n
  omega

end Conformability.BipartiteAuxiliary
