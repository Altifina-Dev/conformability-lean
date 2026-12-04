import Conformability.ReserveVertexAssembly
import Conformability.ReservedColumnCounts
import Conformability.PreparedShoreAssignment

/-! Completing a physically assigned and vertex-labeled cut in all §6 parity cases. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem original_ordinary_shore (S U : Finset V) (D : ℕ) :
    (shore S U).map (ordinaryInclusion G U D)=originals G D (S \ U) := by
  let inc := Function.Embedding.subtype (fun v => v ∉ U)
  have eq : (shore S U).map inc=S \ U := by
    ext x
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp h
      exact mem_sdiff.mpr ⟨mem_shore.mp hv,v.property⟩
    · intro h
      obtain ⟨s,u⟩ := mem_sdiff.mp h
      exact mem_map.mpr ⟨⟨x,u⟩,mem_shore.mpr s,rfl⟩
  change (shore S U).map (inc.trans Function.Embedding.inl)=(S \ U).map Function.Embedding.inl
  rw [← Finset.map_map,eq]

theorem finish_prepared_shores :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (A U : Finset V) (D j p t M E : ℕ)
      (prep : Preparation G A U D j p) (res : OrdinaryReserve G A U D j p prep)
      (colors : AssignedShoreLabels G A U D j p prep res),
      let n := max (A \ U).card (Aᶜ \ U).card
      j ≤ D+1 → (∀ v,G.degree v ≤ D) → (∀ v ∉ U,D-(crossNeighbors G A v).card ≤ t) →
      N ≤ n → 5*n ≤ 6*(D-t-U.card) → (t+U.card+1:ℕ) ≤ η*n → (2*E+(M+2*p):ℕ) ≤ η*n →
      (∀ i, (colorClass prep.first.coloring i).card ≤ E) → (∀ i, (colorClass prep.second.coloring i).card ≤ E) →
      (∀ i, (univ.filter (fun v => colors.left v=i)).card ≤ M) →
      (∀ i, (univ.filter (fun v => colors.right v=i)).card ≤ M) → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η,hη,N,finish⟩ := complete_ordinary_palettes
  refine ⟨η,hη,N,?_⟩
  intro V _ _ G _ A U D j p t M E prep res colors n le cap small large dense rows cols edgeL edgeR classL classR
  let Z := res.positions
  let Q := U ∪ Z
  let owners := assignedCenterLabels G A U D j p prep
  let S := originals G D (A \ U)
  let T := originals G D (Aᶜ \ U)
  have offL (nz : Z.Nonempty) (x) : Sum.inl (colors.left x) ≠ res.color := by
    intro eq
    obtain ⟨v,hv⟩ := nz
    have zero := (res.first _ eq.symm v hv).1
    have count := colors.leftCount (colors.left x)
    have pos := card_pos.mpr (show (univ.filter (fun w => colors.left w=colors.left x)).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    omega
  have offR (nz : Z.Nonempty) (x) : Sum.inr (colors.right x) ≠ res.color := by
    intro eq
    obtain ⟨v,hv⟩ := nz
    have zero := (res.second _ eq.symm v hv).1
    have count := colors.rightCount (colors.right x)
    have pos := card_pos.mpr (show (univ.filter (fun w => colors.right w=colors.right x)).Nonempty from
      ⟨x,mem_filter.mpr ⟨mem_univ _,rfl⟩⟩)
    omega
  obtain ⟨vc,old,fixed,left,right⟩ := glue_reserved_labels G A U Z res.color owners res.outside res.independent res.away
    colors.left colors.right colors.leftOwner colors.rightOwner offL offR
  have tab := reserved_column_counts A U Z res.color p vc colors.left colors.right fixed left right res.leftSize res.rightSize
  have safeL (v : Ordinary U) (i : Fin j) (h : firstLabel (vc v.val)=some i) :
      i ∈ missingColors _ prep.first.coloring (Sum.inl v.val) := by
    have c := (first_label_iff _ _).mp h
    by_cases hz : v.val ∈ Z
    · exact (res.first i ((fixed _ hz).symm.trans c) v.val hz).2
    have out : v.val ∉ Q := fun hv => (mem_union.mp hv).elim v.property hz
    by_cases hv : v.val ∈ A
    · have h' := right ⟨v.val,mem_sdiff.mpr ⟨hv,out⟩⟩
      exact (Sum.inr_ne_inl (h'.symm.trans c)).elim
    · let x : (Aᶜ \ Q : Finset V) := ⟨v.val,mem_sdiff.mpr ⟨mem_compl.mpr hv,out⟩⟩
      have eq := Sum.inl.inj ((left x).symm.trans c)
      exact eq ▸ colors.leftSafe x
  have safeR (v : Ordinary U) (i : Fin (D+1-j)) (h : secondLabel (vc v.val)=some i) :
      i ∈ missingColors _ prep.second.coloring (Sum.inl v.val) := by
    have c := (second_label_iff _ _).mp h
    by_cases hz : v.val ∈ Z
    · exact (res.second i ((fixed _ hz).symm.trans c) v.val hz).2
    have out : v.val ∉ Q := fun hv => (mem_union.mp hv).elim v.property hz
    by_cases hv : v.val ∈ A
    · let x : (A \ Q : Finset V) := ⟨v.val,mem_sdiff.mpr ⟨hv,out⟩⟩
      have eq := Sum.inr.inj ((right x).symm.trans c)
      exact eq ▸ colors.rightSafe x
    · have h' := left ⟨v.val,mem_sdiff.mpr ⟨mem_compl.mpr hv,out⟩⟩
      exact (Sum.inl_ne_inr (h'.symm.trans c)).elim
  apply finish G A U D j (D+1-j) t (M+2*p) E prep.edges prep.first.coloring prep.second.coloring vc
    (by omega) cap small (by simpa [n] using large) (by simpa [n] using dense) (by simpa [n] using rows)
    (by simpa [n] using cols) old safeL safeR _ _ edgeL edgeR
    (fun i => (tab.1 i).2.trans (Nat.add_le_add_right (classL i) _))
    (fun i => (tab.2 i).2.trans (Nat.add_le_add_right (classR i) _))
  · intro i
    rw [original_ordinary_shore,original_ordinary_shore,(tab.1 i).1,colors.leftCount,neg_neg]
  · intro i
    rw [original_ordinary_shore,original_ordinary_shore,(tab.2 i).1,colors.rightCount]

end Conformability.BipartiteAuxiliary
