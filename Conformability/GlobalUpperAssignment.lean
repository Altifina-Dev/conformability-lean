import Conformability.FirstFamilyRow
import Conformability.InitialFixedWeight
import Conformability.AllocationPartition
import Conformability.AssembleUpperEdges
import Conformability.UpperTransferLoss

/-! The global upper assignment of §6 from the original center and missing-edge degrees. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def centersEquiv (U : Finset V) (D : ℕ) : U ≃ exceptional G U D :=
  Equiv.ofBijective (fun x => ⟨Sum.inl x.val,mem_map.mpr ⟨x.val,x.property,rfl⟩⟩)
    ⟨fun _ _ h => Subtype.ext (Sum.inl.inj (congrArg Subtype.val h)),fun y => by
      obtain ⟨x,hx,eq⟩ := mem_map.mp y.property
      exact ⟨⟨x,hx⟩,Subtype.ext eq⟩⟩

/-- Assemble the transfers from all physical centers, protecting a largest missing-degree
center when there is one. The resulting single first-family edge set has the required
center degrees and loses at most `m-r` units of original-end weight from the baseline. -/
theorem upper_assignment_loss (A U : Finset V) (D k c r : ℕ) (M : SimpleGraph V) [DecidableRel M.Adj]
    (cap : ∀ v, G.degree v ≤ D) (kcap : k ≤ D+1)
    (lo : ∀ x ∈ U, U.card ≤ ownFamily A x D k) (hi : ∀ x ∈ U, ownFamily A x D k+U.card ≤ D)
    (family : ∀ x ∈ U, c+r ≤ ownFamily A x D k)
    (inside : ∀ x ∈ U, ((G.neighborFinset x).filter (fun v => x ∈ A ↔ v ∈ A)).card ≤ ownFamily A x D k)
    (gap : ∀ x ∈ U, D-(crossNeighbors G A x).card ≤ c+M.degree x)
    (margin : 6*U.card+1 < r) (enough : r ≤ M.edgeFinset.card) :
    let J := graph G A U D
    let C := exceptional G U D
    let w := signedEdge (sign G A ∅ D)
    ∃ (z : Option V) (F : Finset (Sym2 (Vertex G D))), F ⊆ J.edgeFinset ∧
      F ∩ inner J C = fixedFirst G A U D z ∧ (∀ u ∈ C, (J.incidenceFinset u ∩ F).card=k) ∧
      (∑ e ∈ upperBase G A U D,w e) ≤ (∑ e ∈ F,w e)+(M.edgeFinset.card:ℤ)-r := by
  intro J C w
  have protectedChoice : ∃ z : Option V, ∀ x ∈ U, 0 < (crossFixed G A U D z x).card →
      ∃ v ∈ U, v ≠ x ∧ M.degree x ≤ M.degree v := by
    by_cases nonempty : U.Nonempty
    · obtain ⟨v,hv,choose⟩ := protects_largest M U nonempty
      refine ⟨some v,choose (fun x => (crossFixed G A U D (some v) x).card) ?_⟩
      rw [protected_crossing_empty,card_empty]
    · exact ⟨none,fun x hx => (nonempty ⟨x,hx⟩).elim⟩
  obtain ⟨z,protect⟩ := protectedChoice
  let S := fixedFirst G A U D z
  let B := upperBase G A U D
  let O := B ∩ ordinary J C
  let inc := centersEquiv G U D
  choose row sub cnt loss charge atCenter using fun u : U =>
    physical_center_selection G A U D c r (M.degree u.val) (ownFamily A u.val D k) z u.val u.property cap
      (lo _ u.property) (hi _ u.property) (family _ u.property) (inside _ u.property) (gap _ u.property)
  let new (u : U) := if u.val ∈ A then row u else free J C (.inl u.val) \ row u
  let T (v : C) := new (inc.symm v)
  have incl (u : U) : new u ⊆ free J C (.inl u.val) := by
    dsimp only [new]
    split <;> first | exact sub u | exact sdiff_subset
  have each (u : U) : (J.incidenceFinset (.inl u.val) ∩ S).card+(new u).card=k :=
    first_quota G A U D k z u.val u.property cap kcap _ (sub u) (cnt u)
  have transfer (u : U) : (∑ e ∈ B ∩ free J C (.inl u.val),w e) = (∑ e ∈ new u,w e)+(loss u:ℤ) :=
    first_row_after_transfer G A U D u.val u.property _ (sub u) _ (charge u)
  have sT (v : C) : T v ⊆ free J C v.val := by
    obtain ⟨u,rfl⟩ := inc.surjective v
    change new (inc.symm (inc u)) ⊆ free J C (.inl u.val)
    rw [Equiv.symm_apply_apply]
    exact incl u
  have qT (v : C) : (J.incidenceFinset v.val ∩ S).card+(T v).card=k := by
    obtain ⟨u,rfl⟩ := inc.surjective v
    change (J.incidenceFinset (.inl u.val) ∩ S).card+(new (inc.symm (inc u))).card=k
    rw [Equiv.symm_apply_apply]
    exact each u
  obtain ⟨F,subF,fixed,quota,weight⟩ := assemble_assignment J C S O k (filter_subset _ _) inter_subset_right T sT qT
  let l (x : V) := if h : x ∈ U then (loss ⟨x,h⟩:ℤ) else 0
  let active := U.filter (fun x => 0 < l x)
  have lsum : (∑ u : U,(loss u:ℤ)) = ∑ x ∈ active,l x := by
    calc
      _ = ∑ u : U,l u.val := sum_congr rfl fun u _ => by simp [l,u.property]
      _ = ∑ x ∈ U,l x := (sum_subtype U (fun _ => Iff.rfl) l).symm
      _ = _ := by
        symm
        apply sum_subset_zero_on_sdiff (filter_subset _ _)
        · intro x hx
          obtain ⟨inU,outside⟩ := mem_sdiff.mp hx
          have neg : ¬0<l x := fun p => outside (mem_filter.mpr ⟨inU,p⟩)
          have val : l x = loss ⟨x,inU⟩ := by simp [l,inU]
          omega
        · intro _ _
          rfl
  have global := total_transfer_loss M U active (filter_subset _ _) (r:ℤ) (by exact_mod_cast margin)
    (by exact_mod_cast enough) (fun x => (crossFixed G A U D z x).card)
    (fun x _ => crossFixed_le G A U D z x) (fun x hx => protect x (mem_filter.mp hx).1) l (by
      intro x hx
      obtain ⟨hU,pos⟩ := mem_filter.mp hx
      have val : l x = loss ⟨x,hU⟩ := by simp [l,hU]
      rw [val] at pos ⊢
      exact atCenter ⟨x,hU⟩ (by exact_mod_cast pos))
  have base := sum_allocation_partition J C B (upperBase_subset G A U D) w
  have keep := fixed_weight G A U D z
  have selected := weight w
  have sums := sum_congr (s₁ := (univ : Finset U)) rfl (fun u _ => transfer u)
  rw [sum_add_distrib,lsum] at sums
  have left := inc.sum_comp (fun v : C => ∑ e ∈ B ∩ free J C v.val,w e)
  have right := inc.sum_comp (fun v : C => ∑ e ∈ T v,w e)
  simp only [T,Equiv.symm_apply_apply] at right
  change (∑ u : U, ∑ e ∈ B ∩ free J C (.inl u.val),w e) = _ at left
  change (∑ e ∈ S,w e) = ∑ e ∈ B ∩ inner J C,w e at keep
  change (∑ e ∈ F,w e) = (∑ e ∈ S,w e)+(∑ e ∈ B ∩ ordinary J C,w e)+_ at selected
  change (∑ u : U,∑ e ∈ new u,w e) = ∑ v : C,∑ e ∈ T v,w e at right
  rw [← left,← keep,sums,right] at base
  refine ⟨z,F,subF,fixed,quota,?_⟩
  change (∑ e ∈ B,w e) ≤ (∑ e ∈ F,w e)+(M.edgeFinset.card:ℤ)-r
  omega

end Conformability.BipartiteAuxiliary
