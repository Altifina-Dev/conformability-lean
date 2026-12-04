import Conformability.WeightedBoundaryVertices
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Conformability.BoundaryGroups

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E]

/-- Group the positive-weight vertices of one shore. The degree bound at
the new vertices preserves König's matching decomposition. Each matching
on that shore then obeys the required weight estimate on the original
vertices; vertices of weight zero remain individual. -/
theorem weighted_boundary_identification (u : E → V) (w : V → ℝ) (s : ℕ) (pos : 0 < s)
    (nonneg : ∀ v, 0 ≤ w v) (B : ℝ) (bpos : 0 ≤ B) (bounded : ∀ v, w v ≤ B)
    (degrees : ∀ v, (requestClass u v).card ≤ s) :
    ∃ (m : ℕ) (a : V → Fin m),
      (∀ j, Fintype.card {e // a (u e)=j} ≤ s) ∧
      (∀ v x, w x=0 → a v=a x → v=x) ∧
      ∀ T : Finset E, Set.InjOn (a ∘ u) (T : Set E) →
        (s:ℝ)*(∑ v ∈ T.image u, w v) ≤ 2*s*B+2*(∑ v, ((requestClass u v).card:ℝ)*w v) := by
  classical
  let d (v : V) := (requestClass u v).card
  let posV := univ.filter (fun v => 0<w v)
  let rel (x y : V) := w y ≤ w x
  let : IsTrans V rel := ⟨fun _ _ _ a b => b.trans a⟩
  let : Std.Total rel := ⟨fun x y => le_total (w y) (w x)⟩
  let xs := posV.toList.mergeSort (fun x y => decide (rel x y))
  have perm : xs.Perm posV.toList := List.mergeSort_perm ..
  have nd : xs.Nodup := perm.nodup_iff.mpr posV.nodup_toList
  have xsMem (x : V) : x∈xs ↔ 0<w x := by rw [perm.mem_iff]; simp [posV]
  obtain ⟨p⟩ := pack d s xs (fun x _ => degrees x)
  obtain ⟨a,unseen,alone,_,ldeg,one⟩ := merge_weighted_vertices u d s xs p nd (fun _ => le_rfl) degrees
  let rename := Fintype.equivFin (V ⊕ ↥p.groups.toFinset)
  refine ⟨_,rename ∘ a,?_,?_,?_⟩
  · intro j
    let j' := rename.symm j
    let f (z : {e // (rename ∘ a) (u e) = j}) : {e // a (u e)=j'} :=
      ⟨z.val,rename.eq_symm_apply.mpr z.property⟩
    exact (Fintype.card_le_of_injective f (fun x y h => Subtype.ext
      (congrArg (fun z : {e // a (u e)=j'} => z.val) h))).trans (ldeg j')
  · intro v x wx h
    have old := unseen x (fun hh => (xsMem x).mp hh |>.ne' wx)
    exact alone v x ((rename.injective h).trans old)
  · intro T inj
    have inj' : Set.InjOn (a ∘ u) (T : Set E) := fun _ h _ k eq => inj h k (congrArg rename eq)
    let hit := T.image u
    let selected (v : V) := decide (v∈hit)
    have sort : xs.Pairwise rel := List.pairwise_mergeSort' rel _
    have est := p.weight_bound w nonneg pos selected sort B bpos (fun v _ => bounded v) (one T inj')
    have weight : ((xs.filter selected).map w).sum = ∑ v ∈ hit, w v := by
      rw [← List.sum_toFinset w (nd.filter _)]
      refine sum_subset ?_ ?_
      · intro v hv; exact of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp hv)).2
      · intro v hv hn
        by_contra nz
        apply hn
        exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨(xsMem v).mpr (lt_of_le_of_ne (nonneg v) (fun h => nz h.symm)),
          decide_eq_true hv⟩)
    have massBound : mass d w xs ≤ ∑ v, (d v:ℝ)*w v := by
      unfold mass
      rw [← List.sum_toFinset _ nd]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun v _ _ => mul_nonneg (Nat.cast_nonneg _) (nonneg v))
    rw [weight] at est
    exact est.trans (by change _ ≤ 2*(s:ℝ)*B+2*(∑ v, (d v:ℝ)*w v); linarith)

end Conformability.BoundaryGroups
