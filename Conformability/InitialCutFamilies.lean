import Conformability.MissingCutGraph
import Mathlib.Basic.Real.Basic

/-! The initial two family sizes, maximum cut, and small-missing-edge dichotomy of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem maximum_cut_with_large_first_shore :
    ∃ A : Finset V, Aᶜ.card ≤ A.card ∧ ∀ S, edgeCutSize G S ≤ edgeCutSize G A := by
  obtain ⟨S,_,best⟩ := exists_max_image (univ : Finset (Finset V)) (edgeCutSize G) univ_nonempty
  by_cases order : Sᶜ.card ≤ S.card
  · exact ⟨S,order,fun X => best X (mem_univ _)⟩
  · exact ⟨Sᶜ,by rw [compl_compl]; omega,fun X => by rw [edgeCutSize_compl]; exact best X (mem_univ _)⟩

private theorem cut_cap (S : Finset V) (D : ℕ) (cap : ∀ v,G.degree v ≤ D) : edgeCutSize G S ≤ S.card*D := by
  unfold edgeCutSize
  calc
    _ ≤ ∑ _v ∈ S,D := sum_le_sum fun v _ =>
      (card_le_card sdiff_subset).trans ((G.card_neighborFinset_eq_degree v).le.trans (cap v))
    _ = _ := by simp

/-- At the full order, orient a maximum cut and recover the actual imbalance c,
the missing edge count, and the total crossing deficit directly from its size. -/
theorem full_order_maximum_cut (D : ℕ) (cap : ∀ v,G.degree v ≤ D) (order : Fintype.card V+1=2*D)
    (η : ℝ) (given : ∃ S : Finset V, (1-η)*(D:ℝ)^2 ≤ edgeCutSize G S) :
    ∃ (A : Finset V) (c m : ℕ), (∀ S, edgeCutSize G S ≤ edgeCutSize G A) ∧
      1 ≤ c ∧ A.card+1=D+c ∧ Aᶜ.card+c=D ∧ edgeCutSize G A+m=A.card*Aᶜ.card ∧
      (c:ℝ) ≤ η*D ∧ ((Fintype.card V*D-2*edgeCutSize G A:ℕ):ℝ) ≤ 2*η*(D:ℝ)^2 := by
  obtain ⟨A,orient,best⟩ := maximum_cut_with_large_first_shore G
  obtain ⟨S,start⟩ := given
  have large := start.trans (by exact_mod_cast best S : (edgeCutSize G S:ℝ) ≤ edgeCutSize G A)
  have size : A.card+Aᶜ.card=Fintype.card V := by simp
  let c := D-Aᶜ.card
  let m := (missingGraph G A).edgeFinset.card
  have num := missing_edge_count G A
  have small := cut_cap G Aᶜ D cap
  rw [edgeCutSize_compl] at small
  have pos : 0 < (D:ℝ) := by exact_mod_cast (show 0<D by omega)
  have cc : Aᶜ.card+c=D := by dsimp [c]; omega
  have bd : (edgeCutSize G A:ℝ) ≤ (Aᶜ.card:ℝ)*D := by exact_mod_cast small
  have castc : (Aᶜ.card:ℝ)+c=D := by exact_mod_cast cc
  have ca : (c:ℝ) ≤ η*D := by
    apply (mul_le_mul_iff_left₀ pos).mp
    nlinarith only [large,bd,congrArg (fun x : ℝ => x*D) castc]
  have degrees := total_cross_deficit G A D cap
  have ne : 2*edgeCutSize G A ≤ Fintype.card V*D := by omega
  have castOrder : (Fintype.card V:ℝ)+1=2*(D:ℝ) := by exact_mod_cast order
  refine ⟨A,c,m,best,by dsimp [c]; omega,by omega,cc,by dsimp [m]; omega,ca,?_⟩
  rw [Nat.cast_sub ne]
  push_cast
  nlinarith [congrArg (fun x : ℝ => x*D) castOrder]

theorem initial_family_bounds (A : Finset V) (D c m : ℕ) (cap : ∀ v,G.degree v ≤ D)
    (best : ∀ S, edgeCutSize G S ≤ edgeCutSize G A)
    (first : 1 ≤ c) (part₁ : A.card+1=D+c) (part₂ : Aᶜ.card+c=D)
    (missing : edgeCutSize G A+m=A.card*Aᶜ.card) (big : D ≤ 2*Aᶜ.card) :
    let k := min ((D+1)/2) (m+1)
    2*k ≤ D+1 ∧ k-c ≤ m ∧
      (∀ x, ((G.neighborFinset x).filter (fun v => x ∈ A ↔ v ∈ A)).card ≤ k) ∧
      (k < (D+1)/2 → c=1 ∧ A.card=D ∧ Aᶜ.card+1=D ∧ k=m+1) := by
  intro k
  have capB := cut_cap G Aᶜ D cap
  rw [edgeCutSize_compl] at capB
  have gap (h : k < (D+1)/2) : c=1 ∧ A.card=D ∧ Aᶜ.card+1=D ∧ k=m+1 := by
    have eq : k=m+1 := by dsimp [k] at *; omega
    by_cases single : c=1
    · exact ⟨single,by omega,by omega,eq⟩
    · have ad : D+1 ≤ A.card := by omega
      have prod := Nat.mul_le_mul_right Aᶜ.card ad
      rw [Nat.add_mul,Nat.one_mul] at prod
      rw [Nat.mul_comm Aᶜ.card D] at capB
      omega
  refine ⟨by dsimp [k]; omega,by dsimp [k]; omega,?_,gap⟩
  intro x
  let i := ((G.neighborFinset x).filter (fun v => x∈A ↔ v∈A)).card
  let d := (crossNeighbors G A x).card
  have eq := card_filter_add_card_filter_not (s := G.neighborFinset x) (fun v => x∈A ↔ v∈A)
  change i+d=(G.neighborFinset x).card at eq
  rw [G.card_neighborFinset_eq_degree] at eq
  have h := maximum_cut_local G A best x
  change G.degree x ≤ 2*d at h
  have limit := cap x
  change i ≤ k
  by_cases b : k < (D+1)/2
  · obtain ⟨_,a,b',ks⟩ := gap b
    have miss := missing_degree G A x
    have num := missing_edge_count G A
    have vert := card_le_card ((missingGraph G A).incidenceFinset_subset x)
    rw [card_incidenceFinset_eq_degree] at vert
    change (missingGraph G A).degree x+d=_ at miss
    split at miss <;> omega
  · dsimp [k] at *
    omega

end Conformability.BipartiteAuxiliary
