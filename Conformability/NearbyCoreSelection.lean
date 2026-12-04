import Conformability.CoreBoundaryMove
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic

/-! Minimizing induced deficiency while preserving most of the one core, §5.5. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem compare_degreeInto {S W M : Finset V} (fixed : ∀ v ∉ M, v ∈ S → v ∈ W) (v : V) :
    degreeInto G S v ≤ degreeInto G W v + M.card := by
  have sub : S.filter (G.Adj v) ⊆ W.filter (G.Adj v) ∪ M := by
    intro u hu
    by_cases um : u ∈ M
    · exact mem_union_right _ um
    · exact mem_union_left _ (mem_filter.mpr ⟨fixed u um (mem_filter.mp hu).1,(mem_filter.mp hu).2⟩)
  exact (card_le_card sub).trans (card_union_le _ _)

theorem light_core_moves (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (W M : Finset V) :
    ∃ S : Finset V, (S \ W ∪ (W \ S)).card ≤ M.card ∧
      deficiency (G.induce (S : Set V)) D ≤ deficiency (G.induce (W : Set V)) D ∧
      (∀ v ∈ M, 2*boundaryLoad G D S v ≤ D) ∧
      ∀ v ∉ M, boundaryLoad G D S v ≤ boundaryLoad G D W v + M.card := by
  classical
  let cost (S : Finset V) := deficiency (G.induce (S : Set V)) D
  let agrees (S : Finset V) := ∀ v ∉ M, v ∈ S ↔ v ∈ W
  let possible (k : ℕ) := ∃ S, agrees S ∧ cost S = k
  have w : agrees W := fun _ _ => Iff.rfl
  have ne : ∃ k, possible k := ⟨cost W,W,w,rfl⟩
  obtain ⟨S,fix,eq⟩ := Nat.find_spec ne
  have optimal (T : Finset V) (ok : agrees T) : cost S ≤ cost T := eq ▸ Nat.find_min' ne ⟨T,ok,rfl⟩
  refine ⟨S,?_,optimal W w,?_,?_⟩
  · apply card_le_card
    intro u hu
    by_contra no
    rcases mem_union.mp hu with left | right
    · exact (mem_sdiff.mp left).2 ((fix u no).mp (mem_sdiff.mp left).1)
    · exact (mem_sdiff.mp right).2 ((fix u no).mpr (mem_sdiff.mp right).1)
  · intro v vm
    have sw : agrees (switchCore S v) := by
      intro u um
      have uv : u ≠ v := fun eq => um (eq.symm ▸ vm)
      by_cases inside : v ∈ S
      · simpa [switchCore,inside,uv] using fix u um
      · simpa [switchCore,inside,uv] using fix u um
    have min := optimal _ sw
    have move := switch_core_deficiency G D cap S v
    change cost (switchCore S v)+2*boundaryLoad G D S v = cost S+D at move
    omega
  · intro v nv
    have up := compare_degreeInto G (fun u nu => (fix u nu).mp) v
    have down := compare_degreeInto G (fun u nu => (fix u nu).mpr) v
    by_cases vs : v ∈ S
    · simp only [boundaryLoad,ite_eq_left vs,ite_eq_left ((fix v nv).mp vs)]
      omega
    · have vw : v ∉ W := fun mem => vs ((fix v nv).mpr mem)
      simpa only [boundaryLoad,ite_eq_right vs,ite_eq_right vw] using up

/-- In the minimizing core every original boundary degree is at most Δ/2
if the initial large-degree vertices are few enough. -/
theorem nearby_core_with_bounded_boundary (D : ℕ) (cap : ∀ v, G.degree v ≤ D) (W : Finset V) (t : ℝ)
    (room : ∀ m : ℕ, (m:ℝ)*t ≤ 2*deficiency (G.induce (W : Set V)) D → 2*(t+m) ≤ D) :
    ∃ S : Finset V, ((S \ W ∪ (W \ S)).card:ℝ)*t ≤ 2*deficiency (G.induce (W : Set V)) D ∧
      deficiency (G.induce (S : Set V)) D ≤ deficiency (G.induce (W : Set V)) D ∧
      ∀ v, 2*boundaryLoad G D S v ≤ D := by
  classical
  let M := univ.filter (fun v => t < (boundaryLoad G D W v:ℝ))
  have cover : (M.card:ℝ)*t ≤ 2*deficiency (G.induce (W : Set V)) D := calc
    _ = ∑ _v ∈ M,t := by simp
    _ ≤ ∑ v ∈ M,(boundaryLoad G D W v:ℝ) := sum_le_sum (fun v hv => (mem_filter.mp hv).2.le)
    _ ≤ ∑ v,(boundaryLoad G D W v:ℝ) := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
    _ ≤ _ := by exact_mod_cast total_boundary_load G D cap W
  obtain ⟨S,changeBound,cost,high,low⟩ := light_core_moves G D cap W M
  refine ⟨S,?_,cost,fun v => ?_⟩
  · by_cases ht : 0 ≤ t
    · exact (mul_le_mul_of_nonneg_right (by exact_mod_cast changeBound) ht).trans cover
    · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (le_of_not_ge ht)) (by positivity)
  by_cases vm : v ∈ M
  · exact high v vm
  · have old : (boundaryLoad G D W v:ℝ) ≤ t := le_of_not_gt (fun h => vm (mem_filter.mpr ⟨mem_univ _,h⟩))
    have lv : (boundaryLoad G D S v:ℝ) ≤ boundaryLoad G D W v + M.card := by exact_mod_cast low v vm
    have := room M.card cover
    exact_mod_cast (show 2*(boundaryLoad G D S v:ℝ) ≤ D by linarith)

end Conformability
