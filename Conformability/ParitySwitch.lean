import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The parity correction on the colors in §4.1.
An edge of the color tree stands for a permitted switch of its two colors
on the associated graph path. A coefficient in `ZMod 2` specifies whether to switch it. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]

noncomputable def switchEffect (chosen : T.edgeSet → ZMod 2) (v : V) : ZMod 2 :=
  ∑ e : T.edgeSet, if v ∈ (e : Sym2 V) then chosen e else 0

private noncomputable def unitAt (v w : V) : ZMod 2 := if w = v then 1 else 0

private theorem switchEffect_add (f g : T.edgeSet → ZMod 2) (v : V) :
    switchEffect T (fun e => f e + g e) v = switchEffect T f v + switchEffect T g v := by
  unfold switchEffect
  rw [← sum_add_distrib]
  exact sum_congr rfl fun e _ => by split_ifs <;> simp

private theorem path_switch {u v : V} (walk : T.Walk u v) :
    ∃ choice : T.edgeSet → ZMod 2, ∀ w, switchEffect T choice w = unitAt u w - unitAt v w := by
  classical
  induction walk with
  | nil => exact ⟨fun _ => 0, by simp [switchEffect]⟩
  | @cons u x v ux _ ih =>
    let e : T.edgeSet := ⟨s(u, x), ux⟩
    let single (f : T.edgeSet) : ZMod 2 := if f = e then 1 else 0
    have step (w : V) : switchEffect T single w = unitAt u w - unitAt x w := by
      have reduce : switchEffect T single w = (if w ∈ e.val then 1 else 0) := by
        unfold switchEffect
        rw [sum_eq_single e]
        · simp [single]
        · intro f _ hne
          simp [single, hne]
        · simp
      rw [reduce]
      by_cases hw : w = u
      · subst w; simp [unitAt, e, ux.ne]
      by_cases hx : w = x
      · subst w; simp [unitAt, e, hw, ZMod.neg_eq_self_mod_two]
      simp [unitAt, e, hw, hx]
    obtain ⟨f, hf⟩ := ih
    refine ⟨fun z => single z + f z, fun w => ?_⟩
    rw [switchEffect_add, step, hf]
    exact sub_add_sub_cancel _ _ _

/-- Every even pattern of outstanding demands can be corrected using the given
paths if their pairs of labels form a connected graph. In particular this applies to a tree. -/
theorem correct_parities_on_colors (connected : T.Connected) (odd : V → ZMod 2)
    (total : ∑ v, odd v = 0) :
    ∃ choice : T.edgeSet → ZMod 2, ∀ v, switchEffect T choice v = odd v := by
  classical
  obtain ⟨root⟩ := connected.nonempty
  have root_path (u : V) : ∃ f : T.edgeSet → ZMod 2,
      ∀ w, switchEffect T f w = unitAt u w - unitAt root w :=
    (connected u root).elim (path_switch T)
  choose f hf using root_path
  refine ⟨fun e => ∑ u, odd u * f u e, fun w => ?_⟩
  calc
    _ = ∑ u, odd u * switchEffect T (f u) w := by
      unfold switchEffect
      simp_rw [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro e _
      by_cases he : w ∈ (e : Sym2 V) <;> simp [he]
    _ = ∑ u, odd u * (unitAt u w - unitAt root w) := by simp_rw [hf]
    _ = odd w := by
      simp_rw [mul_sub]
      rw [sum_sub_distrib, ← sum_mul, total, zero_mul, sub_zero]
      simp [unitAt]

end Conformability
