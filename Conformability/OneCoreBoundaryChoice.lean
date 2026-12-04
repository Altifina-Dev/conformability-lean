import Conformability.NearbyCoreSelection

/-! The optional last move in §5.5 Step 2 and its two possible boundary outcomes. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

/-- The boundary parity target for a core with at least Δ+1 vertices. -/
def boundaryParityTarget (D s : ℕ) := if s%2=1 then s-(D+1) else 2*(D+1)-s

private theorem neighboring_targets (D s t : ℕ) (large : D+2 ≤ s) (order : s+1 ≤ 2*D)
    (near : t+1=s ∨ t=s+1) : D ≤ boundaryParityTarget D s + boundaryParityTarget D t := by
  unfold boundaryParityTarget
  split <;> split <;> omega

private theorem switch_card {V : Type*} [DecidableEq V] (S : Finset V) (v : V) :
    (switchCore S v).card+1=S.card ∨ (switchCore S v).card=S.card+1 := by
  by_cases inside : v ∈ S
  · exact .inl (by simpa only [switchCore,ite_eq_left inside] using card_erase_add_one inside)
  · exact .inr (by simp [switchCore,inside])

private theorem switch_diff {V : Type*} [DecidableEq V] (S W : Finset V) (v : V) :
    ((switchCore S v \ W) ∪ (W \ switchCore S v)).card ≤ ((S \ W) ∪ (W \ S)).card+1 := by
  let Z := S \ W ∪ (W \ S)
  have sub : (switchCore S v \ W) ∪ (W \ switchCore S v) ⊆ insert v Z := by
    intro x hx
    by_cases xv : x = v
    · exact xv ▸ mem_insert_self _ _
    · apply mem_insert_of_mem
      by_cases inside : v ∈ S
      · simpa [switchCore,inside,Z,xv] using hx
      · simpa [switchCore,inside,Z,xv] using hx
  exact (card_le_card sub).trans (card_insert_le ..)

/-- Either the resulting core is strictly below its parity target, or it
keeps the original deficiency bound, Δ/2 load bound and the cut-coloring inequality. -/
theorem final_core_move {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (W S : Finset V) (cap : ∀ v, G.degree v ≤ D) (large : D+2 ≤ S.card)
    (order : S.card+1 ≤ 2*D) (original : deficiency (G.induce (S : Set V)) D ≤ deficiency (G.induce (W : Set V)) D)
    (light : ∀ v, 2*boundaryLoad G D S v ≤ D) :
    ∃ T : Finset V, (T \ W ∪ (W \ T)).card ≤ (S \ W ∪ (W \ S)).card+1 ∧
      (deficiency (G.induce (T : Set V)) D < boundaryParityTarget D T.card ∨
        (deficiency (G.induce (T : Set V)) D ≤ deficiency (G.induce (W : Set V)) D ∧
         (∀ v, 2*boundaryLoad G D T v ≤ D) ∧
         (boundaryParityTarget D T.card < deficiency (G.induce (T : Set V)) D →
          ∀ v, 2*boundaryLoad G D T v ≤ deficiency (G.induce (T : Set V)) D + boundaryParityTarget D T.card))) := by
  classical
  let e := deficiency (G.induce (S : Set V)) D
  let p := boundaryParityTarget D S.card
  by_cases bad : p < e ∧ ∃ v, e+p < 2*boundaryLoad G D S v
  · obtain ⟨_,v,high⟩ := bad
    refine ⟨switchCore S v,switch_diff S W v,.inl ?_⟩
    have moved := switch_core_deficiency G D cap S v
    have sum := neighboring_targets D S.card (switchCore S v).card large order (switch_card S v)
    change D ≤ p + _ at sum
    change _ + 2*boundaryLoad G D S v = e+D at moved
    omega
  · refine ⟨S,by omega,.inr ⟨original,light,fun excess v => ?_⟩⟩
    exact le_of_not_gt (fun over => bad ⟨excess,v,over⟩)

end Conformability
