import Conformability.UpperBaseEdges
import Mathlib.Tactic.Linarith

/-! The exact upper-assignment margin above the original-end target in §6, Step 3. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem shore_deficit_sum (A : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D) :
    (∑ u ∈ A, (D-(crossNeighbors G A u).card)) + edgeCutSize G A = A.card*D := by
  have side : (∑ u ∈ A, (crossNeighbors G A u).card) = edgeCutSize G A := by
    apply sum_congr rfl
    intro u hu
    congr 1
    ext z
    simp [crossNeighbors,hu]
  rw [← side,← sum_add_distrib]
  calc
    _ = ∑ _u ∈ A, D := sum_congr rfl fun u _ => Nat.sub_add_cancel
      (((card_le_card (filter_subset _ _)).trans (G.card_neighborFinset_eq_degree u).le).trans (cap u))
    _ = _ := by simp

/-- At the specified near-balanced maximum-cut sizes, the actual starting edge set
has at least `m-(k-c)` spare units of original-end weight above its target. -/
theorem upperBase_margin (A U : Finset V) (D k c m : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (pos : 1 ≤ c) (part₁ : A.card+1 = D+c) (part₂ : Aᶜ.card+c = D)
    (missing : edgeCutSize G A + m = A.card*Aᶜ.card) (half : 2*k ≤ D+1) :
    ((Aᶜ \ U).card:ℤ)+k*((A.card:ℤ)-Aᶜ.card)+(m-(k-c:ℤ)) ≤
      ∑ e ∈ upperBase G A U D, signedEdge (sign G A ∅ D) e := by
  rw [upperBase_weight G A U D cap]
  have sum := shore_deficit_sum G A D cap
  have split : (Aᶜ \ U).card + (U \ A).card = Aᶜ.card := by
    have eq : U \ A = Aᶜ ∩ U := by ext v; simp [and_comm]
    rw [eq]
    exact card_sdiff_add_card_inter _ _
  let a : ℤ := A.card
  let b : ℤ := Aᶜ.card
  let s := ∑ u ∈ A, ((D-(crossNeighbors G A u).card:ℕ):ℤ)
  have ds : s + edgeCutSize G A = a*D := by dsimp [s,a]; exact_mod_cast sum
  have dm : (edgeCutSize G A:ℤ)+m = a*b := by dsimp [a,b]; exact_mod_cast missing
  have da : a+1 = D+(c:ℤ) := by dsimp [a]; exact_mod_cast part₁
  have db : b+c = (D:ℤ) := by dsimp [b]; exact_mod_cast part₂
  have dspl : ((Aᶜ \ U).card:ℤ)+(U \ A).card = b := by dsimp [b]; exact_mod_cast split
  have hc : (0:ℤ) ≤ c-1 := by omega
  have hhalf : (0:ℤ) ≤ c+(D:ℤ)-2*k := by omega
  change ((Aᶜ \ U).card:ℤ)+k*(a-b)+(m-(k-c:ℤ)) ≤ s-(U \ A).card
  nlinarith only [ds,dm,dspl,mul_nonneg hc hhalf,
    congrArg (fun z : ℤ => z*(a:ℤ)) db,congrArg (fun z : ℤ => z*(k:ℤ)) da,
    congrArg (fun z : ℤ => z*(k:ℤ)) db,congrArg (fun z : ℤ => z*(c:ℤ)) da,da,db]

end Conformability.BipartiteAuxiliary
