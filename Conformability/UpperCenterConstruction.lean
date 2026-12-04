import Conformability.UpperTransfer

/-! Local construction on the actual free incident edge set at an exceptional center. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- At one center, the own-family weight is +1 on private edges, +2 on internal
edges, and zero on ordinary crossing edges. Fixed exceptional assignments and a
fixed opposite-family dummy edge are accounted for separately. The chosen own-family
free edges attain the center quota and cost at most the excess plus the number
of fixed own-color crossing edges. -/
theorem select_center_own (C : Finset V) (u : V) (P M X : Finset (Sym2 V))
    (pSub : P ⊆ free J C u) (mSub : M ⊆ free J C u) (xSub : X ⊆ free J C u)
    (pm : Disjoint P M) (px : Disjoint P X) (mx : Disjoint M X)
    (w : Sym2 V → ℤ) (privWeight : ∀ e ∈ P, w e = 1)
    (intWeight : ∀ e ∈ M, w e = 2) (crossWeight : ∀ e ∈ X, w e = 0)
    (fixed own crossed : ℕ) (room : fixed ≤ own)
    (possible : own ≤ fixed+P.card+M.card+X.card) (internal : fixed+M.card ≤ own+crossed) :
    ∃ T ⊆ free J C u, fixed+T.card=own ∧
      ∃ loss : ℕ, (∑ e ∈ P ∪ M,w e) = (∑ e ∈ T,w e)+loss ∧
        (loss ≤ (fixed+P.card+M.card-own)+crossed) ∧
        (loss > 0 → fixed+P.card+M.card > own) := by
  obtain ⟨p,hp,m,hm,x,hx,amount,_,deg,bound,_,_⟩ :=
    transfer_at_center P M X fixed own crossed room possible internal
  let T := ((P \ p) ∪ (M \ m)) ∪ x
  have pm' : Disjoint (P \ p) (M \ m) := pm.mono sdiff_subset sdiff_subset
  have xi : Disjoint ((P \ p) ∪ (M \ m)) x :=
    disjoint_union_left.mpr ⟨px.mono sdiff_subset hx,mx.mono sdiff_subset hx⟩
  have size : T.card = (P \ p).card + (M \ m).card + x.card := by
    dsimp only [T]
    rw [card_union_of_disjoint xi,card_union_of_disjoint pm']
  refine ⟨T,union_subset (union_subset (sdiff_subset.trans pSub) (sdiff_subset.trans mSub)) (hx.trans xSub),
    by rw [size]; omega,p.card+2*m.card,?_,bound,?_⟩
  · have zero : ∑ e ∈ x, w e = 0 := sum_eq_zero fun e he => crossWeight e (hx he)
    have one : ∑ e ∈ P, w e = (P.card:ℤ) := by rw [sum_congr rfl privWeight]; simp
    have two : ∑ e ∈ M, w e = 2*(M.card:ℤ) := by rw [sum_congr rfl intWeight]; simp [mul_comm]
    have one' : ∑ e ∈ P \ p, w e = ((P \ p).card:ℤ) := by
      rw [sum_congr rfl (fun e he => privWeight e (sdiff_subset he))]
      simp
    have two' : ∑ e ∈ M \ m, w e = 2*((M \ m).card:ℤ) := by
      rw [sum_congr rfl (fun e he => intWeight e (sdiff_subset he))]
      simp [mul_comm]
    dsimp only [T]
    rw [sum_union pm,sum_union xi,sum_union pm',one,two,one',two',zero]
    have pcount := card_sdiff_add_card_eq_card hp
    have mcount := card_sdiff_add_card_eq_card hm
    omega
  · omega

end Conformability.ExceptionalEdges
