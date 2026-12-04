import Conformability.AllocationUpperCounts

/-! Private-first transfers at individual exceptional centers in the upper §6 allocation. -/

namespace Conformability.ExceptionalEdges

open Finset

variable {E : Type*} [DecidableEq E]

/-- At one center, start with its fixed own-color edges, private edges and ordinary
internal edges. Meet the own-color quota by transferring private edges first and then
internal edges, or by filling spare places using ordinary crossing edges. The three
returned subsets consist of the transferred private and internal edges and the
crossing edges selected for this shore, respectively. -/
theorem transfer_at_center (P M X : Finset E) (fixed own crossed : ℕ)
    (room : fixed ≤ own) (possible : own ≤ fixed+P.card+M.card+X.card)
    (internal : fixed+M.card ≤ own+crossed) :
    ∃ p ⊆ P, ∃ m ⊆ M, ∃ x ⊆ X,
      p.card + m.card = fixed+P.card+M.card-own ∧
      m.card ≤ crossed ∧
      fixed + (P \ p).card + (M \ m).card + x.card = own ∧
      (p.card + 2*m.card ≤ (fixed+P.card+M.card-own) + crossed) ∧
      (p.Nonempty ∨ m.Nonempty → x = ∅) ∧ (m.Nonempty → p = P) := by
  let excess := fixed+P.card+M.card-own
  let priv := min excess P.card
  let intern := excess-priv
  have hp : priv ≤ P.card := min_le_right _ _
  have small : priv ≤ excess := min_le_left _ _
  have hm : intern ≤ M.card := by dsimp [intern,priv,excess]; omega
  have hk : intern ≤ crossed := by dsimp [intern,priv,excess]; omega
  obtain ⟨p,hp',cp⟩ := exists_subset_card_eq hp
  obtain ⟨m,hm',cm⟩ := exists_subset_card_eq hm
  let fill := own-(fixed+P.card+M.card)
  have hc : fill ≤ X.card := by dsimp [fill]; omega
  obtain ⟨x,hx,cx⟩ := exists_subset_card_eq hc
  refine ⟨p,hp',m,hm',x,hx,?_,?_,?_,?_,?_,?_⟩
  · dsimp [intern,priv,excess] at *
    omega
  · simpa only [cm] using hk
  · rw [card_sdiff_of_subset hp',card_sdiff_of_subset hm',cp,cm,cx]
    dsimp [fill,intern,priv,excess]
    omega
  · rw [cp,cm]
    dsimp [intern,priv,excess] at *
    omega
  · intro nonempty
    apply card_eq_zero.mp
    rw [cx]
    have nz : 0 < p.card ∨ 0 < m.card := nonempty.imp card_pos.mpr card_pos.mpr
    dsimp [fill,intern,priv,excess] at *
    omega
  · intro nz
    apply eq_of_subset_of_card_le hp'
    have hm' := card_pos.mpr nz
    dsimp [intern,priv,excess] at *
    omega

/-- If the preassignment has `g+kᵤ` own-color edges and `g ≤ c+hᵤ`, the lost
signed weight after a nonempty transfer is at most `hᵤ-r+2kᵤ`. Each transferred
private edge costs one and each ordinary internal edge costs two. -/
theorem transferred_weight_bound (g h c k own r priv internal : ℕ)
    (start : g ≤ c+h) (quota : c+r ≤ own) (move : 0 < priv+internal)
    (excess : priv+internal = g+k-own) (internalCap : internal ≤ k) :
    (priv:ℤ)+2*internal ≤ (h:ℤ)-r+2*k := by omega

end Conformability.ExceptionalEdges
