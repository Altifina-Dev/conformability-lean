import Conformability.Exchange

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Below the order boundary every prescribed assignment can be kept.
At the boundary Lemma 3.7 allows the omissions to be chosen anew. -/
theorem robust_core_omissions {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (hc : ExtremalSaturated Y c)
    {O : V → Finset (Fin (D+1))} (legal : LegalOmissions c O)
    (large : 6 ≤ D) (cap : ∀ v, G.degree v ≤ D) (order : Fintype.card V+1 ≤ 2*D)
    (room : D+1+deficiency G D ≤ Fintype.card V)
    (yd : ∀ y ∈ Y, G.degree y < D) (ys : 2 ≤ Y.card ∨ ∀ y, G.degree y < D → y ∈ Y) :
    ∃ B : V → Finset (Fin (D+1)), LegalOmissions c B ∧ (Fintype.card V+1 < 2*D → B = O) ∧
      ∀ v i, v ∉ augmentedClass c B i → ∃ w, G.Adj v w ∧ w ∉ augmentedClass c B i := by
  classical
  by_cases strict : Fintype.card V+1 < 2*D
  · refine ⟨O,legal,fun _ => rfl,?_⟩
    intro v i req
    by_contra! no
    have stuck := stranded_request_equality c hc legal cap order room req (fun w hw =>
      no w ((G.mem_neighborFinset v w).mp hw))
    omega
  · obtain ⟨B,hB,available⟩ := omissions_with_neighbor_requests c hc legal large cap order room yd ys
    exact ⟨B,hB,fun h => False.elim (strict h),available⟩

end Conformability
