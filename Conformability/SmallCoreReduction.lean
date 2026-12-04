import Conformability.SparseNeighborhoods
import Conformability.Components

/-! Lift the neighborhood alternatives in §2.3 from a trimmed induced graph back to the host. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

variable {V : Type*}

private def liftShore (W : Finset V) (A : Finset W) : Finset V :=
  A.map (.subtype fun z => z ∈ (W : Set V))

private theorem lifted_card (W : Finset V) (A : Finset W) : (liftShore W A).card = A.card :=
  card_map _

private theorem lifted_subset (W : Finset V) (A : Finset W) : liftShore W A ⊆ W := by
  intro v hv
  obtain ⟨w, _, rfl⟩ := mem_map.mp hv
  exact w.property

private theorem lifted_disjoint (W : Finset V) {A B : Finset W} (hab : Disjoint A B) :
    Disjoint (liftShore W A) (liftShore W B) := by
  exact (disjoint_map _).mpr hab

variable [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
private theorem lifted_min_degree (W : Finset V) (A : Finset W) (hA : A.Nonempty)
    {d : ℝ} (hd : ∀ w ∈ A, d ≤ (((G.induce (W : Set V)).neighborFinset w ∩ A).card : ℝ)) :
    d ≤ ((G.induce (liftShore W A : Set V)).minDegree : ℝ) := by
  let T := liftShore W A
  let J := G.induce (W : Set V)
  let K := G.induce (T : Set V)
  obtain ⟨u, hu⟩ := hA
  let _ : Nonempty T := ⟨⟨u.val, mem_map.mpr ⟨u,hu,rfl⟩⟩⟩
  obtain ⟨z, hz⟩ := K.exists_minimal_degree_vertex
  obtain ⟨w, hw, hwz⟩ := mem_map.mp z.property
  have val_eq : w.val = z.val := hwz
  have hc : (J.neighborFinset w ∩ A).card ≤ K.degree z := by
    rw [← K.card_neighborFinset_eq_degree]
    let f (t : ↑(J.neighborFinset w ∩ A)) : ↑(K.neighborFinset z) :=
      ⟨⟨t.val.val, mem_map.mpr ⟨t.val, (mem_inter.mp t.property).2, rfl⟩⟩, by
        rw [K.mem_neighborFinset]
        change G.Adj z.val t.val.val
        rw [← val_eq]
        exact (J.mem_neighborFinset w t.val).mp (mem_inter.mp t.property).1⟩
    apply card_le_card_of_injective (f := f)
    intro p q eq
    exact Subtype.ext (Subtype.ext (congrArg (fun t : ↑(K.neighborFinset z) => t.val.val) eq))
  change d ≤ (K.minDegree : ℝ)
  rw [hz]
  exact (hd w hw).trans (by exact_mod_cast hc)

private theorem lifted_cut (W : Finset V) (A : Finset W) :
    edgeCutSize (G.induce (W : Set V)) A ≤ edgeCutSize G (liftShore W A) := by
  let f : W ↪ V := .subtype fun z => z ∈ (W : Set V)
  have he : (univ.filter fun w : W => f w ∈ liftShore W A) = A := by
    ext w
    simp [liftShore, f]
  rw [← he] at ⊢
  conv_rhs => rw [he]
  exact edgeCutSize_copy_le _ G f (fun {_ _} a => a) _

/-- Step 1 after trimming. The constants for these three alternatives can then
be chosen as prescribed by Theorems 2.4, 2.5 and 2.6. S is the original core. -/
theorem trimmed_core_alternatives (S W : Finset V) (hWS : W ⊆ S) {D h : ℝ}
    (hh : 0 < h) (hhD : 6*h ≤ D) (hn : (Fintype.card V : ℝ) ≤ 2*D)
    (hmin : ∀ w : W, D-h ≤ ((G.induce (W : Set V)).degree w : ℝ))
    (hmax : ∀ w : W, ((G.induce (W : Set V)).degree w : ℝ) ≤ D) :
    (∀ x y : W, h^2 ≤ (((G.induce (W : Set V)).finsetWalkLength 3 x y).card : ℝ)) ∨
    (∃ A B U : Finset V, Disjoint A B ∧ Disjoint A U ∧ Disjoint B U ∧ A ∪ B ∪ U = S ∧
      (U.card : ℝ) ≤ 4*h ∧ D-2*h ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ D ∧
      D-2*h ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ D ∧
      D-6*h ≤ ((G.induce (A : Set V)).minDegree : ℝ) ∧
      D-6*h ≤ ((G.induce (B : Set V)).minDegree : ℝ)) ∨
    ∃ T : Finset V, (D-2*h)*(D-6*h) ≤ (edgeCutSize G T : ℝ) := by
  classical
  let J := G.induce (W : Set V)
  by_cases hw : ∀ x y : W, h^2 ≤ ((J.finsetWalkLength 3 x y).card : ℝ)
  · exact Or.inl hw
  push Not at hw
  obtain ⟨x, y, hxy⟩ := hw
  have hcard : (Fintype.card W : ℝ) ≤ 2*D := by
    simpa only [Fintype.card_coe] using
      (le_trans (by exact_mod_cast card_le_univ W : (W.card : ℝ) ≤ Fintype.card V) hn)
  rcases dichotomy_of_few_three_walks J hh hhD hcard hmin hmax x y hxy with cores | cut
  · obtain ⟨A,B,hab,ha₁,ha₂,hb₁,hb₂,_,da,db⟩ := cores
    let P := liftShore W A
    let Q := liftShore W B
    let U := S \ (P ∪ Q)
    have dpq : Disjoint P Q := lifted_disjoint W hab
    have sub : P ∪ Q ⊆ S := union_subset ((lifted_subset W A).trans hWS) ((lifted_subset W B).trans hWS)
    have du (T : Finset V) (ht : T ⊆ P ∪ Q) : Disjoint T U :=
      disjoint_left.mpr fun _ hT hU => (mem_sdiff.mp hU).2 (ht hT)
    have cov : P ∪ Q ∪ U = S := union_sdiff_of_subset sub
    have hsize : U.card + (A.card + B.card) = S.card := by
      have e := card_sdiff_add_card_eq_card sub
      rw [card_union_of_disjoint dpq, lifted_card, lifted_card] at e
      exact e
    have hs' := congrArg (fun k : ℕ => (k : ℝ)) hsize
    push_cast at hs'
    have hs : (S.card : ℝ) ≤ 2*D := le_trans (by exact_mod_cast card_le_univ S) hn
    have pos (T : Finset W) (ht : D-2*h ≤ (T.card : ℝ)) : T.Nonempty := by
      apply card_pos.mp
      exact_mod_cast (show (0 : ℝ) < T.card by linarith)
    refine Or.inr (Or.inl ⟨P,Q,U,dpq,du P subset_union_left,du Q subset_union_right,cov,
      by linarith, ?_, ?_, ?_, ?_, lifted_min_degree G W A (pos A ha₁) da,
      lifted_min_degree G W B (pos B hb₁) db⟩)
    all_goals simpa only [P, Q, lifted_card] using ‹_›
  · obtain ⟨T, ht⟩ := cut
    exact Or.inr (Or.inr ⟨liftShore W T, ht.trans (by exact_mod_cast lifted_cut G W T)⟩)

end Conformability
