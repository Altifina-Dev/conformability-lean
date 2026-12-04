import Conformability.MarkedStarPalettes

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private augmented_size from Conformability.Exchange
open private request_iff from Conformability.MarkedStarPalettes

private theorem align {I : Type*} (q : I → Prop) (s : Finset I) (d e : DecidablePred q) :
    (@filter _ q d s).card=(@filter _ q e s).card := by rw [Subsingleton.elim d e]

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- The exact, globally even requests left by the same high-star coloring
on which the marked path labels are reserved. -/
theorem marked_star_exact_even (c : G.Coloring (Fin (D+1))) {O : V → Finset (Fin (D+1))}
    (legal : LegalOmissions c O) (odd : Odd (Fintype.card V)) (cap : ∀ v, G.degree v≤D)
    (Z : Finset V) (p : ListEdgeColoring (touchingCenters G Z) (omissionPalette c O)) :
    (∀ x : ↥Zᶜ, (p.free x.val).card=(afterStars G Z).degree x) ∧
      ∀ l, Even ((univ.filter (fun x : ↥Zᶜ => l∈p.free x.val)).card) := by
  classical
  have size (v : V) : (omissionPalette c O v).card=G.degree v := by
    simp only [omissionPalette,card_compl,Fintype.card_fin,card_insert_of_notMem (legal.avoids v),legal.row]
    have := cap v;omega
  have even : ∀ i, Even ((univ.filter (fun v => i∈omissionPalette c O v)).card) := by
    intro i
    have eq : univ.filter (fun v => i∈omissionPalette c O v)=(augmentedClass c O i)ᶜ := by
      ext v;simp [request_iff]
    have bound := card_le_univ (augmentedClass c O i)
    have parity := augmented_size c legal i
    unfold evenClassIndicator at parity
    rw [eq,card_compl,Nat.even_iff]
    rw [Nat.odd_iff] at odd
    omega
  obtain ⟨exactRows,exactCols⟩ := residual_star_palettes p
    (fun v => (size v).trans (by congr 1;exact Subsingleton.elim _ _))
    (fun i => (congrArg Even (align _ _ _ _)).mpr (even i))
  exact ⟨fun x => (exactRows x).trans (by congr 1;exact Subsingleton.elim _ _),
    fun l => (congrArg Even (align _ _ _ _)).mpr (exactCols l)⟩
end Conformability.CrossingSelection
