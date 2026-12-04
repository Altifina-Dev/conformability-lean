import Conformability.HighBoundaryPositions
import Conformability.LargeExteriorFillers

/-! Choosing all the fixed and ordinary inner positions for the large-exterior case. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

private def disjointSum {A B V : Type*} (e : A ↪ V) (f : B ↪ V) (apart : ∀ a b, e a ≠ f b) : A ⊕ B ↪ V :=
  ⟨Sum.elim e f,by
    rintro (a|b) (c|d) h
    · exact congrArg Sum.inl (e.injective h)
    · exact False.elim (apart a d h)
    · exact False.elim (apart c b h.symm)
    · exact congrArg Sum.inr (f.injective h)⟩

/-- Select low partners for the fixed high labels and retain an independent
matching for the ordinary pair labels. Every occupied vertex is distinct. -/
theorem make_high_positions {V C K : Type*} [Fintype C] [Fintype K]
    (J : SimpleGraph V) (I O P : Finset C) (center : I ↪ V)
    (ends : K × Bool ↪ V) (indep : ∀ j, ¬J.Adj (ends (j,false)) (ends (j,true)))
    (low : ∀ j d i, ends (j,d) ≠ center i)
    (row : ↥(I ∩ P) → Finset V) (outerBan : O → Finset V)
    (lowRows : ∀ i v, v ∈ row i → ∀ j, v ≠ center j)
    (outerRoom : ∀ i, (outerBan i).card + O.card ≤ Fintype.card K)
    (innerRoom : ∀ i, (I ∩ P).card + 2*O.card ≤ (row i).card)
    (spare : (P \ (I ∪ O)).card + (I ∩ P).card + 2*O.card ≤ Fintype.card K) :
    ∃ places : BoundaryPositions I O P ↪ V,
      (∀ i, places (.inl i) = center i) ∧
      (∀ i, places (.inr (.inl i)) ∈ row i) ∧
      (∀ (i : O) d, places (.inr (.inr (.inl (i,d)))) ∉ outerBan i) ∧
      (∀ (i : O), ¬J.Adj (places (.inr (.inr (.inl (i,false))))) (places (.inr (.inr (.inl (i,true)))))) ∧
      ∀ i : ↥(P \ (I ∪ O)), ¬J.Adj (places (.inr (.inr (.inr (i,false))))) (places (.inr (.inr (.inr (i,true))))) := by
  classical
  let R := P \ (I ∪ O)
  obtain ⟨e,p,s,okE,okP,apart,sep,clear⟩ := large_exterior_fillers ends outerBan row R.card
    (by simpa only [Fintype.card_coe] using outerRoom) (by simpa only [Fintype.card_coe] using innerRoom)
    (by simpa only [R,Fintype.card_coe] using spare)
  let idx : R ≃ Fin R.card := (Fintype.equivFin R).trans (finCongr (Fintype.card_coe R))
  let remaining := idx.toEmbedding.trans s
  let ex := (e.prodMap (Function.Embedding.refl Bool)).trans ends
  let re := (remaining.prodMap (Function.Embedding.refl Bool)).trans ends
  have er (x : ↥O × Bool) (y : ↥R × Bool) : ex x ≠ re y := fun eq =>
    sep (idx y.1) x.1 (congrArg Prod.fst (ends.injective eq)).symm
  let both := disjointSum ex re er
  have against (i : ↥(I ∩ P)) (t : (↥O × Bool) ⊕ (↥R × Bool)) : p i ≠ both t := by
    rcases t with x | y
    · exact apart i x.1 x.2
    · exact clear i (idx y.1) y.2
  let nonhigh := disjointSum p both against
  have rest (i : I) (t : ↥(I ∩ P) ⊕ (↥O × Bool) ⊕ (↥R × Bool)) : center i ≠ nonhigh t := by
    rcases t with a | x | y
    · exact (lowRows a _ (okP a) i).symm
    · exact (low _ _ i).symm
    · exact (low _ _ i).symm
  let places := disjointSum center nonhigh rest
  exact ⟨places,fun _ => rfl,okP,okE,fun i => indep (e i),fun i => indep (s (idx i))⟩

end Conformability
