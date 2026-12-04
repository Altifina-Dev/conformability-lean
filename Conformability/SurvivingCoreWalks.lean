import Conformability.Walks
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private mem_walksLost from Conformability.Walks

/-- Deleting a set of vertices and a graph of used edges leaves actual walks
on the surviving induced graph. The error is the elementary bound from
Lemma 2.7. -/
theorem surviving_core_walks {V : Type*} [Fintype V] [DecidableEq V] (G D : SimpleGraph V)
    [DecidableRel G.Adj] [DecidableRel D.Adj] (U : Finset V) {ℓ : ℕ} (len : 3 ≤ ℓ)
    (u v : ↥Uᶜ) :
    (G.finsetWalkLength ℓ u.val v.val).card ≤
      (((G.deleteEdges D.edgeSet).induce (Uᶜ : Finset V)).finsetWalkLength ℓ u v).card +
      ((ℓ-1)*U.card+ℓ*D.maxDegree)*Fintype.card V^(ℓ-2) := by
  classical
  let R := G.deleteEdges D.edgeSet
  let K := R.induce (Uᶜ : Finset V)
  let A := G.finsetWalkLength ℓ u.val v.val
  let L := walksLost G U D ℓ u.val v.val
  let T := A \ L
  have info (p : T) : p.val ∈ A ∧ (∀ x ∈ p.val.support, x ∈ Uᶜ) ∧
      ∀ e ∈ p.val.edges, e ∈ R.edgeSet := by
    obtain ⟨inA,notLost⟩ := mem_sdiff.mp p.property
    have no := fun bad => notLost ((mem_walksLost G U D ℓ p.val).mpr ⟨inA,bad⟩)
    refine ⟨inA,fun x hx => mem_compl.mpr (fun bad => no (.inl ⟨x,hx,bad⟩)),?_⟩
    intro e he
    rw [show R.edgeSet = G.edgeSet \ D.edgeSet from G.edgeSet_deleteEdges _]
    exact ⟨p.val.edges_subset_edgeSet he,fun bad => no (.inr ⟨e,he,bad⟩)⟩
  let residual (p : T) := p.val.transfer R (info p).2.2
  have lives (p : T) (x : V) (hx : x ∈ (residual p).support) : x ∈ Uᶜ :=
    (info p).2.1 x (by simpa only [residual,Walk.support_transfer] using hx)
  let lift (p : T) : K.Walk u v := (residual p).induce (Uᶜ : Finset V) (lives p)
  let down := (Embedding.induce (G := R) (Uᶜ : Finset V)).toHom
  have inverse (p : T) : (lift p).map down = residual p := Walk.map_induce ..
  have length (p : T) : (lift p).length = ℓ := by
    calc _ = ((lift p).map down).length := (Walk.length_map ..).symm
         _ = (residual p).length := congrArg Walk.length (inverse p)
         _ = p.val.length := Walk.length_transfer ..
         _ = _ := mem_finsetWalkLength_iff.mp (info p).1
  let pick (p : T) : K.finsetWalkLength ℓ u v := ⟨lift p,mem_finsetWalkLength_iff.mpr (length p)⟩
  have inj : Function.Injective pick := by
    intro a b eq
    have h := congrArg (fun q : ↥(K.finsetWalkLength ℓ u v) => (q.val.map down).support) eq
    change ((lift a).map down).support = ((lift b).map down).support at h
    rw [inverse,inverse] at h
    apply Subtype.ext
    apply Walk.ext_support
    exact ((Walk.support_transfer (p := a.val) (H := R) (info a).2.2).symm.trans h).trans
      (Walk.support_transfer (p := b.val) (H := R) (info b).2.2)
  have kept : T.card ≤ (K.finsetWalkLength ℓ u v).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  have sub : L ⊆ A := fun _ h => ((mem_walksLost G U D ℓ _).mp h).1
  have split : T.card = A.card-L.card := card_sdiff_of_subset sub
  have count := card_le_card sub
  have lost := walks_lost_upper_bound G U D len (mem_compl.mp u.property) (mem_compl.mp v.property)
  change L.card ≤ _ at lost
  change A.card ≤ (K.finsetWalkLength ℓ u v).card + _
  omega

end Conformability
