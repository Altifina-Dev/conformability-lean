import Conformability.Walks
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps

/-! Walks surviving a change of core, §5.5 Step 1. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private mem_walksLost reverse_walk_count from Conformability.Walks

variable {V : Type*} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Between two common vertices, only the deleted vertices can destroy walks.
Surviving walks are counted in the new induced graph itself. -/
theorem walks_after_core_change (W S : Finset V) {ℓ : ℕ} (len : 3 ≤ ℓ)
    (u v : W) (hu : u.val ∈ S) (hv : v.val ∈ S) :
    ((G.induce (W : Set V)).finsetWalkLength ℓ u v).card ≤
      ((G.induce (S : Set V)).finsetWalkLength ℓ ⟨u.val,hu⟩ ⟨v.val,hv⟩).card +
        ((ℓ-1)*(W \ S).card)*W.card^(ℓ-2) := by
  classical
  let H := G.induce (W : Set V)
  let K := G.induce (S : Set V)
  let U := univ.filter (fun x : W => x.val ∉ S)
  let A := H.finsetWalkLength ℓ u v
  let L := walksLost H U ⊥ ℓ u v
  let T := A \ L
  have uc : U.card = (W \ S).card := by
    apply card_bij (fun v _ => v.val)
    · intro v ha; exact mem_sdiff.mpr ⟨v.property,(mem_filter.mp ha).2⟩
    · intro _ _ _ _ eq; exact Subtype.ext eq
    · intro a ha
      exact ⟨⟨a,(mem_sdiff.mp ha).1⟩,mem_filter.mpr ⟨mem_univ _,(mem_sdiff.mp ha).2⟩,rfl⟩
  let j := (Embedding.induce (G := G) (W : Set V)).toHom
  let ambient (p : T) := p.val.map j
  have lives (p : T) (x : V) (hx : x ∈ (ambient p).support) : x ∈ S := by
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp (show x ∈ p.val.support.map j by simpa [ambient] using hx)
    by_contra absent
    have h := mem_sdiff.mp p.property
    exact h.2 ((mem_walksLost H U ⊥ ℓ p.val).mpr
      ⟨h.1,.inl ⟨w,hw,mem_filter.mpr ⟨mem_univ _,absent⟩⟩⟩)
  let lift (p : T) : K.Walk ⟨u.val,hu⟩ ⟨v.val,hv⟩ := (ambient p).induce (S : Set V) (lives p)
  let down := (Embedding.induce (G := G) (S : Set V)).toHom
  have inverse (p : T) : (lift p).map down = ambient p := Walk.map_induce ..
  have length (p : T) : (lift p).length = ℓ := calc
    _ = ((lift p).map down).length := (Walk.length_map ..).symm
    _ = (ambient p).length := congrArg Walk.length (inverse p)
    _ = p.val.length := Walk.length_map ..
    _ = _ := mem_finsetWalkLength_iff.mp (mem_sdiff.mp p.property).1
  let pick (p : T) : K.finsetWalkLength ℓ ⟨u.val,hu⟩ ⟨v.val,hv⟩ := ⟨lift p,mem_finsetWalkLength_iff.mpr (length p)⟩
  have inj : Function.Injective pick := by
    intro p q eq
    have h := congrArg (fun z : ↥(K.finsetWalkLength ℓ ⟨u.val,hu⟩ ⟨v.val,hv⟩) => z.val.map down) eq
    change (lift p).map down = (lift q).map down at h
    rw [inverse,inverse] at h
    exact Subtype.ext (Walk.map_injective_of_injective Subtype.val_injective _ _ h)
  have kept : T.card ≤ (K.finsetWalkLength ℓ ⟨u.val,hu⟩ ⟨v.val,hv⟩).card := by
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  have sub : L ⊆ A := fun _ h => ((mem_walksLost H U ⊥ ℓ _).mp h).1
  have split : T.card = A.card-L.card := card_sdiff_of_subset sub
  have count := card_le_card sub
  have lost := walks_lost_upper_bound H U ⊥ len (fun h => (mem_filter.mp h).2 hu) (fun h => (mem_filter.mp h).2 hv)
  have zero : (⊥ : SimpleGraph ↥W).maxDegree = 0 := by
    apply Nat.eq_zero_of_le_zero
    apply maxDegree_le_of_forall_degree_le
    simp
  have sizeW : Fintype.card ↥(W : Set V) = W.card :=
    (Fintype.card_congr (show ↥(W : Set V) ≃ ↥W from Equiv.refl _)).trans (Fintype.card_coe W)
  simp only [zero,Nat.mul_zero,Nat.add_zero,uc,sizeW] at lost
  change L.card ≤ _ at lost
  change A.card ≤ (K.finsetWalkLength ℓ ⟨u.val,hu⟩ ⟨v.val,hv⟩).card + _
  omega

/-- Every vertex with many neighbors in the common part can serve as both ends
of a surviving walk. The error term records the actual number of removed vertices. -/
theorem nearby_core_walk_extension (W S : Finset V) {ℓ : ℕ} (len : 3 ≤ ℓ) {a b d : ℝ}
    (apos : 0 ≤ a) (bpos : 0 ≤ b) (initial : ∀ u v : W, d ≤
      (((G.induce (W : Set V)).finsetWalkLength ℓ u v).card:ℝ))
    (margin : b+((ℓ-1)*(W \ S).card*W.card^(ℓ-2):ℕ) ≤ d)
    (neighbors : ∀ x : S, a ≤ (((univ.filter (fun y : S => y.val ∈ W)).filter
      ((G.induce (S : Set V)).Adj x)).card:ℝ)) (u v : S) :
    a^2*b ≤ (((G.induce (S : Set V)).finsetWalkLength (ℓ+2) u v).card:ℝ) := by
  classical
  let H := G.induce (S : Set V)
  let M := univ.filter (fun y : S => y.val ∈ W)
  have host (x : S) (hx : x ∈ M) (y : S) (hy : y ∈ M) :
      b ≤ ((H.finsetWalkLength ℓ x y).card:ℝ) := by
    let x' : W := ⟨x.val,(mem_filter.mp hx).2⟩
    let y' : W := ⟨y.val,(mem_filter.mp hy).2⟩
    have loss := walks_after_core_change G W S len x' y' x.property y.property
    have count : (((G.induce (W : Set V)).finsetWalkLength ℓ x' y').card:ℝ) ≤
        (H.finsetWalkLength ℓ x y).card + ((ℓ-1)*(W \ S).card*W.card^(ℓ-2):ℕ) := by exact_mod_cast loss
    have start := initial x' y'
    linarith
  have robust (x : S) : x ∈ Overfull.Expansion.robust H univ M a := mem_filter.mpr ⟨mem_univ _,neighbors x⟩
  have tail (x : S) (hx : x ∈ M) : a*b ≤ ((H.finsetWalkLength (ℓ+1) x v).card:ℝ) := by
    rw [reverse_walk_count H (ℓ+1) x v]
    exact Overfull.Expansion.propagate H bpos (robust v) (fun w hw => host w hw x hx)
  simpa [pow_two,mul_assoc] using Overfull.Expansion.propagate H (mul_nonneg apos bpos) (robust u) tail

end Conformability
