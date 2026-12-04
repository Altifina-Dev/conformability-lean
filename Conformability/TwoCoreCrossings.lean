import Conformability.CrossingPathSelection
import Conformability.TwoCorePathCount

/-! The path count and selection together, on the vertex sets of the
small-deficiency two-core graph. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

namespace CrossingSelection

private def inclusion (A T B : Finset V) (at' : Disjoint A T) (ab : Disjoint A B)
    (tb : Disjoint T B) : Sites A T B ↪ V where
  toFun := Sum.elim Subtype.val (Sum.elim Subtype.val Subtype.val)
  inj' := by
    have avoid {S R : Finset V} (h : Disjoint S R) (x : S) (y : R) : x.val ≠ y.val :=
      fun hxy => (disjoint_left.mp h x.property) (hxy ▸ y.property)
    rintro (a | x | b) (a' | x' | b') h
    · exact congrArg Sum.inl (Subtype.ext h)
    · exact (avoid at' a x' h).elim
    · exact (avoid ab a b' h).elim
    · exact (avoid at' a' x h.symm).elim
    · exact congrArg (fun z => Sum.inr (Sum.inl z)) (Subtype.ext h)
    · exact (avoid tb x b' h).elim
    · exact (avoid ab a' b h.symm).elim
    · exact (avoid tb x' b h.symm).elim
    · exact congrArg (fun z => Sum.inr (Sum.inr z)) (Subtype.ext h)

private theorem side_neighbors (x : V) (B : Finset V) :
    (univ.filter fun b : B => G.Adj x b.val).card = (G.neighborFinset x ∩ B).card := by
  let f : B ↪ V := Function.Embedding.subtype (· ∈ B)
  have he : (univ.filter fun b : B => G.Adj x b.val).map f = G.neighborFinset x ∩ B := by
    ext v
    simp [f, and_comm]
  simpa only [card_map] using congrArg card he

private theorem load_bound {I : Type*} [Fintype I] (S : Finset V) (endAt : I → S)
    (edge : I → G.edgeSet) (inj : Function.Injective edge)
    (ends : ∀ i w, w.val ∈ (edge i).val ↔ endAt i = w) (a : S) :
    (univ.filter fun i => endAt i = a).card ≤ (G.neighborFinset a.val \ S).card := by
  classical
  let D := {i : I // endAt i = a}
  have witness (i : D) : ∃ w : ↥(G.neighborFinset a.val \ S), (edge i.val).val = s(a.val,w.val) := by
    obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp ((ends i.val a).mpr i.property)
    have hadj : G.Adj a.val w := G.mem_edgeSet.mp (hw ▸ (edge i.val).property)
    have out : w ∉ S := by
      intro h
      have mem : w ∈ (edge i.val).val := hw ▸ Sym2.mem_mk_right _ _
      have eq := (ends i.val ⟨w,h⟩).mp mem
      exact hadj.ne (congrArg Subtype.val (i.property.symm.trans eq))
    exact ⟨⟨w, mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hadj, out⟩⟩, hw⟩
  choose f hf using witness
  have unique : Function.Injective f := by
    intro i j h
    exact Subtype.ext (inj (Subtype.ext ((hf i).trans ((h ▸ hf j).symm))))
  have h := Fintype.card_le_of_injective f unique
  rw [show Fintype.card D = (univ.filter fun i => endAt i = a).card from
    Fintype.card_subtype _, Fintype.card_coe] at h
  exact h

/-- Under the small-deficiency count, choose D edge-disjoint crossing paths.
The load at a center is at most ℓ and the load at a core endpoint is at most
its number of neighbors outside its own core. -/
theorem of_small_deficiency {D ℓ : ℕ} (cap : ∀ v, G.degree v ≤ D)
    (order : Fintype.card V + 1 ≤ 2*D) (A B Y T : Finset V)
    (ab : Disjoint A B) (ay : Disjoint A Y) (by' : Disjoint B Y)
    (cover : A ∪ B ∪ Y = univ) (largeA : 9*D ≤ 10*A.card) (largeB : 9*D ≤ 10*B.card)
    (small : deficiency G D < D) (eligible : T ⊆ Y)
    (cost : ∀ v ∈ Y \ T, ℓ ≤ D - G.degree v) (scale : 2*D + 3*ℓ ≤ 2*ℓ*ℓ)
    (leftRoom : ∀ u ∈ T, ℓ ≤ (G.neighborFinset u ∩ A).card)
    (rightRoom : ∀ u ∈ T, ℓ ≤ (G.neighborFinset u ∩ B).card) :
    ∃ F : Family G A B D,
      (∀ i e a, (F.path i).Uses e → (a.val ∈ e.val ↔ F.start i = a ∧ e = (F.path i).first)) ∧
      (∀ i e b, (F.path i).Uses e → (b.val ∈ e.val ↔ F.finish i = b ∧ e = (F.path i).last)) ∧
      (∀ u ∈ T, (univ.filter fun i => (F.path i).Touches u).card ≤ ℓ) ∧
      (∀ a, (univ.filter fun i => F.start i = a).card ≤ (G.neighborFinset a.val \ A).card) ∧
      ∀ b, (univ.filter fun i => F.finish i = b).card ≤ (G.neighborFinset b.val \ B).card := by
  classical
  let inc := inclusion A T B (ay.mono_right eligible) ab (by'.symm.mono_left eligible)
  have bounds := crossing_path_capacity G cap order A B Y T ab ay by' cover largeA largeB
    small eligible cost scale
  have supply : D ≤ (∑ a : A, (univ.filter fun b : B => G.Adj a.val b.val).card) +
      ∑ _u : T, ℓ := by
    simp only [side_neighbors, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
    rw [sum_coe_sort A (fun x => (G.neighborFinset x ∩ B).card)]
    simpa only [ShoreCount.links, Nat.cast_id, Nat.mul_comm ℓ] using bounds
  obtain ⟨F, left, right, center⟩ := select (G := G) inc (fun _ => ℓ) D
    (fun u => by
      change ℓ ≤ (univ.filter fun a : A => G.Adj a.val u.val).card
      simp_rw [G.adj_comm (v := u.val)]
      rw [side_neighbors]
      exact leftRoom u u.property)
    (fun u => by
      change ℓ ≤ (univ.filter fun b : B => G.Adj u.val b.val).card
      rw [side_neighbors]
      exact rightRoom u u.property) supply
  refine ⟨F, left, right, fun u hu => center ⟨u,hu⟩, ?_, ?_⟩
  · apply load_bound G A F.start (fun i => (F.path i).first)
    · intro i j h
      exact F.edgeDisjoint i j _ (Or.inl rfl) (Or.inl h)
    · intro i w
      exact (left i _ w (Or.inl rfl)).trans (and_iff_left rfl)
  · apply load_bound G B F.finish (fun i => (F.path i).last)
    · intro i j h
      exact F.edgeDisjoint i j _ (Or.inr rfl) (Or.inr h)
    · intro i w
      exact (right i _ w (Or.inr rfl)).trans (and_iff_left rfl)

end CrossingSelection

end Conformability
