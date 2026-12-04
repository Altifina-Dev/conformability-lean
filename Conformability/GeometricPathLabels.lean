import Conformability.CrossingPopularity
import Conformability.LabelCrossingPaths

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V}

private theorem restricted_count {X Z : Type*} [Fintype X] [Fintype Z] (e : X ↪ Z)
    (s : Finset Z) (p : X → Prop) (h : ∀ x, p x → e x ∈ s) :
    (univ.filter p).card≤s.card := by
  classical
  have sub : (univ.filter p).map e⊆s := by
    intro w hw;obtain ⟨x,hx,rfl⟩ := mem_map.mp hw;exact h x (mem_filter.mp hx).2
  exact (card_map _).symm.le.trans (card_le_card sub)

private theorem filter_card_eq {I : Type*} (p : I → Prop) (s : Finset I) (d e : DecidablePred p) :
    (@Finset.filter I p d s).card=(@Finset.filter I p e s).card := by
  have eq : d=e := Subsingleton.elim _ _
  rw [eq]

set_option maxHeartbeats 600000 in
private theorem label_with_equiv {D : ℕ} (old : Fin D → CrossingPathEdges G)
    (c : V → Fin (D+1)) (U : Finset (Fin D)) (M : Finset (Fin (D+1)))
    (Q : M → CrossingPathEdges G) (size : U.card+M.card=D)
    (correct : M=markedLabels old c)
    (reserved : ∀ j k : M, j≠k → Disjoint (touchedVertices (Q j)) (touchedVertices (Q k)))
    (forbid : V → Finset (Fin (D+1))) (X : Fin (D+1) → Finset V)
    (r f h : ℕ) (large : 2700≤D+1) (load : ∀ v, (univ.filter (fun j => (old j).Touches v)).card≤r)
    (rScale : 300*(r+1)≤D+1) (fScale : 300*f≤D+1) (hScale : 18*h*r≤D)
    (extras : ∀ l, (X l).card≤h)
    (forbidden : ∀ j∈U, ∀ v, (old j).Touches v → ∀ l∈forbid v, c v=l ∨ v∈X l)
    (limited : ∀ j : U ⊕ M, ∀ v, (Sum.elim (fun t : U => old t.val) Q j).Touches v → (forbid v).card≤f)
    (free : ∀ j : M, ∀ v, (Q j).Touches v → j.val∉forbid v) :
    ∀ (color : (Fin (U.card+1) ⊕ M) ≃ Fin (D+1)), (∀ l, color (.inl l)∉M) → (∀ m : M, color (.inr m)=m.val) →
    ∃ (tree : SimpleGraph (Fin (U.card+1) ⊕ M))
      (_ : DecidableRel tree.Adj) (labels : PathLabels tree) (use : tree.edgeSet ≃ (U ⊕ M)),
      tree.Connected ∧ (∀ l, tree.degree l≤3) ∧
      (∀ e v, (Sum.elim (fun t : U => old t.val) Q (use e)).Touches v →
        color (labels.first e)∉forbid v ∧ color (labels.second e)∉forbid v) ∧
      ∀ e g l, e≠g → l∈e.val → l∈g.val →
        Disjoint (touchedVertices (Sum.elim (fun t : U => old t.val) Q (use e)))
          (touchedVertices (Sum.elim (fun t : U => old t.val) Q (use g))) := by
  classical
  intro color isGood isMarked
  let path : U ⊕ M → CrossingPathEdges G := Sum.elim (fun t : U => old t.val) Q
  let P (j : U ⊕ M) (l : Fin (U.card+1) ⊕ M) := ∀ v, (path j).Touches v → color l∉forbid v
  let K := intersectionGraph path
  have compute (j : U ⊕ M) (l : Fin (U.card+1) ⊕ M) :
      ¬P j l → ∃ v, (path j).Touches v ∧ color l∈forbid v := by
    dsimp [P];push Not;exact id
  have deg (j) : K.degree j≤3*(r+1) := intersectionGraph_degree path j (r+1)
    (fun v _ => combined_vertex_load old U Q reserved v r (load v))
  have badColor (l : Fin (U.card+1)) :
      (univ.filter (fun j : U => ¬P (.inl j) (.inl l))).card≤(D+1)/6 := by
    let a := color (.inl l)
    have ordinary : a∉markedLabels old c := correct ▸ isGood l
    let H := U.filter (fun j => ∃ v, (old j).Touches v ∧ (c v=a ∨ v∈X a))
    have cap := forbidden_ordinary_paths old c a (X a) r (fun v _ => load v) U ordinary
    have changeH : 9*H.card≤Fintype.card (Fin D)+9*(X a).card*r :=
      (Nat.mul_le_mul_left 9 (filter_card_eq _ _ _ _).le).trans cap
    rw [Fintype.card_fin] at changeH
    have restrict₀ := restricted_count (Function.Embedding.subtype (·∈U)) H (fun j => ¬P (.inl j) (.inl l))
      (fun j hn => by
        obtain ⟨v,t,b⟩ := compute _ _ hn
        exact mem_filter.mpr ⟨j.property,v,t,forbidden _ j.property v t a b⟩)
    have restrict : (univ.filter (fun j : U => ¬P (.inl j) (.inl l))).card ≤ H.card :=
      (filter_card_eq _ _ _ _).le.trans restrict₀
    have mult := Nat.mul_le_mul_right r (extras a)
    rw [Nat.mul_assoc] at changeH hScale
    have divBound : 6*(univ.filter (fun j : U => ¬P (.inl j) (.inl l))).card≤D+1 := by omega
    omega
  have badPath (j : U ⊕ M) : (univ.filter (fun l : Fin (U.card+1) => ¬P j (.inl l))).card≤3*f := by
    let blocked := univ.filter (fun l => ∃ v, (path j).Touches v ∧ l∈forbid v)
    have small := forbidden_on_one_path (path j) forbid f (limited j)
    let e : Fin (U.card+1) ↪ Fin (D+1) := (Function.Embedding.inl : Fin (U.card+1) ↪ (Fin (U.card+1) ⊕ M)).trans color.toEmbedding
    have image := restricted_count e blocked (fun l => ¬P j (.inl l))
      (fun l h => mem_filter.mpr ⟨mem_univ _,compute j (.inl l) h⟩)
    exact (filter_card_eq _ _ _ _).le.trans (image.trans ((filter_card_eq _ _ _ _).le.trans small))
  have marked := markedLabels_card old c
  rw [←correct] at marked
  obtain ⟨tree,dec,labels,use,connected,degTree,allowed,separate⟩ := PathChain.label_crossing_paths
    (n:=U.card) (q:=D+1) (r:=(D+1)/6) (s:=3*f) (b:=3*(r+1)) K P
    (Fintype.card_coe U) (by rw [Fintype.card_coe];omega) (by omega)
    (by rw [Fintype.card_coe];omega) deg (by omega) (by omega) (by omega)
    (fun l => (filter_card_eq _ _ _ _).le.trans (badColor l))
    (fun j => (filter_card_eq _ _ _ _).le.trans (badPath j))
    (fun m v t => by rw [isMarked];exact free m v t)
  refine ⟨tree,dec,labels,use,connected,degTree,fun e v touch =>
    ⟨(allowed e).1 v touch,(allowed e).2 v touch⟩,?_⟩
  intro e g l ne he hg
  apply Finset.disjoint_left.mpr
  intro v ve vg
  exact separate e g l he hg ⟨fun h => ne (use.injective h),v,(mem_filter.mp ve).2,(mem_filter.mp vg).2⟩

set_option maxHeartbeats 1500000 in
/-- Pass the geometrically chosen paths and their actual palette exclusions
to the chain-and-leaves construction. The returned equivalence identifies
its labels with the original D+1 colors. -/
theorem label_geometric_crossings {D : ℕ} (old : Fin D → CrossingPathEdges G)
    (c : V → Fin (D+1)) (U : Finset (Fin D)) (M : Finset (Fin (D+1)))
    (Q : M → CrossingPathEdges G) (size : U.card+M.card=D)
    (correct : M=markedLabels old c)
    (reserved : ∀ j k : M, j≠k → Disjoint (touchedVertices (Q j)) (touchedVertices (Q k)))
    (forbid : V → Finset (Fin (D+1))) (X : Fin (D+1) → Finset V)
    (r f h : ℕ) (large : 2700≤D+1) (load : ∀ v, (univ.filter (fun j => (old j).Touches v)).card≤r)
    (rScale : 300*(r+1)≤D+1) (fScale : 300*f≤D+1) (hScale : 18*h*r≤D)
    (extras : ∀ l, (X l).card≤h)
    (forbidden : ∀ j∈U, ∀ v, (old j).Touches v → ∀ l∈forbid v, c v=l ∨ v∈X l)
    (limited : ∀ j : U ⊕ M, ∀ v, (Sum.elim (fun t : U => old t.val) Q j).Touches v → (forbid v).card≤f)
    (free : ∀ j : M, ∀ v, (Q j).Touches v → j.val∉forbid v) :
    ∃ (color : (Fin (U.card+1) ⊕ M) ≃ Fin (D+1)) (tree : SimpleGraph (Fin (U.card+1) ⊕ M))
      (_ : DecidableRel tree.Adj) (labels : PathLabels tree) (use : tree.edgeSet ≃ (U ⊕ M)),
      tree.Connected ∧ (∀ l, tree.degree l≤3) ∧
      (∀ e v, (Sum.elim (fun t : U => old t.val) Q (use e)).Touches v →
        color (labels.first e)∉forbid v ∧ color (labels.second e)∉forbid v) ∧
      ∀ e g l, e≠g → l∈e.val → l∈g.val →
        Disjoint (touchedVertices (Sum.elim (fun t : U => old t.val) Q (use e)))
          (touchedVertices (Sum.elim (fun t : U => old t.val) Q (use g))) := by
  classical
  let Good := {l : Fin (D+1) // l∉M}
  have cg : Fintype.card Good=U.card+1 := by
    have eq : Fintype.card Good=Mᶜ.card :=
      (Fintype.card_congr (Equiv.subtypeEquivRight (fun v => show v∉M ↔ v∈Mᶜ from mem_compl.symm))).trans (Fintype.card_coe _)
    have m := card_add_card_compl M
    simp only [Fintype.card_fin] at m
    omega
  let good := (Fintype.equivFinOfCardEq cg).symm
  let color : (Fin (U.card+1) ⊕ M) ≃ Fin (D+1) := (good.sumCongr (Equiv.refl M)).trans
    ((Equiv.sumComm Good M).trans (Equiv.Set.sumCompl (M : Set (Fin (D+1)))))
  exact ⟨color,label_with_equiv old c U M Q size correct reserved forbid X r f h large load
    rScale fScale hScale extras forbidden limited free color (fun l => (good l).property) (fun _ => rfl)⟩
end Conformability.CrossingSelection
