import Conformability.MarkedPathAssignment
import Conformability.PathLabelIncidences

/-! The labels produced in §4 form a connected graph of maximum degree three.
Paths sharing a label never conflict, including paths chosen in advance
for marked colors. -/

namespace Conformability.PathChain

open SimpleGraph Finset
open scoped Classical
open private leftLabel rightLabel from Conformability.TreeOfPathLabels

variable {M Y : Type*} [Fintype M] [Fintype Y]

private theorem projected_neighbors {Z W : Type*} [Fintype Z] [Fintype W]
    (K : SimpleGraph W) [DecidableRel K.Adj] (g : Z ↪ W) (v : W) :
    (univ.filter fun x => K.Adj v (g x)).card ≤ K.degree v := by
  classical
  rw [← card_neighborFinset_eq_degree]
  exact card_le_card_of_injOn g (fun _ hx => (K.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2)
    (fun _ _ _ _ h => g.injective h)

/-- Assign the paths to all tree edges. Here adjacency of K means that
two distinct chosen paths meet, and `permits` means that a label is free
at every vertex of that path. -/
theorem label_crossing_paths {n q r s b : ℕ} (K : SimpleGraph (Y ⊕ M)) [DecidableRel K.Adj]
    (permits : (Y ⊕ M) → (Fin (n+1) ⊕ M) → Prop) (size : Fintype.card Y = n)
    (palette : q = n+1+Fintype.card M) (large : 100 ≤ q) (marked : 100*Fintype.card M ≤ q)
    (degree : ∀ i, K.degree i ≤ b) (pathBound : 100*b ≤ q) (colorBound : 6*r ≤ q) (labelBound : 100*s ≤ q)
    (badColor : ∀ i : Fin (n+1), (univ.filter fun y : Y => ¬ permits (.inl y) (.inl i)).card ≤ r)
    (badPath : ∀ z, (univ.filter fun i : Fin (n+1) => ¬ permits z (.inl i)).card ≤ s)
    (reserved : ∀ m : M, permits (.inr m) (.inr m)) :
    ∃ (T : SimpleGraph (Fin (n+1) ⊕ M)) (_ : DecidableRel T.Adj)
        (labels : PathLabels T) (path : T.edgeSet ≃ (Y ⊕ M)),
      T.Connected ∧ (∀ c, T.degree c ≤ 3) ∧
      (∀ e, permits (path e) (labels.first e) ∧ permits (path e) (labels.second e)) ∧
      ∀ e f c, c ∈ e.val → c ∈ f.val → ¬ K.Adj (path e) (path f) := by
  classical
  let KU := K.comap (Sum.inl : Y → Y ⊕ M)
  let forbid (i : Fin (n+1)) := univ.filter fun y : Y => ¬ permits (.inl y) (.inl i)
  let ban (m : M) := univ.filter fun i : Fin (n+1) => ¬ permits (.inr m) (.inl i)
  let hit (m : M) := univ.filter fun y : Y => K.Adj (.inl y) (.inr m)
  have reg (y : Y) : KU.degree y ≤ b := by
    have eq : KU.neighborFinset y = univ.filter fun w : Y => K.Adj (.inl y) (.inl w) := by
      ext w
      simp [KU]
    rw [← card_neighborFinset_eq_degree, eq]
    exact (projected_neighbors K (Function.Embedding.inl : Y ↪ Y ⊕ M) _).trans (degree _)
  have cm (m : M) : (hit m).card ≤ b := by
    have eq : hit m = univ.filter fun y : Y => K.Adj (.inr m) (.inl y) := by
      ext y
      simp [hit, K.adj_comm]
    rw [eq]
    exact (projected_neighbors K (Function.Embedding.inl : Y ↪ Y ⊕ M) _).trans (degree _)
  have cy (y : Y) : (univ.filter fun m => y ∈ hit m).card ≤ b := by
    simpa [hit] using (projected_neighbors K (Function.Embedding.inr : M ↪ Y ⊕ M) (.inl y)).trans (degree _)
  obtain ⟨parent,p,own,both,consecutiveOK,parentsOK⟩ :=
    assign_with_marked KU forbid ban hit palette size large marked pathBound colorBound labelBound
      badColor (fun y => by simpa [forbid] using badPath (.inl y)) (fun m => badPath (.inr m)) reg cm cy
  let T := colorTree parent
  let use := Equiv.sumCongr p (Equiv.refl M)
  let path := (edgeIndex parent).symm.trans use
  have allowed (t : Fin n ⊕ M) :
      permits (use t) (leftLabel parent t) ∧ permits (use t) (rightLabel t) := by
    cases t with
    | inl i => simpa [use, leftLabel, rightLabel, forbid] using both i
    | inr m => exact ⟨by simpa [use, leftLabel, ban] using own m, reserved m⟩
  have disjoint (t u : Fin n ⊕ M) (c : Fin (n+1) ⊕ M) (ht : c ∈ (treeEdge parent t).val)
      (hu : c ∈ (treeEdge parent u).val) : ¬ K.Adj (use t) (use u) := by
    have mixed {m : M} {i : Fin n} (h : parent m = i.castSucc ∨ parent m = i.succ) :
        ¬ K.Adj (Sum.inl (p i)) (.inr m) := by simpa [hit] using parentsOK m i h
    rcases t with i | m <;> rcases u with j | z
    · cases c with
      | inr m' => simp [treeEdge, leftLabel, rightLabel, Sym2.mem_iff] at ht
      | inl a =>
        simp only [treeEdge, leftLabel, rightLabel, Sym2.mem_iff, Sum.inl.injEq] at ht hu
        have eqs : i=j ∨ i.val+1=j.val ∨ j.val+1=i.val := by
          rcases ht with h | h <;> rcases hu with g | g <;>
            have hz := congrArg Fin.val (h.symm.trans g) <;>
            simp only [Fin.val_castSucc, Fin.val_succ] at hz <;> omega
        rcases eqs with rfl | f | g
        · exact fun h => h.ne rfl
        · exact consecutiveOK _ _ f
        · exact fun edge => consecutiveOK _ _ g edge.symm
    · cases c with
      | inr m' => simp [treeEdge, leftLabel, rightLabel, Sym2.mem_iff] at ht
      | inl a =>
        simp only [treeEdge, leftLabel, rightLabel, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at ht hu
        exact mixed (hu ▸ ht)
    · cases c with
      | inr m' => simp [treeEdge, leftLabel, rightLabel, Sym2.mem_iff] at hu
      | inl a =>
        simp only [treeEdge, leftLabel, rightLabel, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at ht hu
        exact fun edge => mixed (ht ▸ hu) edge.symm
    · have eq : m=z := by
        cases c with
        | inl a =>
          simp only [treeEdge, leftLabel, rightLabel, Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at ht hu
          exact parent.injective (ht.symm.trans hu)
        | inr a =>
          simp only [treeEdge, leftLabel, rightLabel, Sym2.mem_iff, Sum.inr.injEq, reduceCtorEq, false_or] at ht hu
          exact ht.symm.trans hu
      subst z
      exact fun h => h.ne rfl
  refine ⟨T, inferInstance, treeLabels parent, path, colorTree_connected parent,
    colorTree_degree_le_three parent, fun e => allowed ((edgeIndex parent).symm e), ?_⟩
  intro e f c he hf
  apply disjoint _ _ c
  · simpa only [← show ∀ z, edgeIndex parent z = treeEdge parent z from fun _ => rfl,
      Equiv.apply_symm_apply] using he
  · simpa only [← show ∀ z, edgeIndex parent z = treeEdge parent z from fun _ => rfl,
      Equiv.apply_symm_apply] using hf

end Conformability.PathChain
