import Conformability.PathReservations

/-! The connected graph of colors for §4. Its vertices are the unmarked
colors in order together with the marked leaves. -/

namespace Conformability.PathChain

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {M : Type*}

def colorTree (parent : M ↪ Fin (n+1)) : SimpleGraph (Fin (n+1) ⊕ M) where
  Adj
    | .inl a, .inl b => a.val+1=b.val ∨ b.val+1=a.val
    | .inl a, .inr m | .inr m, .inl a => parent m = a
    | .inr _, .inr _ => False
  symm := by
    constructor
    rintro (a|m) (b|s) <;> try exact id
    exact Or.symm
  loopless := by
    constructor
    rintro (a|m) h
    · rcases h with h | h <;> omega
    · exact h

theorem colorTree_connected (parent : M ↪ Fin (n+1)) : (colorTree parent).Connected := by
  let G := colorTree parent
  have reach (a : Fin (n+1)) : G.Reachable (Sum.inl 0) (.inl a) := by
    induction a using Fin.induction with
    | zero => exact Reachable.refl _
    | succ i ih =>
      have step : G.Adj (Sum.inl i.castSucc) (.inl i.succ) := Or.inl rfl
      exact ih.trans step.reachable
  have all (v : Fin (n+1) ⊕ M) : G.Reachable (Sum.inl 0) v := by
    cases v with
    | inl a => exact reach a
    | inr m =>
      have edge : G.Adj (.inl (parent m)) (.inr m) := rfl
      exact (reach (parent m)).trans edge.reachable
  exact ⟨fun u v => (all u).symm.trans (all v)⟩

private def leftLabel (parent : M ↪ Fin (n+1)) : Fin n ⊕ M → Fin (n+1) ⊕ M
  | .inl i => .inl i.castSucc
  | .inr m => .inl (parent m)

private def rightLabel : Fin n ⊕ M → Fin (n+1) ⊕ M
  | .inl i => .inl i.succ
  | .inr m => .inr m

def treeEdge (parent : M ↪ Fin (n+1)) (slot : Fin n ⊕ M) : (colorTree parent).edgeSet :=
  ⟨s(leftLabel parent slot, rightLabel slot), by
    cases slot with
    | inl i => exact Or.inl rfl
    | inr m => exact rfl⟩

theorem treeEdge_bijective (parent : M ↪ Fin (n+1)) : Function.Bijective (treeEdge parent) := by
  constructor
  · rintro (i|u) (j|v) h <;> have he := congrArg Subtype.val h <;>
      simp only [treeEdge, leftLabel, rightLabel, Sym2.eq_iff, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, false_and, and_false, or_false] at he
    · rcases he with ⟨h, _⟩ | ⟨h, h'⟩
      · exact congrArg Sum.inl (Fin.castSucc_injective _ h)
      · have := congrArg Fin.val h
        have := congrArg Fin.val h'
        simp only [Fin.val_castSucc, Fin.val_succ] at *
        omega
    · exact congrArg Sum.inr he.2
  · rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | _ x y =>
      cases x with
      | inl a =>
        cases y with
        | inl b =>
          have get {i j : Fin (n+1)} (h : i.val+1=j.val) : ∃ t : Fin n,
              s(leftLabel parent (.inl t), rightLabel (Sum.inl t : Fin n ⊕ M)) = s(.inl i,.inl j) := by
            let t : Fin n := ⟨i.val, by omega⟩
            exact ⟨t, by rw [show leftLabel parent (.inl t) = .inl i from rfl,
              show rightLabel (Sum.inl t : Fin n ⊕ M) = .inl j from congrArg Sum.inl (Fin.ext h)]⟩
          rcases he with h | h
          · obtain ⟨t, ht⟩ := get h
            exact ⟨.inl t, Subtype.ext ht⟩
          · obtain ⟨t, ht⟩ := get h
            exact ⟨.inl t, Subtype.ext (ht.trans Sym2.eq_swap)⟩
        | inr m => exact ⟨.inr m, Subtype.ext (by change parent m = a at he; simp [treeEdge, leftLabel, rightLabel, he])⟩
      | inr m =>
        cases y with
        | inl a => exact ⟨.inr m, Subtype.ext (by
            change parent m = a at he
            simp [treeEdge, leftLabel, rightLabel, he, Sym2.eq_swap])⟩
        | inr m' => exact False.elim he

noncomputable def edgeIndex (parent : M ↪ Fin (n+1)) := Equiv.ofBijective _ (treeEdge_bijective parent)

/-- Both labels of every edge, with the chain and the marked leaves ordered. -/
noncomputable def treeLabels (parent : M ↪ Fin (n+1)) : PathLabels (colorTree parent) where
  first e := leftLabel parent ((edgeIndex parent).symm e)
  second e := rightLabel ((edgeIndex parent).symm e)
  edge_eq e := congrArg Subtype.val ((edgeIndex parent).apply_symm_apply e)

end Conformability.PathChain
