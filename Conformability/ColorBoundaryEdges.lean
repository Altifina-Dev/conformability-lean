import Conformability.CappedListColoring
import Conformability.Hall

/-! Adding one group of boundary edges to a partial total coloring. The same
extension is used for edges between the cores and for the successive stars. -/

namespace Conformability.PartialTotalColoring

open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} {G : SimpleGraph V} (P : PartialTotalColoring G C)

/-- The labels of a proper coloring of the new edges extend the original
partial total coloring. The formula for free colors holds at every vertex,
including vertices incident with several newly colored edges. -/
theorem color_edges (S : Finset G.edgeSet) (f : S → C)
    (unused : ∀ e : S, P.edge e.val = none)
    (free : ∀ (e : S) v, v ∈ e.val.val → P.Free v (f e))
    (different : ∀ (e e' : S) v, v ∈ e.val.val → v ∈ e'.val.val → f e = f e' → e = e') :
    ∃ Q : PartialTotalColoring G C, Q.vertex = P.vertex ∧
      (∀ e : S, Q.edge e.val = some (f e)) ∧ (∀ e ∉ S, Q.edge e = P.edge e) ∧
      (∀ e c, P.edge e = some c → Q.edge e = some c) ∧
      ∀ v c, Q.Free v c ↔ P.Free v c ∧ ∀ e : S, v ∈ e.val.val → f e ≠ c := by
  classical
  let assign (e : G.edgeSet) := if h : e ∈ S then some (f ⟨e,h⟩) else P.edge e
  have inside (e : S) : assign e.val = some (f e) := by simp only [assign, dite_eq_left e.property]
  have outside {e} (h : e ∉ S) : assign e = P.edge e := by simp only [assign, dite_eq_right h]
  have old {e c} (he : P.edge e = some c) : assign e = some c := by
    have no : e ∉ S := fun hs => by rw [unused ⟨e,hs⟩] at he; cases he
    exact (outside no).trans he
  refine ⟨⟨P.vertex, assign, ?_, ?_⟩, rfl, inside, fun _ h => outside h, fun _ _ h => old h, ?_⟩
  · intro e g v c he hg ae ag
    by_cases se : e ∈ S <;> by_cases sg : g ∈ S
    · have h := Option.some.inj (((inside ⟨e,se⟩).symm.trans ae).trans
          (ag.symm.trans (inside ⟨g,sg⟩)))
      exact congrArg Subtype.val (different ⟨e,se⟩ ⟨g,sg⟩ v he hg h)
    · have h := Option.some.inj ((inside ⟨e,se⟩).symm.trans ae)
      exact ((free ⟨e,se⟩ v he).2 g hg (((outside sg).symm.trans ag).trans (congrArg some h.symm))).elim
    · have h := Option.some.inj ((inside ⟨g,sg⟩).symm.trans ag)
      exact ((free ⟨g,sg⟩ v hg).2 e he (((outside se).symm.trans ae).trans (congrArg some h.symm))).elim
    · exact P.proper e g v c he hg ((outside se).symm.trans ae) ((outside sg).symm.trans ag)
  · intro e v c he a
    by_cases se : e ∈ S
    · have eq := Option.some.inj ((inside ⟨e,se⟩).symm.trans a)
      exact eq ▸ (free ⟨e,se⟩ v he).1
    · exact P.compatible e v c he ((outside se).symm.trans a)
  · intro v c
    constructor
    · intro hf
      refine ⟨⟨hf.1, fun e he h => hf.2 e he (old h)⟩, ?_⟩
      intro e he eq
      exact hf.2 _ he ((inside e).trans (congrArg some eq))
    · rintro ⟨hf, fresh⟩
      refine ⟨hf.1, ?_⟩
      intro e he a
      by_cases se : e ∈ S
      · exact fresh ⟨e,se⟩ he (Option.some.inj ((inside ⟨e,se⟩).symm.trans a))
      · exact hf.2 e he ((outside se).symm.trans a)

/-- Color a whole set of edges from the given lists. The multiplicity limit
applies to actual edges of the host and the lists can enforce path reservations. -/
theorem color_edges_with_cap [Fintype C] [DecidableEq C] [Nonempty C] (S : Finset G.edgeSet)
    (row : S → Finset C) (k b : ℕ) (unused : ∀ e : S, P.edge e.val = none)
    (free : ∀ (e : S) c, c ∈ row e → ∀ v ∈ e.val.val, P.Free v c)
    (room : ∀ e : S, (G.lineGraph.induce (S : Set _)).degree e + k ≤ (row e).card)
    (budget : S.card ≤ k*b) :
    ∃ (Q : PartialTotalColoring G C) (f : S → C), Q.vertex = P.vertex ∧
      (∀ e, f e ∈ row e ∧ Q.edge e.val = some (f e)) ∧ (∀ e ∉ S, Q.edge e = P.edge e) ∧
      (∀ c, (univ.filter fun e => f e = c).card ≤ b) ∧
      ∀ v c, Q.Free v c ↔ P.Free v c ∧ ∀ e : S, v ∈ e.val.val → f e ≠ c := by
  classical
  let H := G.lineGraph.induce (S : Set _)
  obtain ⟨f, allowed, load⟩ := list_coloring_with_cap H row k b room (by simpa using budget)
  have different (e e' : S) (v) (he : v ∈ e.val.val) (he' : v ∈ e'.val.val) (eq : f e = f e') : e=e' := by
    by_contra ne
    have adj : H.Adj e e' := lineGraph_adj_iff_exists.mpr ⟨fun h => ne (Subtype.ext h), v, he, he'⟩
    exact f.valid adj eq
  obtain ⟨Q, hv, inside, outside, _, requests⟩ := P.color_edges S f unused
    (fun e => free e _ (allowed e)) different
  exact ⟨Q, f, hv, fun e => ⟨allowed e, inside e⟩, outside, load, requests⟩

end Conformability.PartialTotalColoring
