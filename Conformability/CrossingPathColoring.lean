import Conformability.PathReservations
import Conformability.Statements

/-! Realization of the simultaneous path switches in the original graph. -/

namespace Conformability

open SimpleGraph

variable {V C : Type*} {G : SimpleGraph V} {T : SimpleGraph C}

/-- The two end edges of a two-edge path coincide for a direct edge. -/
structure CrossingPathEdges (G : SimpleGraph V) where
  first : G.edgeSet
  last : G.edgeSet
  meet : ∃ v, v ∈ first.val ∧ v ∈ last.val

namespace CrossingPathEdges

def Uses (p : CrossingPathEdges G) (e : G.edgeSet) : Prop := e = p.first ∨ e = p.last

def Touches (p : CrossingPathEdges G) (v : V) : Prop := v ∈ p.first.val ∨ v ∈ p.last.val

theorem touches_of_use (p : CrossingPathEdges G) {e : G.edgeSet} {v : V}
    (used : p.Uses e) (hv : v ∈ e.val) : p.Touches v := by
  rcases used with rfl | rfl
  · exact Or.inl hv
  · exact Or.inr hv

end CrossingPathEdges

/-- An edge may still be uncolored. All vertices already have their final colors. -/
structure PartialTotalColoring (G : SimpleGraph V) (C : Type*) where
  vertex : G.Coloring C
  edge : G.edgeSet → Option C
  proper : ∀ e f v c, v ∈ (e.val : Sym2 V) → v ∈ (f.val : Sym2 V) →
    edge e = some c → edge f = some c → e = f
  compatible : ∀ e v c, v ∈ (e.val : Sym2 V) → edge e = some c → vertex v ≠ c

/-- A reserved color is different from the vertex color and is absent on
every already colored incident edge. -/
def PartialTotalColoring.Free (P : PartialTotalColoring G C) (v : V) (c : C) : Prop :=
  P.vertex v ≠ c ∧ ∀ e : G.edgeSet, v ∈ e.val → P.edge e ≠ some c

namespace PathLabels

variable (L : PathLabels T) (path : T.edgeSet → CrossingPathEdges G)

/-- Whether the opposite endpoint uses the opposite label. This is precisely
the distinction between a two-edge path and a direct edge. -/
noncomputable def detour (t : T.edgeSet) : Bool := by
  classical
  exact decide ((path t).last ≠ (path t).first)

noncomputable def pathEdgeLabel (r : T.edgeSet → Bool) (t : T.edgeSet) (e : G.edgeSet) : C := by
  classical
  exact L.supplied (fun i => xor (r i) (decide (e ≠ (path i).first))) t

theorem label_at_first (r : T.edgeSet → Bool) (t : T.edgeSet) :
    L.pathEdgeLabel path r t (path t).first = L.supplied r t := by
  classical
  cases h : r t <;> simp [pathEdgeLabel, supplied, h]

theorem label_at_last (r : T.edgeSet → Bool) (t : T.edgeSet) :
    L.pathEdgeLabel path r t (path t).last =
      L.supplied (fun i => xor (r i) (detour path i)) t := by
  classical
  rfl

theorem label_mem (r : T.edgeSet → Bool) (t : T.edgeSet) (e : G.edgeSet) :
    L.pathEdgeLabel path r t e ∈ t.val := L.supplied_mem _ t

private theorem eq_of_same_label (r : T.edgeSet → Bool) (t : T.edgeSet) {e f : G.edgeSet}
    (he : (path t).Uses e) (hf : (path t).Uses f)
    (same : L.pathEdgeLabel path r t e = L.pathEdgeLabel path r t f) : e = f := by
  classical
  have ne := L.endpoints_ne t
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> try rfl
  all_goals
    by_contra h
    cases hr : r t <;> simp_all [pathEdgeLabel, supplied, ne_comm]

/-- Every orientation extends the existing partial total coloring. The two
end edges receive the prescribed labels, and all old assignments are preserved. -/
theorem color_crossing_paths (P : PartialTotalColoring G C)
    (disjoint : ∀ e i j, (path i).Uses e → (path j).Uses e → i = j)
    (separate : ∀ i j v c, (path i).Touches v → (path j).Touches v →
      c ∈ i.val → c ∈ j.val → i = j)
    (free : ∀ i v c, (path i).Touches v → c ∈ i.val → P.Free v c)
    (uncolored : ∀ i e, (path i).Uses e → P.edge e = none)
    (r : T.edgeSet → Bool) :
    ∃ Q : PartialTotalColoring G C, Q.vertex = P.vertex ∧
      (∀ e, (∀ i, ¬ (path i).Uses e) → Q.edge e = P.edge e) ∧
      (∀ e c, P.edge e = some c → Q.edge e = some c) ∧
      (∀ i, Q.edge (path i).first = some (L.supplied r i)) ∧
      ∀ i, Q.edge (path i).last = some (L.supplied (fun j => xor (r j) (detour path j)) i) := by
  classical
  let assign (e : G.edgeSet) : Option C :=
    if h : ∃ i, (path i).Uses e then some (L.pathEdgeLabel path r h.choose e) else P.edge e
  have inside {i e} (he : (path i).Uses e) :
      assign e = some (L.pathEdgeLabel path r i e) := by
    have hex : ∃ j, (path j).Uses e := ⟨i, he⟩
    simp only [assign, dite_eq_left hex, disjoint e hex.choose i hex.choose_spec he]
  have outside {e} (h : ¬ ∃ i, (path i).Uses e) : assign e = P.edge e := by
    simp only [assign, dite_eq_right h]
  have origin {e c} (he : assign e = some c) :
      P.edge e = some c ∨ ∃ i, (path i).Uses e ∧ L.pathEdgeLabel path r i e = c := by
    by_cases h : ∃ i, (path i).Uses e
    · obtain ⟨i, hi⟩ := h
      rw [inside hi] at he
      exact Or.inr ⟨i, hi, Option.some.inj he⟩
    · exact Or.inl ((outside h).symm.trans he)
  have old_free {i e f v c} (hi : (path i).Uses e) (hv : v ∈ e.val) (hw : v ∈ f.val)
      (col : L.pathEdgeLabel path r i e = c) : P.edge f ≠ some c :=
    (free i v c ((path i).touches_of_use hi hv) (col ▸ L.label_mem path r i e)).2 f hw
  refine ⟨⟨P.vertex, assign, ?_, ?_⟩, rfl, ?_, ?_, ?_, ?_⟩
  · intro e f v c hv hw a b
    rcases origin a with hc | ⟨i, hi, ic⟩ <;> rcases origin b with hd | ⟨j, hj, jc⟩
    · exact P.proper e f v c hv hw hc hd
    · exact ((old_free hj hw hv jc) hc).elim
    · exact ((old_free hi hv hw ic) hd).elim
    · have ij := separate i j v c ((path i).touches_of_use hi hv) ((path j).touches_of_use hj hw)
          (ic ▸ L.label_mem path r i e) (jc ▸ L.label_mem path r j f)
      subst j
      exact L.eq_of_same_label path r i hi hj (ic.trans jc.symm)
  · intro e v c hv hc
    rcases origin hc with h | ⟨i, hi, ic⟩
    · exact P.compatible e v c hv h
    · exact (free i v c ((path i).touches_of_use hi hv) (ic ▸ L.label_mem path r i e)).1
  · exact fun _ h => outside (not_exists.mpr h)
  · intro e c he
    have no : ¬ ∃ i, (path i).Uses e := by
      rintro ⟨i, hi⟩
      rw [uncolored i e hi] at he
      cases he
    exact (outside no).trans he
  · intro i
    exact (inside (i := i) (Or.inl rfl)).trans (congrArg some (L.label_at_first path r i))
  · intro i
    exact (inside (i := i) (Or.inr rfl)).trans (congrArg some (L.label_at_last path r i))

end PathLabels

end Conformability
