import Conformability.TwoCoreSwitching

/-! Selection of edge-disjoint direct and two-edge crossing paths, as used
before the color labels are assigned in both cases of §4. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V A U B : Type*} {G : SimpleGraph V}

namespace CrossingSelection

/-- The embedding identifies the three vertex sets inside the given host. -/
abbrev Sites (A U B : Type*) := A ⊕ (U ⊕ B)

private abbrev leftSite (a : A) : Sites A U B := .inl a
private abbrev midSite (u : U) : Sites A U B := .inr (.inl u)
private abbrev rightSite (b : B) : Sites A U B := .inr (.inr b)

structure Route (A U B : Type*) where
  start : A
  via : Option U
  finish : B

private def Route.firstNext (s : Route A U B) : Sites A U B :=
  s.via.elim (rightSite s.finish) midSite

private def Route.lastPrev (s : Route A U B) : Sites A U B :=
  s.via.elim (leftSite s.start) midSite

def Route.Valid (s : Route A U B) (host : Sites A U B ↪ V) (G : SimpleGraph V) : Prop :=
  G.Adj (host (leftSite s.start)) (host s.firstNext) ∧
  G.Adj (host s.lastPrev) (host (rightSite s.finish))

private def Route.edges (s : Route A U B) (host : Sites A U B ↪ V)
    (h : s.Valid host G) : CrossingPathEdges G where
  first := ⟨s(host (leftSite s.start), host s.firstNext), h.1⟩
  last := ⟨s(host s.lastPrev, host (rightSite s.finish)), h.2⟩
  meet := by
    obtain ⟨a, _ | u, b⟩ := s
    · exact ⟨host (leftSite a), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
    · exact ⟨host (midSite u), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩

private def Route.conflicts (s t : Route A U B) : Prop :=
  s.via = t.via ∧ ((s.start = t.start ∧ s.finish = t.finish) ∨
    (s.via.isSome ∧ (s.start = t.start ∨ s.finish = t.finish)))

private theorem common_edge {s t : Route A U B} (host : Sites A U B ↪ V)
    (hs : s.Valid host G) (ht : t.Valid host G) {e : G.edgeSet}
    (is : (s.edges host hs).Uses e) (it : (t.edges host ht).Uses e) : s.conflicts t := by
  rcases s with ⟨a, _ | u, b⟩ <;> rcases t with ⟨a', _ | u', b'⟩ <;>
    rcases is with rfl | rfl <;> rcases it with eq | eq <;>
    have h := congrArg Subtype.val eq <;>
    simp only [Route.edges, Route.conflicts, Route.firstNext, Route.lastPrev, Option.elim,
      Sym2.eq_iff, Function.Embedding.apply_eq_iff_eq, leftSite, rightSite, midSite,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Option.some.injEq, Option.isSome,
      Bool.false_eq_true, false_and, and_false, or_false, true_and] at h ⊢ <;> tauto

private theorem left_incidence (s : Route A U B) (host : Sites A U B ↪ V)
    (h : s.Valid host G) (e : G.edgeSet) (a : A) (he : (s.edges host h).Uses e) :
    host (leftSite a) ∈ e.val ↔ s.start = a ∧ e = (s.edges host h).first := by
  obtain ⟨x, _ | u, y⟩ := s <;> rcases he with rfl | rfl <;>
    simp [Route.edges, Route.firstNext, Route.lastPrev, Sym2.mem_iff, eq_comm (a := a)]

private theorem right_incidence (s : Route A U B) (host : Sites A U B ↪ V)
    (h : s.Valid host G) (e : G.edgeSet) (b : B) (he : (s.edges host h).Uses e) :
    host (rightSite b) ∈ e.val ↔ s.finish = b ∧ e = (s.edges host h).last := by
  obtain ⟨x, _ | u, y⟩ := s <;> rcases he with rfl | rfl <;>
    simp [Route.edges, Route.firstNext, Route.lastPrev, Sym2.mem_iff, eq_comm (a := b)]

/-- Exactly the specified number of paths, in the host, with their actual
end edges and both shore incidence properties. -/
structure Family (G : SimpleGraph V) (A B : Type*) (k : ℕ) where
  path : Fin k → CrossingPathEdges G
  start : Fin k → A
  finish : Fin k → B
  edgeDisjoint : ∀ i j e, (path i).Uses e → (path j).Uses e → i = j

variable [Fintype A] [Fintype U] [Fintype B] [DecidableRel G.Adj]

/-- At each eligible center take any prescribed number up to its two
neighbor counts. Direct edges and all center contributions can be used
simultaneously. The chosen paths meet the two shores only at their endpoints. -/
theorem select (host : Sites A U B ↪ V) (k : U → ℕ) (d : ℕ)
    (leftRoom : ∀ u, k u ≤ (univ.filter fun a => G.Adj (host (leftSite a)) (host (midSite u))).card)
    (rightRoom : ∀ u, k u ≤ (univ.filter fun b => G.Adj (host (midSite u)) (host (rightSite b))).card)
    (enough : d ≤ (∑ a, (univ.filter fun b => G.Adj (host (leftSite a)) (host (rightSite b))).card) +
      ∑ u, k u) :
    ∃ F : Family G A B d,
      (∀ i e a, (F.path i).Uses e →
        (host (leftSite a) ∈ e.val ↔ F.start i = a ∧ e = (F.path i).first)) ∧
      (∀ i e b, (F.path i).Uses e →
        (host (rightSite b) ∈ e.val ↔ F.finish i = b ∧ e = (F.path i).last)) ∧
      ∀ u, (univ.filter fun i => (F.path i).Touches (host (midSite u))).card ≤ k u := by
  classical
  let LeftN (u : U) := {a : A // G.Adj (host (leftSite a)) (host (midSite u))}
  let RightN (u : U) := {b : B // G.Adj (host (midSite u)) (host (rightSite b))}
  let Direct (a : A) := {b : B // G.Adj (host (leftSite a)) (host (rightSite b))}
  have chooseA (u) : Nonempty (Fin (k u) ↪ LeftN u) := Function.Embedding.nonempty_of_card_le (by
    simpa [LeftN, Fintype.card_subtype] using leftRoom u)
  have chooseB (u) : Nonempty (Fin (k u) ↪ RightN u) := Function.Embedding.nonempty_of_card_le (by
    simpa [RightN, Fintype.card_subtype] using rightRoom u)
  let a := fun u => (chooseA u).some
  let b := fun u => (chooseB u).some
  let I := (Σ x, Direct x) ⊕ (Σ u, Fin (k u))
  let route : I → Route A U B
    | .inl ⟨x, y⟩ => ⟨x, none, y.val⟩
    | .inr ⟨u, t⟩ => ⟨(a u t).val, some u, (b u t).val⟩
  have valid (i : I) : (route i).Valid host G := by
    rcases i with ⟨x,y⟩ | ⟨u,t⟩
    · exact ⟨y.property, y.property⟩
    · exact ⟨(a u t).property, (b u t).property⟩
  have unique {i j : I} (h : (route i).conflicts (route j)) : i = j := by
    rcases i with ⟨x,y⟩ | ⟨u,t⟩ <;> rcases j with ⟨x',y'⟩ | ⟨u',t'⟩
    · obtain ⟨_, h⟩ := h
      have hxy : x = x' ∧ y.val = y'.val := by simpa [route] using h
      obtain ⟨rfl, e⟩ := hxy
      cases Subtype.ext e
      rfl
    · have eq := h.1
      simp [route] at eq
    · have eq := h.1
      simp [route] at eq
    · obtain ⟨hu, ends⟩ := h
      have uu : u = u' := Option.some.inj hu
      subst u'
      have ht : t = t' := by
        rcases ends with both | ⟨_, left | right⟩
        · exact (a u).injective (Subtype.ext both.1)
        · exact (a u).injective (Subtype.ext left)
        · exact (b u).injective (Subtype.ext right)
      subst t'
      rfl
  have room : Fintype.card (Fin d) ≤ Fintype.card I := by
    simpa [I, Direct, Fintype.card_sigma, Fintype.card_subtype] using enough
  obtain ⟨pick⟩ := Function.Embedding.nonempty_of_card_le room
  refine ⟨⟨fun i => (route (pick i)).edges host (valid _), fun i => (route (pick i)).start,
    fun i => (route (pick i)).finish, fun _ _ _ h h' => pick.injective
      (unique (common_edge host _ _ h h'))⟩, ?_, ?_, ?_⟩
  · intro i e x h
    exact left_incidence (route (pick i)) host (valid (pick i)) e x h
  · intro i e y h
    exact right_incidence (route (pick i)) host (valid (pick i)) e y h
  · intro u
    let active (i : Fin d) := ((route (pick i)).edges host (valid _)).Touches (host (midSite u))
    have slot (i : {i // active i}) : ∃ t : Fin (k u), pick i.val = Sum.inr ⟨u,t⟩ := by
      have h := i.property
      change ((route (pick i.val)).edges host (valid _)).Touches (host (midSite u)) at h
      generalize hidx : pick i.val = j at h ⊢
      rcases j with ⟨x,y⟩ | ⟨w,t⟩
      · simp [route, Route.edges, Route.firstNext, Route.lastPrev,
          CrossingPathEdges.Touches, Sym2.mem_iff] at h
      · have uw : u = w := by simpa [route, Route.edges, Route.firstNext, Route.lastPrev,
            CrossingPathEdges.Touches, Sym2.mem_iff] using h
        subst w
        exact ⟨t, rfl⟩
    choose slot hslot using slot
    have inj : Function.Injective slot := by
      intro i j h
      exact Subtype.ext (pick.injective ((hslot i).trans ((h ▸ hslot j).symm)))
    simpa [Fintype.card_subtype, active] using Fintype.card_le_of_injective slot inj

end CrossingSelection

end Conformability
