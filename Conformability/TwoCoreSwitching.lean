import Conformability.CrossingPathColoring

/-! The two-core switching step with a single partial total coloring of the host.
Private omissions and other restrictions on a shore are retained in its lists. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V A B C : Type*} {G : SimpleGraph V} {T : SimpleGraph C}

/-- At a shore vertex a path meets the shore exactly in the specified end edge. -/
structure PathEndsOn (path : T.edgeSet → CrossingPathEdges G)
    (endEdge : T.edgeSet → G.edgeSet) (endAt : T.edgeSet → A) where
  incl : A ↪ V
  used : ∀ i, (path i).Uses (endEdge i)
  incidence : ∀ i e a, (path i).Uses e →
    (incl a ∈ e.val ↔ endAt i = a ∧ e = endEdge i)

namespace PartialTotalColoring

noncomputable def surviving (Q : PartialTotalColoring G C) (incl : A → V)
    (P : A → Finset C) (a : A) : Finset C := (P a).filter (Q.Free (incl a))

private theorem surviving_eq_afterPaths [Fintype C] [DecidableEq C] [DecidableEq A]
    [DecidableRel T.Adj] (S : ReservedShore T A)
    (path : T.edgeSet → CrossingPathEdges G) (endEdge : T.edgeSet → G.edgeSet)
    (endOn : PathEndsOn path endEdge S.endpoint)
    (P Q : PartialTotalColoring G C) (label : T.edgeSet → C)
    (initial : ∀ a c, c ∈ S.palette a → P.Free (endOn.incl a) c)
    (vertices : Q.vertex = P.vertex)
    (outside : ∀ e, (∀ i, ¬ (path i).Uses e) → Q.edge e = P.edge e)
    (ends : ∀ i, Q.edge (endEdge i) = some (label i)) :
    Q.surviving endOn.incl S.palette = afterPaths S.palette S.endpoint label := by
  classical
  funext a
  ext c
  simp only [surviving, afterPaths, mem_filter, mem_sdiff, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨h, hf⟩
    refine ⟨h, ?_⟩
    rintro ⟨i, hi, hc⟩
    have mem := (endOn.incidence i _ a (endOn.used i)).mpr ⟨hi, rfl⟩
    exact hf.2 _ mem ((ends i).trans (congrArg some hc))
  · rintro ⟨h, avoid⟩
    have ini := initial a c h
    refine ⟨h, ?_, ?_⟩
    · rw [vertices]
      exact ini.1
    · intro e hv he
      by_cases cover : ∃ i, (path i).Uses e
      · obtain ⟨i, used⟩ := cover
        obtain ⟨hi, rfl⟩ := (endOn.incidence i e a used).mp hv
        exact avoid ⟨i, hi, Option.some.inj ((ends i).symm.trans he)⟩
      · exact ini.2 e hv ((outside e (not_exists.mp cover)).symm.trans he)

end PartialTotalColoring

/-- After all other boundary edges have been colored, orient the reserved paths
in the original graph so that the actual remaining palettes in both cores are
degree-sized and every color is requested an even number of times in each. -/
theorem realize_two_core_switches [Fintype C] [DecidableEq C] [DecidableRel T.Adj]
    [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (L : PathLabels T) (connected : T.Connected) (P : PartialTotalColoring G C)
    (path : T.edgeSet → CrossingPathEdges G)
    (disjoint : ∀ e i j, (path i).Uses e → (path j).Uses e → i = j)
    (separate : ∀ i j v c, (path i).Touches v → (path j).Touches v →
      c ∈ i.val → c ∈ j.val → i = j)
    (free : ∀ i v c, (path i).Touches v → c ∈ i.val → P.Free v c)
    (unused : ∀ i e, (path i).Uses e → P.edge e = none)
    (SA : ReservedShore T A) (SB : ReservedShore T B)
    (left : PathEndsOn path (fun i => (path i).first) SA.endpoint)
    (right : PathEndsOn path (fun i => (path i).last) SB.endpoint)
    (availableA : ∀ a c, c ∈ SA.palette a → P.Free (left.incl a) c)
    (availableB : ∀ b c, c ∈ SB.palette b → P.Free (right.incl b) c)
    (GA : SimpleGraph A) [DecidableRel GA.Adj] (GB : SimpleGraph B) [DecidableRel GB.Adj]
    (exactA : ∀ v, (SA.remaining L (fun _ => false) v).card = GA.degree v)
    (exactB : ∀ w, (SB.remaining L (PathLabels.detour path) w).card = GB.degree w)
    (global : ∀ c, Even (ReservedShore.demand (SA.remaining L (fun _ => false)) c +
      ReservedShore.demand (SB.remaining L (PathLabels.detour path)) c)) :
    ∃ Q : PartialTotalColoring G C, Q.vertex = P.vertex ∧
      (∀ e c, P.edge e = some c → Q.edge e = some c) ∧
      (∀ i e, (path i).Uses e → (Q.edge e).isSome) ∧
      (∀ e, (∀ i, ¬ (path i).Uses e) → Q.edge e = P.edge e) ∧
      (∀ v, (Q.surviving left.incl SA.palette v).card = GA.degree v) ∧
      (∀ w, (Q.surviving right.incl SB.palette w).card = GB.degree w) ∧
      ∀ c, Even (ReservedShore.demand (Q.surviving left.incl SA.palette) c) ∧
        Even (ReservedShore.demand (Q.surviving right.incl SB.palette) c) := by
  obtain ⟨flip, exA, exB, even⟩ := ReservedShore.make_both_shores_even L connected SA SB
    GA GB (fun _ => false) (PathLabels.detour path) exactA exactB global
  obtain ⟨Q, vertices, outside, keeps, first, last⟩ :=
    L.color_crossing_paths path P disjoint separate free unused flip
  have shoreA := PartialTotalColoring.surviving_eq_afterPaths SA path _ left P Q _
    availableA vertices outside first
  have shoreB := PartialTotalColoring.surviving_eq_afterPaths SB path _ right P Q _
    availableB vertices outside last
  refine ⟨Q, vertices, keeps, ?_, outside, ?_⟩
  · intro i e h
    rcases h with rfl | rfl
    · simp [first]
    · simp [last]
  · rw [shoreA, shoreB]
    simpa only [Bool.false_xor, Bool.xor_comm (x := PathLabels.detour path _),
      ReservedShore.remaining] using And.intro exA (And.intro exB even)

end Conformability
