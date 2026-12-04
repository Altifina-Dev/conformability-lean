import Conformability.IndependentBoundaryStars
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges

namespace Conformability

open SimpleGraph Finset ListEdgeColoring
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C]

omit [Fintype C] in
/-- Unite an edge coloring with a coloring of unused colors on another
spanning graph, retaining the original colors on the first piece. -/
theorem ListEdgeColoring.join_fresh {H K : SimpleGraph V} {P : V → Finset C}
    (p : ListEdgeColoring H P) (r : ListEdgeColoring K p.free) :
    ∃ f : ListEdgeColoring (H ⊔ K) P, ∀ x y, H.Adj x y → f.label x y = p.label x y := by
  classical
  let c (x y : V) := if H.Adj x y then p.label x y else r.label x y
  have old {x y : V} (h : H.Adj x y) : c x y = p.label x y := ite_eq_left h
  have new' {x y : V} (h : ¬ H.Adj x y) : c x y = r.label x y := ite_eq_right h
  refine ⟨⟨c,?_,?_,?_⟩,fun _ _ h => old h⟩
  · intro x y
    by_cases h : H.Adj x y
    · rw [old h,old h.symm,p.symm]
    · rw [new' h,new' (fun a => h a.symm),r.symm]
  · intro x y z xy xz eq
    by_cases u : H.Adj x y <;> by_cases v : H.Adj x z
    · exact p.proper _ _ _ u v (by rwa [old u,old v] at eq)
    · rw [old u,new' v] at eq
      exact False.elim ((mem_sdiff.mp (r.permitted _ _ (xz.resolve_left v))).2 (eq ▸ p.old_in_used u))
    · rw [new' u,old v] at eq
      exact False.elim ((mem_sdiff.mp (r.permitted _ _ (xy.resolve_left u))).2 (eq.symm ▸ p.old_in_used v))
    · exact r.proper _ _ _ (xy.resolve_left u) (xz.resolve_left v) (by rwa [new' u,new' v] at eq)
  · intro x y xy
    by_cases h : H.Adj x y
    · rw [old h]; exact p.permitted _ _ h
    · rw [new' h]; exact (mem_sdiff.mp (r.permitted _ _ (xy.resolve_left h))).1

/-- Starting with the actual colors of edges between high vertices,
finish their stars. The residual row and column estimates count only
the original omissions at low vertices. -/
theorem finish_boundary_stars [Nonempty C] (G : SimpleGraph V) (P : V → Finset C)
    (Z : Finset V) (p : ListEdgeColoring (insideCenters G Z) P) (a b : ℕ)
    (size : ∀ v ∈ Z, G.degree v ≤ (P v).card)
    (room : ∀ v ∈ Z, a+b+3*Z.card < (P v).card)
    (rowMiss : ∀ v ∉ Z, Fintype.card C-(P v).card ≤ a)
    (colMiss : ∀ c, (univ.filter (fun v => v ∉ Z ∧ c ∉ P v)).card ≤ b) :
    ∃ f : ListEdgeColoring (touchingCenters G Z) P,
      (∀ x y, (insideCenters G Z).Adj x y → f.label x y = p.label x y) ∧
      (∀ v ∉ Z, Fintype.card C-(f.free v).card ≤ a+Z.card) ∧
      ∀ c, (univ.filter (fun v : ↥Zᶜ => c ∉ f.free v.val)).card ≤ b+Z.card := by
  classical
  let H := insideCenters G Z
  let R := G.deleteEdges H.edgeSet
  have inh (v : V) : H.neighborFinset v ⊆ G.neighborFinset v := fun w hw =>
    (G.mem_neighborFinset v w).mpr ((H.mem_neighborFinset v w).mp hw).1
  have split (v : V) : R.degree v = G.degree v-H.degree v := by
    have eq : R.neighborFinset v = G.neighborFinset v \ H.neighborFinset v := by
      ext w; simp [R,mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree,eq,card_sdiff_of_subset (inh v)]
    rfl
  have small (v : V) : H.degree v ≤ Z.card := card_le_card (fun w hw => ((H.mem_neighborFinset v w).mp hw).2.2)
  have low (v : V) (hv : v ∉ Z) : p.free v = P v := by
    have eq : p.used v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro c hc
      obtain ⟨w,hw,_⟩ := mem_image.mp hc
      exact hv ((H.mem_neighborFinset v w).mp hw).2.1
    rw [free,eq,sdiff_empty]
  obtain ⟨r⟩ := independent_boundary_stars R p.free Z a b
    (fun v hv w hw adj => (deleteEdges_adj.mp adj).2 (show s(v,w) ∈ H.edgeSet from ⟨(deleteEdges_adj.mp adj).1,hv,hw⟩))
    (fun v hv => by
      rw [p.free_card]
      refine Eq.le (Eq.trans ?_ (split v)) |>.trans (Nat.sub_le_sub_right (size v hv) _)
      congr 1; exact Subsingleton.elim _ _)
    (fun v hv => by rw [p.free_card]; have := room v hv; have := small v; change _ < (P v).card-H.degree v; omega)
    (fun v hv => by rw [low v hv]; exact rowMiss v hv) (fun c => by
      apply le_trans _ (colMiss c)
      apply card_le_card
      intro v hv
      obtain ⟨h,no⟩ := (mem_filter.mp hv).2
      exact mem_filter.mpr ⟨mem_univ _,h,by simpa only [low v h] using no⟩)
  obtain ⟨f,keep⟩ := p.join_fresh r
  have eqG : H ⊔ touchingCenters R Z = touchingCenters G Z := by
    ext x y
    constructor
    · rintro (h|h)
      · exact ⟨h.1,.inl h.2.1⟩
      · exact ⟨(deleteEdges_adj.mp h.1).1,h.2⟩
    · intro h
      by_cases both : H.Adj x y
      · exact .inl both
      · exact .inr ⟨deleteEdges_adj.mpr ⟨h.1,both⟩,h.2⟩
  obtain ⟨f,keep⟩ : ∃ f : ListEdgeColoring (touchingCenters G Z) P,
      ∀ x y, H.Adj x y → f.label x y = p.label x y := eqG ▸ ⟨f,keep⟩
  have nbr (w : V) (hw : w ∉ Z) : (touchingCenters G Z).neighborFinset w ⊆ Z :=
    fun v hv => (((touchingCenters G Z).mem_neighborFinset w v).mp hv).2.resolve_left hw
  refine ⟨f,keep,?_,fun c => (boundary_leaf_omissions f Z Zᶜ (fun _ hw => mem_compl.mp hw)
    (fun w hw => nbr w (mem_compl.mp hw)) c).trans (Nat.add_le_add_right (colMiss c) _)⟩
  intro v hv
  rw [f.free_card]
  have deg : (touchingCenters G Z).degree v ≤ Z.card := card_le_card (nbr v hv)
  have := rowMiss v hv
  omega

end Conformability
