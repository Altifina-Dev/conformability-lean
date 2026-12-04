import Conformability.PhysicalBoundaryData
import Conformability.GlueStarPalettes

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V]

private theorem filter_size {W : Type*} (p : W → Prop) (s : Finset W) (a b : DecidablePred p) :
    (@Finset.filter W p a s).card = (@Finset.filter W p b s).card := by rw [Subsingleton.elim a b]

private theorem card_instance {T : Type*} (a b : Fintype T) : @Fintype.card T a = @Fintype.card T b := by
  rw [Subsingleton.elim a b]

private theorem boundary_count {E W : Type*} [Fintype E] (l : E → W) (c : E → C) (v : W) :
    (boundaryIncidences l c v).card ≤ Fintype.card {e // l e = v} := by
  classical
  rw [Fintype.card_subtype]
  exact card_image_le.trans (filter_size _ _ _ _).le

noncomputable def shoreIncidences (H : SimpleGraph V) (f : H.lineGraph.Coloring C) (v : V) :=
  (univ.filter (fun e : H.edgeSet => v ∈ e.val)).image (fun e => f e)

theorem shore_incidence_count (H : SimpleGraph V) (f : H.lineGraph.Coloring C) (v : V) :
    (shoreIncidences H f v).card ≤ H.degree v := by
  classical
  apply card_image_le.trans
  rw [← H.card_incidenceFinset_eq_degree v]
  have sub : (univ.filter (fun e : H.edgeSet => v ∈ e.val)).image Subtype.val ⊆ H.incidenceFinset v := by
    intro e he
    obtain ⟨g,fg,vg⟩ := mem_image.mp he
    rw [←vg]
    exact mem_incidenceFinset.mpr ⟨g.property,(mem_filter.mp fg).2⟩
  simpa only [card_image_of_injective _ Subtype.val_injective] using card_le_card sub

theorem inside_incident_high (H : SimpleGraph V) (Z : Finset V) (f : (insideCenters H Z).lineGraph.Coloring C)
    (v : V) (c : C) (hit : c ∈ shoreIncidences _ f v) : v ∈ Z := by
  classical
  obtain ⟨e,he,_⟩ := mem_image.mp hit
  have inside := e.property
  obtain ⟨w,eq⟩ := Sym2.mem_iff_exists.mp (mem_filter.mp he).2
  rw [eq] at inside
  exact inside.2.1

theorem boundary_label_vertices {E W : Type*} [Fintype E] [Fintype W]
    (l : E → W) (f : E → C) (c : C) :
    (univ.filter (fun w => c ∈ boundaryIncidences l f w)).card ≤ (requestClass f c).card := by
  classical
  have eq : univ.filter (fun w => c ∈ boundaryIncidences l f w) = (requestClass f c).image l := by
    ext w; simp [boundaryIncidences,and_comm]
  rw [eq]; exact card_image_le

namespace PhysicalBoundaryData

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}

noncomputable def ban (p : PhysicalBoundaryData G D A B O k) : S ⊕ X → Finset (Fin (D+1)) :=
  Sum.elim (fun s => boundaryIncidences coreBoundaryInner p.boundary s ∪ shoreIncidences _ p.inside s)
    (fun x => boundaryIncidences coreBoundaryRight p.boundary (Sum.inl x) ∪ shoreIncidences _ p.outside x)

theorem ban_inner (p : PhysicalBoundaryData G D A B O k) (s : S) (cap : ∀ v, G.degree v ≤ D) :
    (p.ban (.inl s)).card ≤ D-(shoreGraph G).degree s+A.card ∧
    (s ∉ A → (p.ban (.inl s)).card ≤ D-(shoreGraph G).degree s) := by
  classical
  let H := insideCenters (shoreGraph G) A
  have h := shore_incidence_count H p.inside s
  have deg : H.degree s ≤ A.card := card_le_card (fun w hw => ((H.mem_neighborFinset s w).mp hw).2.2)
  have cut : (boundaryIncidences coreBoundaryInner p.boundary s).card ≤ D-(shoreGraph G).degree s := by
    apply (boundary_count coreBoundaryInner p.boundary s).trans
    rw [Fintype.card_subtype]
    exact (filter_size _ _ _ _).le.trans (coreBoundary_fiber_card G cap s).le
  refine ⟨(card_union_le ..).trans (Nat.add_le_add cut (h.trans deg)),?_⟩
  intro low
  have empty : shoreIncidences H p.inside s = ∅ := eq_empty_iff_forall_notMem.mpr
    (fun c hit => low (inside_incident_high _ _ p.inside s c hit))
  change (boundaryIncidences coreBoundaryInner p.boundary s ∪ shoreIncidences H p.inside s).card ≤ _
  rw [empty,union_empty]
  exact cut

theorem ban_outer (p : PhysicalBoundaryData G D A B O k) (x : X) (cap : ∀ v, G.degree v ≤ D) :
    (p.ban (.inr x)).card ≤ (crossingAtOuter G x).card+B.card := by
  classical
  let H := insideCenters (exteriorGraph G) B
  have h := shore_incidence_count H p.outside x
  have deg : H.degree x ≤ B.card := card_le_card (fun w hw => ((H.mem_neighborFinset x w).mp hw).2.2)
  have outer := (core_boundary_sizes G D cap).2.1 x
  exact (card_union_le ..).trans (Nat.add_le_add
    ((boundary_count coreBoundaryRight p.boundary (.inl x)).trans ((card_instance _ _).le.trans outer.le)) (h.trans deg))

theorem ban_columns (p : PhysicalBoundaryData G D A B O k) (c : Fin (D+1)) :
    (univ.filter (fun v => c ∈ p.ban v)).card ≤ 2*k+A.card+B.card := by
  classical
  let L := univ.filter (fun s : S => c ∈ boundaryIncidences coreBoundaryInner p.boundary s)
  let R := univ.filter (fun x : X => c ∈ boundaryIncidences coreBoundaryRight p.boundary (Sum.inl x))
  have lc : L.card ≤ k := (filter_size _ _ _ _).le.trans
    ((boundary_label_vertices coreBoundaryInner p.boundary c).trans (p.uses c))
  have rc : R.card ≤ k := by
    let all := univ.filter (fun v => c ∈ boundaryIncidences coreBoundaryRight p.boundary v)
    have inj : R.card ≤ all.card := card_le_card_of_injOn Sum.inl
      (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Sum.inl_injective.injOn
    exact inj.trans ((filter_size _ _ _ _).le.trans
      ((boundary_label_vertices coreBoundaryRight p.boundary c).trans (p.uses c)))
  have sub : univ.filter (fun v => c ∈ p.ban v) ⊆ (L ∪ A).disjSum (R ∪ B) := by
    intro v hv
    have := (mem_filter.mp hv).2
    rcases v with v|x
    · apply inl_mem_disjSum.mpr
      rcases mem_union.mp this with cut|inner
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,cut⟩)
      · exact mem_union_right _ (inside_incident_high _ _ p.inside v c inner)
    · apply inr_mem_disjSum.mpr
      rcases mem_union.mp this with cut|inner
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,cut⟩)
      · exact mem_union_right _ (inside_incident_high _ _ p.outside x c inner)
  have total := card_le_card sub
  rw [card_disjSum] at total
  have := card_union_le L A
  have := card_union_le R B
  omega

end PhysicalBoundaryData

end Conformability
