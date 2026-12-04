import Conformability.PartialShorePalettes

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation
open private degree_instance from Conformability.CommonInnerStars
open private filter_size from Conformability.PhysicalBoundaryLists

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {O : Finset (Fin (D+1))}

set_option maxHeartbeats 800000 in
/-- Stop after the edges joining two high vertices, as required in §4.2.
Each low vertex retains precisely its original list. The colored outer
shore and all crossing edges can be restored after completing the
remaining inner graph. -/
theorem remove_high_pairs (p : PhysicalBoundaryData G D A univ O k) (c : G.Coloring (Fin (D+1)))
    (permitted : ∀ v, c v ∉ p.ban v) (cap : ∀ v, G.degree v ≤ D)
    (parity : ∀ i, ((univ.filter (fun v : S => c (.inl v)=i)).card + (requestClass p.boundary i).card)%2 =
      Fintype.card S%2)
    (classes : ∀ i, (univ.filter (fun v : S => c (.inl v)=i)).card ≤ 2) :
    let J := shoreGraph G
    let R := J.deleteEdges (insideCenters J A).edgeSet
    ∃ (P : S → Finset (Fin (D+1))) (vcol : R.Coloring (Fin (D+1))),
      (∀ v, vcol v = c (.inl v) ∧ vcol v ∉ P v) ∧ (∀ v, (P v).card=R.degree v) ∧
      (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)) ∧ (∀ v ∉ A, P v=p.innerPalette c v) ∧
      (∀ v, D+1-(P v).card ≤ 1+(D-J.degree v)+A.card) ∧
      (∀ i, (univ.filter (fun v => v∉A ∧ i∉P v)).card ≤ 2+k) ∧
      (ListEdgeColoring R P → Nonempty (TotalColoring G (D+1))) := by
  classical
  let J := shoreGraph G
  let H := insideCenters J A
  let R := J.deleteEdges H.edgeSet
  let L := p.innerPalette c
  have bound (s : S) : J.degree s ≤ D := by
    change (shoreGraph G).degree s ≤ D
    have := splitDegree G s
    have := cap (.inl s)
    omega
  have avoid (e : CoreBoundaryEdge G D) : c (.inl (coreBoundaryInner e)) ≠ p.boundary e :=
    fun eq => permitted _ (mem_union_left _ (eq.symm ▸ p.inner_used e))
  obtain ⟨rows,cols,miss,absent⟩ := core_boundary_palette_estimates J D _ _ p.boundary
    (fun s => c (.inl s)) p.matching avoid bound (coreBoundary_fiber_card G cap) parity k classes p.uses
  have allowed (x y : S) (h : H.Adj x y) : p.inside ⟨s(x,y),h⟩ ∈ L x := by
    simp only [L,innerPalette,boundaryPalette,mem_compl,mem_insert]
    rintro (vtx|used)
    · apply permitted (.inl x)
      simp only [ban,Sum.elim_inl,mem_union]
      right
      simp only [shoreIncidences,mem_image,mem_filter,mem_univ,true_and]
      exact ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,vtx⟩
    · simp only [boundaryIncidences,mem_image,mem_filter,mem_univ,true_and] at used
      obtain ⟨e,atX,eq⟩ := used
      exact p.innerAvoid ⟨s(x,y),h⟩ e (atX ▸ Sym2.mem_mk_left x y) eq.symm
  let f := ListEdgeColoring.ofLineGraph p.inside allowed
  obtain ⟨r,e,glue⟩ := remove_colored_subgraph (G := J) (H := H) (fun _ _ h => h.1) f
    (fun v => (rows v).trans (degree_instance J v _ _))
    (fun i => (congrArg Even (filter_size _ _ _ _)).mpr (cols i))
  let vcol := Coloring.mk (G := R) (fun v => c (.inl v)) (fun {_ _} h => c.valid (deleteEdges_adj.mp h).1)
  have low (v : S) (hv : v ∉ A) : f.free v = L v := by
    have empty : f.used v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro i hit
      simp only [ListEdgeColoring.used,mem_image] at hit
      obtain ⟨w,hw,_⟩ := hit
      exact hv ((H.mem_neighborFinset v w).mp hw).2.1
    simp only [ListEdgeColoring.free,empty,sdiff_empty]
  refine ⟨f.free,vcol,?_,fun v => (r v).trans (degree_instance _ _ _ _),
    fun i => (congrArg Even (filter_size _ _ _ _)).mpr (e i),low,?_,?_,?_⟩
  · intro v
    refine ⟨rfl,fun hit => ?_⟩
    simp only [ListEdgeColoring.free,L,innerPalette,boundaryPalette,mem_sdiff,mem_compl,mem_insert,not_or] at hit
    exact hit.1.1 rfl
  · intro v
    rw [f.free_card]
    have n : H.degree v ≤ A.card := card_le_card (fun x hx => ((H.mem_neighborFinset v x).mp hx).2.2)
    have h := miss v
    rw [Fintype.card_fin] at h
    change D+1-(L v).card = 1+(D-(shoreGraph G).degree v) at h
    have subtract (t u a : ℕ) (ht : t ≤ A.card) (hu : D+1-u=1+a) :
        D+1-(u-t) ≤ 1+a+A.card := by omega
    exact subtract _ _ _ ((degree_instance H v _ _).le.trans n) h
  · intro i
    apply le_trans _ (absent i)
    apply card_le_card
    intro v hv
    simp only [mem_filter,mem_univ,true_and] at hv ⊢
    have safe := hv.2
    rw [low v hv.1] at safe
    exact safe
  · intro inner
    obtain ⟨inner'⟩ := glue inner
    obtain ⟨outer⟩ := p.whole_exterior c permitted
    exact p.complete c permitted inner' outer

end Conformability.PhysicalBoundaryData
