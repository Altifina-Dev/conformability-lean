import Conformability.CommonBoundaryCompletion
import Conformability.FinishBoundaryStars

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation
open private filter_size from Conformability.PhysicalBoundaryLists

private theorem degree_instance {T : Type*} (H : SimpleGraph T) (v : T) (a b : Fintype (H.neighborSet v)) :
    @SimpleGraph.degree T H v a = @SimpleGraph.degree T H v b := by rw [Subsingleton.elim a b]

private theorem filter_both {T : Type*} (s : Finset T) (p q : T → Prop)
    (a : DecidablePred (fun v => p v ∧ q v)) (b : DecidablePred q) :
    (@Finset.filter T (fun v => p v ∧ q v) a s).card ≤ (@Finset.filter T q b s).card := by
  apply card_le_card
  intro v hv
  simp only [mem_filter] at hv ⊢
  exact ⟨hv.1,hv.2.2⟩

variable {S X : Type*} [Fintype S] [Fintype X] {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj]
    {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}

set_option maxHeartbeats 800000 in
theorem finish_common_inner (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (permitted : ∀ v, c v ∉ p.ban v) (cap : ∀ v, G.degree v ≤ D)
    (parity : ∀ i, ((univ.filter (fun v : S => c (.inl v) = i)).card + (requestClass p.boundary i).card)%2 =
      Fintype.card S%2)
    (classes : ∀ i, (univ.filter (fun v : S => c (.inl v) = i)).card ≤ 2)
    (a d : ℕ) (degree : ∀ s, D-(shoreGraph G).degree s ≤ d)
    (low : ∀ s ∉ A, D-(shoreGraph G).degree s ≤ a)
    (room : (1+a)+(2+k)+3*A.card+d < D) :
    ∃ f : ListEdgeColoring (touchingCenters (shoreGraph G) A) (p.innerPalette c),
      (∀ x : ↥Aᶜ, (f.free x.val).card = (afterStars (shoreGraph G) A).degree x) ∧
      (∀ i, Even ((univ.filter (fun x : ↥Aᶜ => i ∈ f.free x.val)).card)) ∧
      (∀ x ∉ A, D+1-(f.free x).card ≤ 1+a+A.card) ∧
      ∀ i, (univ.filter (fun x : ↥Aᶜ => i ∉ f.free x.val)).card ≤ 2+k+A.card := by
  classical
  let J := shoreGraph G
  let H := insideCenters J A
  let P := p.innerPalette c
  have bound (s : S) : J.degree s ≤ D := by
    have := splitDegree G s
    have := cap (.inl s)
    change (shoreGraph G).degree s ≤ D
    omega
  have avoid (e : CoreBoundaryEdge G D) : c (.inl (coreBoundaryInner e)) ≠ p.boundary e :=
    fun eq => permitted _ (mem_union_left _ (eq.symm ▸ p.inner_used e))
  obtain ⟨rows,cols,miss,absent⟩ := core_boundary_palette_estimates J D _ _ p.boundary
    (fun s => c (.inl s)) p.matching avoid bound (coreBoundary_fiber_card G cap) parity k classes p.uses
  have allowed (x y : S) (h : H.Adj x y) : p.inside ⟨s(x,y),h⟩ ∈ P x := by
    simp only [P,innerPalette,boundaryPalette,mem_compl,mem_insert]
    rintro (vtx|used)
    · have hcol : c (.inl x) ∈ shoreIncidences H p.inside x := by
        simp only [shoreIncidences,mem_image,mem_filter,mem_univ,true_and]
        exact ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,vtx⟩
      exact permitted _ (mem_union_right _ hcol)
    · simp only [boundaryIncidences,mem_image,mem_filter,mem_univ,true_and] at used
      obtain ⟨e,atX,eq⟩ := used
      exact p.innerAvoid ⟨s(x,y),h⟩ e (atX ▸ Sym2.mem_mk_left x y) eq.symm
  let g := ListEdgeColoring.ofLineGraph p.inside allowed
  obtain ⟨f,_,rm,cm⟩ := finish_boundary_stars J P A g (1+a) (2+k)
    (fun v _ => (degree_instance J v _ _).le.trans (rows v).ge) (by
      intro v _
      rw [show (P v).card = J.degree v from rows v]
      have h := degree v
      change D-J.degree v ≤ d at h
      omega) (by
      intro v hv
      have h := miss v
      rw [Fintype.card_fin] at h ⊢
      exact h.le.trans (Nat.add_le_add_left (low v hv) 1)) (fun i => (filter_both _ _ _ _ _).trans (absent i))
  obtain ⟨r,e⟩ := residual_star_palettes (G := J) (U := A) (P := P) f
    (fun v => (rows v).trans (degree_instance J v _ _))
    (fun i => (congrArg Even (filter_size _ _ _ _)).mpr (cols i))
  refine ⟨f,fun x => (r x).trans (degree_instance _ _ _ _),
    fun i => (congrArg Even (filter_size _ _ _ _)).mpr (e i),
    fun x hx => by simpa only [Fintype.card_fin] using rm x hx,fun i => (filter_size _ _ _ _).le.trans (cm i)⟩

end Conformability.PhysicalBoundaryData
