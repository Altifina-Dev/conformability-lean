import Conformability.CommonBoundaryCompletion
import Conformability.FinishBoundaryStars
import Conformability.EvenExteriorCompletion
import Conformability.OneCoreInstanceTransport

/-! Completing the actual exterior edge coloring in the large-exterior boundary case. -/

namespace Conformability.PhysicalBoundaryData

open SimpleGraph Finset
open scoped Classical
open private filter_size from Conformability.PhysicalBoundaryLists
open private boundary_count card_instance from Conformability.PhysicalBoundaryLists

variable {S X : Type*} [Fintype S] [Fintype X]
    {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj] {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}

set_option maxHeartbeats 450000

private theorem outer_precolor_allowed (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (permitted : ∀ v, c v ∉ p.ban v) (x y : X) (h : (insideCenters (exteriorGraph G) B).Adj x y) :
    p.outside ⟨s(x,y),h⟩ ∈ p.outerPalette c x := by
  classical
  let H := insideCenters (exteriorGraph G) B
  simp only [outerPalette,mem_compl,mem_insert]
  rintro (vtx|unavailable)
  · have hcol : c (.inr x) ∈ shoreIncidences H p.outside x := by
      simp only [shoreIncidences,mem_image,mem_filter,mem_univ,true_and]
      exact ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,vtx⟩
    exact permitted _ (mem_union_right _ hcol)
  · simp only [boundaryIncidences,mem_image,mem_filter,mem_univ,true_and] at unavailable
    obtain ⟨e,he,eq⟩ := unavailable
    exact p.outerAvoid ⟨s(x,y),h⟩ e x he (Sym2.mem_mk_left _ _) eq.symm

private theorem outer_palette_slack (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (cap : ∀ v, G.degree v ≤ D) (x : X) : D ≤ (p.outerPalette c x).card+(crossingAtOuter G x).card := by
  classical
  let T := boundaryIncidences coreBoundaryRight p.boundary (Sum.inl x)
  have out := (core_boundary_sizes G D cap).2.1 x
  have used : T.card ≤ (crossingAtOuter G x).card := (boundary_count coreBoundaryRight p.boundary (.inl x)).trans
    ((card_instance _ _).le.trans out.le)
  have add := card_insert_le (c (.inr x)) T
  change D ≤ (insert (c (.inr x)) T)ᶜ.card + _
  rw [card_compl,Fintype.card_fin]; omega

private theorem outer_palette_columns (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (inj : Function.Injective (fun x : X => c (.inr x))) (i : Fin (D+1)) :
    (univ.filter (fun x => x ∉ B ∧ i ∉ p.outerPalette c x)).card ≤ 1+k := by
  classical
  let P := p.outerPalette c
  let V := univ.filter (fun x : X => c (.inr x)=i)
  let T := univ.filter (fun x : X => i ∈ boundaryIncidences coreBoundaryRight p.boundary (.inl x))
  have one : V.card ≤ 1 := card_le_one.mpr (fun x hx y hy => inj ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
  have many : T.card ≤ k := by
    let all := univ.filter (fun v => i ∈ boundaryIncidences coreBoundaryRight p.boundary v)
    have incl : T.card ≤ all.card := card_le_card_of_injOn Sum.inl
      (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) Sum.inl_injective.injOn
    exact incl.trans ((filter_size _ _ _ _).le.trans ((boundary_label_vertices coreBoundaryRight p.boundary i).trans (p.uses i)))
  have cover : univ.filter (fun x => x ∉ B ∧ i ∉ P x) ⊆ V ∪ T := by
    intro x hx
    have h := (mem_filter.mp hx).2.2
    simp only [P,outerPalette,mem_compl,mem_insert,not_not] at h
    exact h.elim (fun eq => mem_union_left _ (mem_filter.mpr ⟨mem_univ _,eq.symm⟩))
      (fun g => mem_union_right _ (mem_filter.mpr ⟨mem_univ _,g⟩))
  exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add one many))

private theorem finish_outer_lists {X : Type*} [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj]
    (D t k : ℕ) (B : Finset X) (P : X → Finset (Fin (D+1))) (pre : ListEdgeColoring (insideCenters K B) P)
    (size : ∀ v ∈ B, K.degree v ≤ (P v).card)
    (space : ∀ v ∈ B, (1+t)+(1+k)+3*B.card < (P v).card)
    (rm : ∀ v ∉ B, D+1-(P v).card ≤ 1+t)
    (cm : ∀ i, (univ.filter (fun v => v ∉ B ∧ i ∉ P v)).card ≤ 1+k)
    (γ : ℝ) (pos : 0 < γ) (small : γ < 1) (big : 16/γ^2 ≤ (D+1:ℕ))
    (order : (Fintype.card X:ℝ) ≤ (1-γ)*(D+1:ℕ)) (thin : 2*((1+t+B.card:ℕ):ℝ) ≤ γ*(D+1:ℕ)/100) :
    Nonempty (ListEdgeColoring K P) := by
  classical
  obtain ⟨f,_,rows,_⟩ := finish_boundary_stars K P B pre (1+t) (1+k)
    (fun v hv => (core_degree_instance_eq K v).le.trans (size v hv)) space
    (by simpa only [Fintype.card_fin] using rm) (fun i => (filter_size _ _ _ _).le.trans (cm i))
  let R := afterStars K B
  have Xbound : Fintype.card ↥Bᶜ ≤ Fintype.card X := (Fintype.card_coe _).trans_le Bᶜ.card_le_univ
  obtain ⟨g⟩ := sparse_vertex_lists R γ (D+1) (1+t+B.card) (fun x => f.free x.val) pos small big
    ((show (Fintype.card ↥Bᶜ:ℝ) ≤ Fintype.card X by exact_mod_cast Xbound).trans order)
    (fun x => by simpa only [Fintype.card_fin] using rows x.val (mem_compl.mp x.property)) thin
  obtain ⟨full,_⟩ := f.glue_stars g
  exact ⟨full⟩

theorem finish_large_exterior {S X : Type*} [Fintype S] [Fintype X]
    {G : SimpleGraph (S ⊕ X)} [DecidableRel G.Adj] {D k : ℕ} {A : Finset S} {B : Finset X} {O : Finset (Fin (D+1))}
    (p : PhysicalBoundaryData G D A B O k) (c : G.Coloring (Fin (D+1)))
    (permitted : ∀ v, c v ∉ p.ban v) (inj : Function.Injective (fun x : X => c (.inr x))) (cap : ∀ v, G.degree v ≤ D)
    (t d : ℕ) (upper : ∀ x, (crossingAtOuter G x).card ≤ d) (low : ∀ x ∉ B, (crossingAtOuter G x).card ≤ t)
    (room : (1+t)+(1+k)+3*B.card+d < D) (γ : ℝ) (pos : 0 < γ) (small : γ < 1)
    (big : 16/γ^2 ≤ (D+1:ℕ)) (order : (Fintype.card X:ℝ) ≤ (1-γ)*(D+1:ℕ))
    (thin : 2*((1+t+B.card:ℕ):ℝ) ≤ γ*(D+1:ℕ)/100) :
    Nonempty (ListEdgeColoring (exteriorGraph G) (p.outerPalette c)) := by
  classical
  let P := p.outerPalette c
  have slack (v : X) : D ≤ (P v).card+(crossingAtOuter G v).card := outer_palette_slack p c cap v
  let pre : ListEdgeColoring (insideCenters (exteriorGraph G) B) P :=
    ListEdgeColoring.ofLineGraph p.outside (outer_precolor_allowed p c permitted)
  apply finish_outer_lists (exteriorGraph G) D t k B P pre _ _ _ (outer_palette_columns p c inj) γ pos small big order thin
  · intro v _
    have a := degree_outer_split G v
    have b := cap (.inr v)
    have h := slack v
    omega
  · intro v _
    have h := slack v
    have u := upper v
    omega
  · intro v hv
    have h := slack v
    have l := low v hv
    omega

end Conformability.PhysicalBoundaryData
