import Conformability.CommonTwoCoreCorrection
import Conformability.GlueStarPalettes

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- Under the common two-core hypotheses the remaining graph gets a full
list coloring, suitable for gluing to either exterior preparation. -/
theorem common_two_core_completion :
    ∃ ε : ℝ, 0<ε ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj] {D : ℕ} (c : G.Coloring (Fin (D+1))) (P : V → Finset (Fin (D+1)))
      (A B Y Z : Finset V), Disjoint A B → Disjoint (A∪B) Y → A∪B∪Y=univ →
      ∀ (T : SimpleGraph (Fin (D+1))) [DecidableRel T.Adj] (_L : PathLabels T), T.Connected →
      ∀ cross : T.edgeSet → MarkedCrossing G A B, ∀ b : ℕ,
      0<b → 100*b≤D+1 → Y.card≤b → A.card+B.card≤3*(D+1) →
      (∀ v∈A, (G.neighborFinset v∩B).card≤b) → (∀ v∈B, (G.neighborFinset v∩A).card≤b) →
      (∀ v, (univ.filter (fun i => (cross i).path.Touches v)).card≤b) → (∀ i, T.degree i≤3) →
      (∀ i v j, (cross i).path.Touches v → j∈i.val → j∈P v) → (∀ v i, i∈P v → c v≠i) →
      (∀ e i j, (cross i).path.Uses e → (cross j).path.Uses e → i=j) →
      (∀ i j v j', (cross i).path.Touches v → (cross j).path.Touches v → j'∈i.val → j'∈j.val → i=j) →
      (∀ x∈Z, ∀ y∈Z, ¬G.Adj x y) →
      (∀ v∈A∪B, (P v)ᶜ.card≤b) → (∀ v∈Y, v∉Z → (P v)ᶜ.card≤b) →
      (∀ v∈Y, (P v)ᶜ.card≤(D+1)/2+b) → (∀ i, ((A∪B).filter (fun v => i∉P v)).card≤b) →
      (∀ v, (P v).card=G.degree v) → (∀ i, Even ((univ.filter (fun v => i∈P v)).card)) →
      (16*b:ℝ)≤ε*A.card → (16*b:ℝ)≤ε*B.card → N≤A.card → N≤B.card →
      3*A.card≤4*(G.induce (A : Set V)).minDegree → 3*B.card≤4*(G.induce (B : Set V)).minDegree →
      Nonempty (ListEdgeColoring G P) := by
  obtain ⟨ε,pos,N,finish⟩ := finish_two_core_palettes
  refine ⟨ε,pos,N,?_⟩
  intro V _ _ G _ D c P A B Y Z ab wy cover T _ L conn cross b bp scale ys order left right loads degree
    initial avoid dis separate ind omitC omitY omitH omitL rows even εA εB sizeA sizeB minA minB
  classical
  obtain ⟨Q,_,blank,safe,good⟩ := common_two_core_correction c P Y Z ab wy cover L conn cross b bp
    (by simpa using scale) ys (by simpa using order) left right loads degree initial avoid dis separate ind
    omitC omitY (by simpa using omitH) omitL rows even
  have ra := good A (mem_insert_self ..)
  have rb := good B (mem_insert_of_mem (mem_singleton_self _))
  have sub (v : V) : afterBoundary P Q v⊆P v := filter_subset ..
  have free (v : V) (i : Fin (D+1)) (h : i∈afterBoundary P Q v) := (mem_filter.mp h).2
  have tol {k m : ℕ} (h : k≤16*b) (bound : (16*b:ℝ)≤ε*m) : (k:ℝ)≤ε*m := by
    exact (by exact_mod_cast h : (k:ℝ)≤16*b).trans bound
  obtain ⟨col,_,_,ok⟩ := finish G (by omega : 0<D+1) Q A B ab (fun e h => (blank e).mpr h)
    (fun e ha hb => by
      apply Option.isSome_iff_ne_none.mpr
      exact fun he => ((blank e).mp he).elim ha hb) P safe (fun v => afterBoundary P Q v.val) (fun v => afterBoundary P Q v.val)
    (fun v => sub v.val) (fun v => sub v.val) (fun v => free v.val) (fun v => free v.val)
    (fun v => (ra.1 v).1) (fun v => (rb.1 v).1)
    (fun v => tol (by have h := (ra.1 v).2;rw [Fintype.card_fin] at h;omega) εA)
    (fun v => tol (by have h := (rb.1 v).2;rw [Fintype.card_fin] at h;omega) εB)
    (fun i => ⟨(ra.2 i).1,tol (ra.2 i).2 εA⟩) (fun i => ⟨(rb.2 i).1,tol (rb.2 i).2 εB⟩) sizeA sizeB minA minB
  exact ⟨ListEdgeColoring.ofLineGraph col.edge (fun x y h => ok ⟨s(x,y),h⟩ x (Sym2.mem_mk_left _ _))⟩
end Conformability.CrossingSelection
