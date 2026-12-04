import Conformability.ResidualPhysicalCrossings
import Conformability.SplitTwoCoreGeometry
import Conformability.RestrictedCenterEdges

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} {G : SimpleGraph V}

noncomputable def insideShore (S W : Finset V) : Finset ↥(S : Set V) :=
  univ.filter (fun v => v.val∈W)

theorem mem_insideShore {S W : Finset V} (v : ↥(S : Set V)) : v∈insideShore S W ↔ v.val∈W := by
  classical
  simp [insideShore]

/-- Every selected physical path survives the restriction to the minimizing
inner graph and deletion of the edges with two high ends. The lift preserves
all incidences and edge-disjointness of the entire chosen family. -/
theorem cut_residual_routes {D : ℕ} (S A B : Finset V) (Z : Finset ↥(S : Set V))
    (p : Fin D → MarkedCrossing G A B)
    (live : ∀ i v, (p i).path.Touches v → v∈S)
    (low : ∀ i (v : ↥(S : Set V)), (p i).path.Touches v.val → v∉Z)
    (dis : ∀ i j e, (p i).path.Uses e → (p j).path.Uses e → i=j) :
    let J := shoreGraph (coreSplitGraph G S)
    let H := J.deleteEdges (insideCenters J Z).edgeSet
    ∃ (q : Fin D → MarkedCrossing H (insideShore S A) (insideShore S B)),
      (∀ i v, (q i).path.Touches v ↔ (p i).path.Touches v.val) ∧
      ∀ i j e, (q i).path.Uses e → (q j).path.Uses e → i=j := by
  classical
  dsimp only
  let J := shoreGraph (coreSplitGraph G S)
  let H := J.deleteEdges (insideCenters J Z).edgeSet
  let f : H →g G := ⟨Subtype.val,fun {_ _} a => (SimpleGraph.deleteEdges_adj.mp a).1⟩
  have lift (i : Fin D) := lift_crossing (p i) f Subtype.val_injective
    (insideShore S A) (insideShore S B) mem_insideShore mem_insideShore (by
      intro e used
      obtain ⟨v,hv,hl⟩ := (p i).path.meet
      have ve : v∈e.val := used.elim (fun h => h ▸ hv) (fun h => h ▸ hl)
      obtain ⟨w,pair⟩ := Sym2.mem_iff_exists.mp ve
      have tv := (p i).path.touches_of_use used ve
      have tw := (p i).path.touches_of_use used (pair ▸ Sym2.mem_mk_right _ _)
      let x : ↥(S : Set V) := ⟨v,live i v tv⟩
      let y : ↥(S : Set V) := ⟨w,live i w tw⟩
      have adj : J.Adj x y := G.mem_edgeSet.mp (pair ▸ e.property)
      have good : H.Adj x y := SimpleGraph.deleteEdges_adj.mpr ⟨adj,fun high =>
        low i x tv ((insideCenters J Z).mem_edgeSet.mp high).2.1⟩
      exact ⟨⟨s(x,y),good⟩,Subtype.ext pair.symm⟩)
  choose q uses touches using lift
  exact ⟨q,touches,fun i j e hi hj => dis i j (f.mapEdgeSet e) ((uses _ _).mp hi) ((uses _ _).mp hj)⟩

end Conformability.CrossingSelection
