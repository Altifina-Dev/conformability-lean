import Conformability.RigidZeroColor
import Conformability.RigidEdgeSpectrum
import Conformability.PhysicalSignedPreparation

/-! Even demands of individual edge colors in the rigid §6 parity case. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Every monochromatic matching counts its signed endpoints by its edge weights. -/
theorem signed_matching_incidence {r : ℕ} (f : J.lineGraph.Coloring (Fin r))
    (A B : Finset V) (i : Fin r) :
    ((endpoints f i ∩ A).card:ℤ)-(endpoints f i ∩ B).card =
      ∑ e ∈ colorClass f i, signedEdge (sideSign A B) e.val := by
  let T := colorClass f i
  have dis : (T : Set J.edgeSet).PairwiseDisjoint (fun e => e.val.toFinset) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro v h₁ h₂
    exact f.valid (lineGraph_adj_iff_exists.mpr ⟨ne,v,Sym2.mem_toFinset.mp h₁,Sym2.mem_toFinset.mp h₂⟩)
      (((mem_filter.mp ha).2 : f a=i).trans ((mem_filter.mp hb).2 : f b=i).symm)
  have weight (e : J.edgeSet) : (∑ v ∈ e.val.toFinset,sideSign A B v)=signedEdge (sideSign A B) e.val := by
    rcases e with ⟨⟨a,b⟩,he⟩
    have ne := (J.mem_edgeSet.mp he).ne
    change (∑ v ∈ s(a,b).toFinset,sideSign A B v)=sideSign A B a+sideSign A B b
    rw [show s(a,b).toFinset = {a,b} by ext v; simp [Sym2.mem_iff]]
    simp [ne]
  have count (S : Finset V) :
      (∑ v ∈ endpoints f i,if v ∈ S then (1:ℤ) else 0) = (endpoints f i ∩ S).card := by
    rw [← sum_filter,filter_mem_eq_inter]
    simp
  rw [← count,← count,← sum_sub_distrib]
  change ∑ v ∈ T.biUnion (fun e => e.val.toFinset),sideSign A B v = _
  rw [sum_biUnion dis]
  exact sum_congr rfl fun e _ => weight e

theorem even_demand {r : ℕ} (f : J.lineGraph.Coloring (Fin r)) (A B : Finset V) (i : Fin r)
    (diff : Even ((A.card:ℤ)-B.card))
    (edge : ∀ e ∈ J.edgeSet, Even (signedEdge (sideSign A B) e)) : Even (demand f A B i) := by
  unfold demand
  rw [signed_matching_incidence J f A B i]
  obtain ⟨d,hd⟩ := diff
  let w (e : J.edgeSet) := signedEdge (sideSign A B) e.val
  let T := colorClass f i
  have eq : (∑ e ∈ T,w e)=(∑ e ∈ T,w e/2)+(∑ e ∈ T,w e/2) := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    obtain ⟨h,hh⟩ := edge e.val e.property
    change w e = h+h at hh
    omega
  exact ⟨d-(∑ e ∈ T,w e/2),by change _-(∑ e ∈ T,w e)=_; omega⟩

end Conformability.SignedRequests

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem rigid_part_demand_even (A U : Finset V) (D r : ℕ) (F : Finset (Sym2 (Vertex G D)))
    (f : (part (graph G A U D) F).lineGraph.Coloring (Fin r)) (i : Fin r)
    (isolated : ∀ x ∈ U, ∀ y ∉ U, ¬ G.Adj x y) (full : ∀ x ∉ U, G.degree x=D)
    (diff : Even (((A \ U).card:ℤ)-(Aᶜ \ U).card)) :
    Even (demand f (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i) := by
  let L := originals G D (A \ U)
  let R := originals G D (Aᶜ \ U)
  have sg : sideSign L R = sign G A U D := by
    funext v
    rcases v with x | y
    · by_cases hu : x ∈ U <;> by_cases ha : x ∈ A <;>
        simp [L,R,sideSign,originals,sign,hu,ha]
    · simp [L,R,sideSign,originals,sign]
  apply even_demand (part (graph G A U D) F) f L R i (by simpa [L,R] using diff)
  rw [sg]
  intro e he
  exact rigid_edge_even G A U D isolated full e (SimpleGraph.edgeSet_mono (part_le _ F) he)

end Conformability.BipartiteAuxiliary
