import Conformability.MaximumCutDeficits
import Conformability.BipartiteOrdinaryDegrees

/-! Internal degree, heavy vertices, and center neighbors on a surviving ordinary shore. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev onShore (S : Finset V) : SimpleGraph S := G.comap (Function.Embedding.subtype (fun v => v ∈ S))

private theorem neighbor_map (S : Finset V) (x : S) :
    ((onShore G S).neighborFinset x).map (Function.Embedding.subtype (fun v => v ∈ S)) = G.neighborFinset x.val ∩ S := by
  ext v
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_map.mp h
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (((onShore G S).mem_neighborFinset _ _).mp hy),y.property⟩
  · intro h
    obtain ⟨adj,hy⟩ := mem_inter.mp h
    exact mem_map.mpr ⟨⟨v,hy⟩,((onShore G S).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp adj),rfl⟩

/-- Deleting any number of ordinary positions from a shore only decreases its
internal degree, which is at most the crossing deficit in the original graph. -/
theorem shore_degree_deficit (A S : Finset V) (D : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (side : S ⊆ A ∨ S ⊆ Aᶜ) (x : S) : (onShore G S).degree x ≤ D-(crossNeighbors G A x.val).card := by
  let Y := G.neighborFinset x.val ∩ S
  let Z := crossNeighbors G A x.val
  have sep : Disjoint Y Z := by
    apply Finset.disjoint_left.mpr
    intro w hY hZ
    have wz := (mem_filter.mp hZ).2
    have wS := (mem_inter.mp hY).2
    rcases side with h|h
    · exact wz ⟨fun _ => h wS,fun _ => h x.property⟩
    · exact wz ⟨fun hx => False.elim ((mem_compl.mp (h x.property)) hx),
        fun hw => False.elim ((mem_compl.mp (h wS)) hw)⟩
  have sub : Y ∪ Z ⊆ G.neighborFinset x.val := union_subset inter_subset_left (filter_subset _ _)
  have size := card_le_card sub
  rw [card_union_of_disjoint sep,G.card_neighborFinset_eq_degree] at size
  have deg := congrArg Finset.card (neighbor_map G S x)
  rw [card_map,card_neighborFinset_eq_degree] at deg
  change (onShore G S).degree x=Y.card at deg
  change (onShore G S).degree x ≤ D-Z.card
  have := cap x.val
  omega

theorem shore_heavy_bound (A S : Finset V) (D g heavy : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (side : S ⊆ A ∨ S ⊆ Aᶜ)
    (budget : Fintype.card V*D < (g+1)*(heavy+1)+2*edgeCutSize G A) :
    (univ.filter (fun v : S => g < (onShore G S).degree v)).card ≤ heavy := by
  let T := univ.filter (fun v : S => g < (onShore G S).degree v)
  let E := univ.filter (fun v : V => g < D-(crossNeighbors G A v).card)
  have sub : T.map (Function.Embedding.subtype (fun v => v ∈ S)) ⊆ E := by
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact mem_filter.mpr ⟨mem_univ _,((mem_filter.mp hx).2).trans_le (shore_degree_deficit G A S D cap side x)⟩
  have bound := card_le_card sub
  rw [card_map] at bound
  have count := exceptional_count G A D g cap
  change (g+1)*E.card+2*edgeCutSize G A ≤ Fintype.card V*D at count
  change T.card ≤ heavy
  by_contra! h
  have mul := Nat.mul_le_mul_left (g+1) (show heavy+1 ≤ E.card by omega)
  omega

/-- An exceptional center has at most D-t neighbors on the actual remaining
position set, even after an optional reserved vertex has been removed. -/
theorem shore_center_neighbors (A S : Finset V) (D t : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (best : ∀ T, edgeCutSize G T ≤ edgeCutSize G A) (half : 2*t ≤ D)
    (side : S ⊆ A ∨ S ⊆ Aᶜ) (u : V) (high : t < D-(crossNeighbors G A u).card) :
    (univ.filter (fun v : S => G.Adj u v.val)).card ≤ D-t := by
  let inc := Function.Embedding.subtype (fun v => v ∈ S)
  have sub : (univ.filter (fun v : S => G.Adj u v.val)).map inc ⊆ G.neighborFinset u ∩ S := by
    intro v h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp h
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2,x.property⟩
  have count := card_le_card sub
  rw [card_map] at count
  have both := maximum_cut_neighbor_cap G A D t cap best half high
  rcases side with l|r
  · exact count.trans ((card_le_card (inter_subset_inter_left l)).trans both.1)
  · exact count.trans ((card_le_card (inter_subset_inter_left r)).trans both.2)

end Conformability.BipartiteAuxiliary
