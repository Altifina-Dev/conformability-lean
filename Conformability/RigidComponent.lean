import Conformability.RigidCrossPair

/-! Locating the reserved cross-shore independent pair in the actual graph of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

set_option maxHeartbeats 1000000 in
/-- Every ordinary vertex lies in the same regular connected component. Two
vertices of degree D have a common neighbor when the ambient graph has order
less than 2D. Closure under adjacency excludes all exceptional vertices. -/
theorem rigid_component (U : Finset V) (D : ℕ) (order : Fintype.card V < 2*D)
    (inh : ∃ v, v ∉ U) (isolated : ∀ x ∈ U, ∀ y ∉ U, ¬ G.Adj x y)
    (full : ∀ x ∉ U, G.degree x=D) :
    ∃ C : G.ConnectedComponent, (∀ v, v ∈ C.supp ↔ v ∉ U) ∧ C.toSimpleGraph.IsRegularOfDegree D := by
  obtain ⟨x,hx⟩ := inh
  let C := G.connectedComponentMk x
  have invariant {u v : V} (w : G.Walk u v) : u ∉ U → v ∉ U := by
    induction w with
    | nil => exact id
    | cons adj _ ih => exact fun nu => ih (fun hv => isolated _ hv _ nu adj.symm)
  have covers (y : V) : y ∈ C.supp ↔ y ∉ U := by
    constructor
    · intro hy
      exact invariant (C.reachable_of_mem_supp (show x ∈ C.supp from rfl) hy).some hx
    · intro hy
      have count := card_union_add_card_inter (G.neighborFinset x) (G.neighborFinset y)
      have cap := card_le_univ (G.neighborFinset x ∪ G.neighborFinset y)
      rw [G.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree,full x hx,full y hy] at count
      obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (G.neighborFinset x ∩ G.neighborFinset y).card by omega)
      have h := mem_inter.mp hz
      have xz := (G.mem_neighborFinset x z).mp h.1
      have yz := (G.mem_neighborFinset y z).mp h.2
      exact C.mem_supp_of_adj_mem_supp (C.mem_supp_of_adj_mem_supp (show x ∈ C.supp from rfl) xz) yz.symm
  refine ⟨C,covers,fun y => ?_⟩
  let e : C.toSimpleGraph.neighborSet y ≃ G.neighborSet y.val :=
    { toFun := fun u => ⟨u.val.val,u.property⟩
      invFun := fun u => ⟨⟨u.val,C.mem_supp_of_adj_mem_supp y.property u.property⟩,u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have d : C.toSimpleGraph.degree y = G.degree y.val := by
    rw [← C.toSimpleGraph.card_neighborSet_eq_degree,← G.card_neighborSet_eq_degree]
    exact Fintype.card_congr e
  exact d.trans (full y.val ((covers y.val).mp y.property))

/-- The component hypothesis of Theorem 2.6 supplies a crossing independent pair
whenever the two ordinary shores have odd size. -/
theorem rigid_reserved_pair (A U : Finset V) (D : ℕ) (order : Fintype.card V < 2*D)
    (left : Odd (A \ U).card) (right : Odd (Aᶜ \ U).card)
    (isolated : ∀ x ∈ U, ∀ y ∉ U, ¬ G.Adj x y) (full : ∀ x ∉ U, G.degree x=D)
    (conform : ∀ C : G.ConnectedComponent, Even (Fintype.card C) →
      C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D) :
    ∃ x ∈ A \ U, ∃ y ∈ Aᶜ \ U, ¬G.Adj x y := by
  obtain ⟨i,hi⟩ := left
  obtain ⟨j,hj⟩ := right
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (A \ U).card by omega)
  obtain ⟨C,covers,regular⟩ := rigid_component G U D order ⟨v,(mem_sdiff.mp hv).2⟩ isolated full
  let P := (univ : Finset C).filter (fun v => v.val ∈ A)
  let incl : C ↪ V := Function.Embedding.subtype (fun v => v ∈ C.supp)
  have hP : P.map incl = A \ U := by
    ext x
    constructor
    · rintro hx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨(mem_filter.mp hu).2,(covers u.val).mp u.property⟩
    · intro hx
      have h := mem_sdiff.mp hx
      exact mem_map.mpr ⟨⟨x,(covers x).mpr h.2⟩,mem_filter.mpr ⟨mem_univ _,h.1⟩,rfl⟩
  have hQ : Pᶜ.map incl = Aᶜ \ U := by
    ext x
    constructor
    · intro hx
      obtain ⟨u,hu,rfl⟩ := mem_map.mp hx
      exact mem_sdiff.mpr ⟨mem_compl.mpr (fun h => (mem_compl.mp hu) (mem_filter.mpr ⟨mem_univ _,h⟩)),
        (covers u.val).mp u.property⟩
    · intro hx
      have h := mem_sdiff.mp hx
      exact mem_map.mpr ⟨⟨x,(covers x).mpr h.2⟩,mem_compl.mpr (fun h' => (mem_compl.mp h.1) (mem_filter.mp h').2),rfl⟩
  have szP := congrArg Finset.card hP
  have szQ := congrArg Finset.card hQ
  rw [card_map] at szP szQ
  have total : P.card + Pᶜ.card = Fintype.card C := by simp
  have e : Even (Fintype.card C) := ⟨i+j+1,by omega⟩
  obtain ⟨x,hx,y,hy,nonedge⟩ := crossing_independent_pair C.toSimpleGraph D regular e
    (conform C e regular) P ⟨i,by omega⟩
  refine ⟨x.val,?_,y.val,?_,nonedge⟩
  · rw [← hP]
    exact mem_map.mpr ⟨x,hx,rfl⟩
  · rw [← hQ]
    exact mem_map.mpr ⟨y,mem_compl.mpr hy,rfl⟩

end Conformability.BipartiteAuxiliary
