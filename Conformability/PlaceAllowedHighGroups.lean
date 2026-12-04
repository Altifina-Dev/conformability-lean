import Conformability.MakeHighPositions

/-! Checking legality of every high label in the large-exterior grouping. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

theorem place_allowed_high_groups {V C K : Type*} [Fintype V] [Fintype C] [Fintype K] [Nonempty V]
    (J : SimpleGraph V) (I O P : Finset C) (dis : Disjoint I O) (center : I ↪ V)
    (ends : K × Bool ↪ V) (indep : ∀ j, ¬J.Adj (ends (j,false)) (ends (j,true)))
    (low : ∀ j d i, ends (j,d) ≠ center i)
    (row : ↥(I ∩ P) → Finset V) (outerBan : O → Finset V) (safe : C → V → Prop)
    (centerSafe : ∀ i, safe i.val (center i))
    (lowRows : ∀ i v, v ∈ row i → ∀ j, v ≠ center j)
    (fitRow : ∀ i v, v ∈ row i → safe i.val v ∧ ¬J.Adj (center ⟨i.val,(mem_inter.mp i.property).1⟩) v)
    (fitOuter : ∀ i v, v ∉ outerBan i → safe i.val v)
    (outerRoom : ∀ i, (outerBan i).card + O.card ≤ Fintype.card K)
    (innerRoom : ∀ i, (I ∩ P).card + 2*O.card ≤ (row i).card)
    (spare : (P \ (I ∪ O)).card + (I ∩ P).card + 2*O.card ≤ Fintype.card K)
    (size : Fintype.card V = Fintype.card C+P.card) :
    ∃ c : J.Coloring C, (∀ i, c (center i)=i.val) ∧ (∀ v, c v ∈ I ∪ O → safe (c v) v) ∧
      ∀ i, boundaryGroupSize (fun v => c v) i = if i ∈ P then 2 else 1 := by
  classical
  obtain ⟨p,hc,hr,ho,hpair,hrem⟩ := make_high_positions J I O P center ends indep low row outerBan lowRows outerRoom innerRoom spare
  have independent (i : P) : ¬J.Adj (p (pairPosition I O P i false)) (p (pairPosition I O P i true)) := by
    by_cases ii : i.val ∈ I
    · let q : ↥(I ∩ P) := ⟨i.val,mem_inter.mpr ⟨ii,i.property⟩⟩
      simpa [pairPosition,ii,hc,q] using (fitRow q _ (hr q)).2
    by_cases io : i.val ∈ O
    · simpa [pairPosition,ii,io] using hpair ⟨i.val,io⟩
    · let j : ↥(P \ (I ∪ O)) := ⟨i.val,mem_sdiff.mpr ⟨i.property,fun h => (mem_union.mp h).elim ii io⟩⟩
      simpa [pairPosition,ii,io,j] using hrem j
  obtain ⟨c,cp,cs,pairset,sz⟩ := place_high_groups J I O P p independent size
  have highPos (i : C) (mem : i ∈ I ∪ O) (v : V) (val : c v=i) : safe i v := by
    by_cases pair : i ∈ P
    · let j : P := ⟨i,pair⟩
      obtain ⟨d,rfl⟩ := pairset j v val
      rcases mem_union.mp mem with ii | io
      · let q : ↥(I ∩ P) := ⟨i,mem_inter.mpr ⟨ii,pair⟩⟩
        cases d
        · simpa [pairPosition,j,ii,hc] using centerSafe ⟨i,ii⟩
        · simpa [pairPosition,j,ii,q] using (fitRow q _ (hr q)).1
      · have notI : i ∉ I := fun h => disjoint_left.mp dis h io
        simpa [pairPosition,j,notI,io] using fitOuter ⟨i,io⟩ _ (ho ⟨i,io⟩ d)
    · let z : ↥Pᶜ := ⟨i,mem_compl.mpr pair⟩
      let j : highSingletons I O P := ⟨z,mem_filter.mpr ⟨mem_univ _,mem⟩⟩
      have one : boundaryGroupSize (fun v => c v) i=1 := by simp [sz,pair]
      have atV : v=p (singletonPosition I O P j) := equal_of_singleton_group _ _ one val (cs j)
      rw [atV]
      rcases mem_union.mp mem with ii | io
      · simpa [singletonPosition,j,z,ii,hc] using centerSafe ⟨i,ii⟩
      · have notI : i ∉ I := fun h => disjoint_left.mp dis h io
        simpa [singletonPosition,j,z,notI] using fitOuter ⟨i,io⟩ _ (ho ⟨i,io⟩ false)
  refine ⟨c,fun i => ?_,fun v h => highPos _ h v rfl,sz⟩
  by_cases ip : i.val ∈ P
  · simpa [pairPosition,i.property,hc] using cp ⟨i.val,ip⟩ false
  · let z : ↥Pᶜ := ⟨i.val,mem_compl.mpr ip⟩
    let j : highSingletons I O P := ⟨z,mem_filter.mpr ⟨mem_univ _,mem_union_left _ i.property⟩⟩
    simpa [singletonPosition,j,z,hc,i.property] using cs j

end Conformability
