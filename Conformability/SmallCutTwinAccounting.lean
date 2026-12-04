import Conformability.SmallCutStarData

/-! Crossing degree and color incidences at incomplete and complete stars of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

noncomputable abbrev TwinStars (A : Finset V) := Aᶜ \ BadStars G A

theorem small_twin_properties (A : Finset V) (D m : ℕ) (p : SmallFamilies G A D m)
    (cap : ∀ v,G.degree v ≤ D) (size : A.card=D) (missing : edgeCutSize G A+m=A.card*Aᶜ.card)
    (y : TwinStars G A) : G.neighborFinset y.val=A ∧
      occupiedSecond G A D (D-m) p.second ⟨y.val,(mem_sdiff.mp y.property).1⟩=∅ := by
  have hy := mem_sdiff.mp y.property
  have full := (small_cut_geometry G A D m size cap missing).2.2 y.val y.property
  have d : (missingGraph G A).degree y.val=0 := by
    by_contra! h
    exact hy.2 (mem_filter.mpr ⟨hy.1,by omega⟩)
  have all := missing_degree G A y.val
  rw [d,zero_add,ite_eq_right (mem_compl.mp hy.1),size] at all
  refine ⟨full.1,card_eq_zero.mp ?_⟩
  rw [occupiedSecond_size,zero_center_degree G A D cap]
  change D-(crossNeighbors G A y.val).card=0
  omega

theorem small_crossing_split (A : Finset V) (full : ∀ y : TwinStars G A,G.neighborFinset y.val=A) (a : A) :
    (univ.filter (fun t : BadStars G A => a∈starNeighbors G A t.val)).card+
      (TwinStars G A).card=(crossNeighbors G A a.val).card := by
  let T := BadStars G A
  let Y := TwinStars G A
  let K := T.filter (fun v => G.Adj v a.val)
  let inc := Function.Embedding.subtype (fun v => v∈T)
  have image : (univ.filter (fun t : T => a∈starNeighbors G A t.val)).map inc=K := by
    ext v
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨t.property,(mem_filter.mp (mem_filter.mp ht).2).2⟩
    · intro h
      obtain ⟨ht,adj⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨⟨v,ht⟩,mem_filter.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,adj⟩⟩,rfl⟩
  have dis : Disjoint K Y := Finset.disjoint_left.mpr (fun _ hk hy => (mem_sdiff.mp hy).2 (mem_filter.mp hk).1)
  have eq : K ∪ Y=crossNeighbors G A a.val := by
    ext v
    constructor
    · intro h
      rcases mem_union.mp h with k|y
      · obtain ⟨ht,adj⟩ := mem_filter.mp k
        have out := mem_compl.mp (mem_filter.mp ht).1
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr adj.symm,fun iff => out (iff.mp a.property)⟩
      · have out := mem_compl.mp (mem_sdiff.mp y).1
        have xy : G.Adj v a.val := (G.mem_neighborFinset _ _).mp ((full ⟨v,y⟩).symm ▸ a.property)
        exact mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy.symm,fun iff => out (iff.mp a.property)⟩
    · intro h
      obtain ⟨adj,diff⟩ := mem_filter.mp h
      have out : v∉A := fun hv => diff ⟨fun _ => hv,fun _ => a.property⟩
      by_cases t : v∈T
      · exact mem_union_left _ (mem_filter.mpr ⟨t,((G.mem_neighborFinset _ _).mp adj).symm⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨mem_compl.mpr out,t⟩)
  rw [← eq,card_union_of_disjoint dis,← image,card_map]

theorem small_second_on_bad (A : Finset V) (D m : ℕ) (p : SmallFamilies G A D m)
    (blank : ∀ y : TwinStars G A, occupiedSecond G A D (D-m) p.second ⟨y.val,(mem_sdiff.mp y.property).1⟩=∅)
    (j : Fin (D-m)) :
    (univ.filter (fun t : BadStars G A => j∈occupiedSecond G A D (D-m) p.second (badInB G t))).card =
      (univ.filter (fun u : smallSideTokens G A D => p.second (tokenEdge G A D u)=j)).card := by
  let inc : BadStars G A ↪ (Aᶜ : Finset V) :=
    ⟨badInB G,fun _ _ h => Subtype.ext (congrArg (fun z : (Aᶜ : Finset V) => z.val) h)⟩
  let S := univ.filter (fun t : BadStars G A => j∈occupiedSecond G A D (D-m) p.second (badInB G t))
  have eq : S.map inc=univ.filter (fun v : (Aᶜ : Finset V) => j∈occupiedSecond G A D (D-m) p.second v) := by
    ext v
    constructor
    · intro h
      obtain ⟨t,ht,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ht).2⟩
    · intro h
      have hit := (mem_filter.mp h).2
      have t : v.val∈BadStars G A := by
        by_contra off
        have clear := blank ⟨v.val,mem_sdiff.mpr ⟨v.property,off⟩⟩
        change occupiedSecond G A D (D-m) p.second v=∅ at clear
        rw [clear] at hit
        exact notMem_empty _ hit
      exact mem_map.mpr ⟨⟨v.val,t⟩,mem_filter.mpr ⟨mem_univ _,hit⟩,Subtype.ext rfl⟩
  change S.card=_
  rw [← card_map (f := inc),eq,occupiedSecond_column]

end Conformability.BipartiteAuxiliary
