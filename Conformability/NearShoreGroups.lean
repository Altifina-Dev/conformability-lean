import Conformability.NearShoreGroupBounds

/-! Forming actual independent pairs, singletons, and empty groups on a dense shore. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C]

structure PrescribedShoreGroups (J : SimpleGraph V) (Z : Finset V) (P E : Finset C)
    (ban : V → Finset C) where
  vertex : J.Coloring C
  size : ∀ i, boundaryGroupSize (fun v => vertex v) i = if i ∈ P then 2 else if i ∈ E then 0 else 1
  legal : ∀ i ∈ P ∪ E, ∀ v, vertex v=i → i ∉ ban v
  high : ∀ i, ((univ.filter (fun v => vertex v=i)) ∩ Z).card ≤ 1

/-- A matching of permissible nonedges produces every prescribed group,
including empty names. Each group has at most one high endpoint. -/
theorem prescribed_shore_groups [Nonempty V] (J : SimpleGraph V) (Z : Finset V)
    (P E : Finset C) (ban : V → Finset C) (dis : Disjoint P E) (k : ℕ)
    (matchable : HasMatchingOfSize (reducedComplement J Z) k)
    (room : ∀ i ∈ P, P.card+(univ.filter (fun v => i ∈ ban v)).card ≤ k)
    (size : Fintype.card V+E.card=Fintype.card C+P.card) : Nonempty (PrescribedShoreGroups J Z P E ban) := by
  classical
  obtain ⟨ends,edges⟩ := matchable
  obtain ⟨choice,allowed⟩ := choose_rare_pairs ends P ban (by simpa only [Fintype.card_fin] using room)
  let pick := (choice.prodMap (Function.Embedding.refl Bool)).trans ends
  have mixed (i : P) : pick (i,false) ∉ Z ∨ pick (i,true) ∉ Z := (edges (choice i)).2
  obtain ⟨v,name,only,count⟩ := shore_groups_from_pairs J P E dis pick
    (fun i => (edges (choice i)).1.2) size
  refine ⟨⟨v,count,?_,shore_pair_high_count (fun w => v w) P Z pick only mixed ?_⟩⟩
  · intro i im w eq
    by_cases ip : i ∈ P
    · let j : P := ⟨i,ip⟩
      rcases only j w eq with h|h
      · exact h ▸ allowed j false
      · exact h ▸ allowed j true
    · have ie := (mem_union.mp im).resolve_left ip
      have empty := count i
      simp only [ip,ie,ite_false,ite_true,boundaryGroupSize] at empty
      have pos : 0<(univ.filter (fun x => v x=i)).card := card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,eq⟩⟩
      omega
  · intro i ip
    have sz := count i
    change boundaryGroupSize (fun w => v w) i ≤ 1
    rw [sz,ite_eq_right ip]
    split <;> omega

/-- At order Δ+1 a positive deficiency gives a nonedge with a low end:
even a high witness has too many nonneighbors for all of them to be high. -/
theorem exceptional_shore_pair (J : SimpleGraph V) [DecidableRel J.Adj] (Z : Finset V) (D : ℕ)
    (size : Fintype.card V=D+1) (deficient : ∃ v, J.degree v<D)
    (high : ∀ v ∈ Z, J.degree v+Z.card≤D) : HasMatchingOfSize (reducedComplement J Z) 1 := by
  classical
  obtain ⟨v,defv⟩ := deficient
  have count := J.degree_compl v
  rw [size] at count
  have pair : ∃ w, (reducedComplement J Z).Adj v w := by
    by_cases marked : v ∈ Z
    · by_contra! h
      have sub : Jᶜ.neighborFinset v ⊆ Z.erase v := by
        intro w mem
        have edge := (Jᶜ.mem_neighborFinset v w).mp mem
        exact mem_erase.mpr ⟨edge.ne.symm,by by_contra off; exact h w ⟨edge,.inr off⟩⟩
      have small := card_le_card sub
      rw [card_erase_of_mem marked,Jᶜ.card_neighborFinset_eq_degree] at small
      have pos := card_pos.mpr ⟨v,marked⟩
      have lim := high v marked
      omega
    · have non : 0<(Jᶜ.neighborFinset v).card := by change 0<Jᶜ.degree v;omega
      obtain ⟨w,edge⟩ := card_pos.mp non
      exact ⟨w,(Jᶜ.mem_neighborFinset v w).mp edge,.inl marked⟩
  obtain ⟨w,adj⟩ := pair
  let f (z : Fin 1 × Bool) := if z.2 then w else v
  refine ⟨⟨f,?_⟩,fun i => adj⟩
  rintro ⟨a,x⟩ ⟨b,y⟩ h
  have ab : a=b := Subsingleton.elim _ _
  subst b
  cases x <;> cases y <;> simp_all [f,adj.ne,adj.ne.symm]

end Conformability
