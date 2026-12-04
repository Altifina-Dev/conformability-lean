import Conformability.BipartiteAllocation

/-! Gluing ordinary edges, fixed exceptional edges, and independently chosen exceptional stars. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open private add_ordinary_edges from Conformability.BipartiteAllocation

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Independently prescribed free stars, fixed exceptional-exceptional edges, and
ordinary edges give one genuine edge subset with their exact exceptional degrees
and additive weight under *every* edge weight function. -/
theorem assemble_assignment (U : Finset V) (S O : Finset (Sym2 V)) (k : ℕ)
    (innerSub : S ⊆ inner J U) (outSub : O ⊆ ordinary J U)
    (T : U → Finset (Sym2 V)) (freeSub : ∀ u, T u ⊆ free J U u.val)
    (quota : ∀ u : U, (J.incidenceFinset u.val ∩ S).card + (T u).card = k) :
    ∃ F ⊆ J.edgeFinset, F ∩ inner J U = S ∧
      (∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k) ∧
      ∀ w : Sym2 V → ℤ, (∑ e ∈ F, w e) =
        (∑ e ∈ S, w e) + (∑ e ∈ O, w e) + ∑ u : U, ∑ e ∈ T u, w e := by
  let L := (univ : Finset U).biUnion T
  have info {e : Sym2 V} (he : e ∈ L) :
      ∃ u : U, e ∈ T u ∧ e ∈ J.incidenceFinset u.val ∧ e ∉ inner J U := by
    obtain ⟨u,_,h⟩ := mem_biUnion.mp he
    exact ⟨u,h,(mem_sdiff.mp (freeSub u h)).1,(mem_sdiff.mp (freeSub u h)).2⟩
  have LL : ∀ u v : U, u ≠ v → Disjoint (T u) (T v) := fun u v h =>
    (free_disjoint J u.property v.property (fun e => h (Subtype.ext e))).mono (freeSub u) (freeSub v)
  have SL : Disjoint S L := Finset.disjoint_left.mpr fun _ hs hl => by
    obtain ⟨_,_,_,out⟩ := info hl
    exact out (innerSub hs)
  have sub : S ∪ L ⊆ J.edgeFinset := by
    apply union_subset (innerSub.trans (filter_subset _ _))
    intro e he
    obtain ⟨u,_,inc,_⟩ := info he
    exact J.incidenceFinset_subset u.val inc
  have fixed : (S ∪ L) ∩ inner J U = S := by
    ext e
    simp only [mem_inter,mem_union]
    constructor
    · rintro ⟨hs|hl,h⟩
      · exact hs
      · obtain ⟨_,_,_,out⟩ := info hl
        exact (out h).elim
    · exact fun h => ⟨Or.inl h,innerSub h⟩
  have choices (u : U) : J.incidenceFinset u.val ∩ L = T u := by
    ext e
    constructor
    · intro he
      obtain ⟨v,hv,_,outside⟩ := info (mem_inter.mp he).2
      have uf : e ∈ free J U u.val := mem_sdiff.mpr ⟨(mem_inter.mp he).1,outside⟩
      by_cases eq : v = u
      · exact eq ▸ hv
      · exact (Finset.disjoint_left.mp (free_disjoint J v.property u.property
          (fun h => eq (Subtype.ext h))) (freeSub v hv) uf).elim
    · intro h
      exact mem_inter.mpr ⟨(mem_sdiff.mp (freeSub u h)).1,mem_biUnion.mpr ⟨u,mem_univ _,h⟩⟩
  have degrees (u : V) (hu : u ∈ U) : (J.incidenceFinset u ∩ (S ∪ L)).card = k := by
    rw [inter_union_distrib_left,card_union_of_disjoint (SL.mono inter_subset_right inter_subset_right),
      choices ⟨u,hu⟩]
    exact quota ⟨u,hu⟩
  have allTouch (e : Sym2 V) (he : e ∈ S ∪ L) : ∃ u ∈ U, u ∈ e := by
    rcases mem_union.mp he with hs | hl
    · obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
      have aMem : a ∈ s(a,b) := Sym2.mem_iff.mpr (Or.inl rfl)
      exact ⟨a,(mem_filter.mp (innerSub hs)).2 (Sym2.mem_toFinset.mpr aMem),aMem⟩
    · obtain ⟨u,_,inc,_⟩ := info hl
      exact ⟨u.val,u.property,(J.mem_incidenceFinset.mp inc).2⟩
  obtain ⟨s,f,d,dis⟩ := add_ordinary_edges J sub fixed degrees allTouch outSub
  refine ⟨(S ∪ L) ∪ O,s,f,d,?_⟩
  intro w
  rw [sum_union dis,sum_union SL]
  have sumL : (∑ e ∈ L,w e) = ∑ u : U, ∑ e ∈ T u,w e := sum_biUnion (fun u _ v _ h => LL u v h)
  rw [sumL]
  omega

end Conformability.ExceptionalEdges
