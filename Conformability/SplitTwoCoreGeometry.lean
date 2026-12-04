import Conformability.SplitMarkedCore
import Conformability.PrepareTwoCoreBoundary

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

omit [Fintype V] in
/-- Express both protected cores and all other inner vertices on the
actual split host used by the three Section 4.1 boundary preparations. -/
theorem split_two_core_geometry (S A B : Finset V) (ab : Disjoint A B) (inc : A∪B⊆S) :
    ∃ (L R U : Finset ↥(S : Set V)), L.card=A.card ∧ R.card=B.card ∧ U.card=(S\(A∪B)).card ∧
      Disjoint L R ∧ Disjoint L U ∧ Disjoint R U ∧ L∪R∪U=univ ∧
      (∀ v∈L, v.val∈A ∧ ((shoreGraph (coreSplitGraph G S)).neighborFinset v∩L).card=degreeInto G A v.val) ∧
      (∀ v∈R, v.val∈B ∧ ((shoreGraph (coreSplitGraph G S)).neighborFinset v∩R).card=degreeInto G B v.val) := by
  classical
  let J := shoreGraph (coreSplitGraph G S)
  let part (W : Finset V) := univ.filter (fun v : ↥(S : Set V) => v.val∈W)
  have size (W) (wi : W⊆S) : (part W).card=W.card := by
    apply card_bij (fun v _ => v.val)
    · intro v hv;exact (mem_filter.mp hv).2
    · intro _ _ _ _ h;exact Subtype.ext h
    · intro v hv;exact ⟨⟨v,wi hv⟩,mem_filter.mpr ⟨mem_univ _,hv⟩,rfl⟩
  have asub : A⊆S := subset_union_left.trans inc
  have bsub : B⊆S := subset_union_right.trans inc
  have density (W) (wi : W⊆S) (v : ↥(S : Set V)) : (J.neighborFinset v∩part W).card=degreeInto G W v.val := by
    unfold degreeInto
    apply card_bij (fun x _ => x.val)
    · intro x hx
      obtain ⟨adj,wx⟩ := mem_inter.mp hx
      exact mem_filter.mpr ⟨(mem_filter.mp wx).2,(J.mem_neighborFinset _ _).mp adj⟩
    · intro _ _ _ _ h;exact Subtype.ext h
    · intro x hx
      obtain ⟨wx,adj⟩ := mem_filter.mp hx
      let w : ↥(S : Set V) := ⟨x,wi wx⟩
      exact ⟨w,mem_inter.mpr ⟨(J.mem_neighborFinset _ _).mpr adj,mem_filter.mpr ⟨mem_univ _,wx⟩⟩,rfl⟩
  let U := S\(A∪B)
  have apart (W X : Finset V) (dis : Disjoint W X) : Disjoint (part W) (part X) :=
    Finset.disjoint_left.mpr (fun _ hw hx => Finset.disjoint_left.mp dis (mem_filter.mp hw).2 (mem_filter.mp hx).2)
  have away : Disjoint (A∪B) U := Finset.disjoint_left.mpr (fun _ h k => (mem_sdiff.mp k).2 h)
  refine ⟨part A,part B,part U,size _ asub,size _ bsub,size _ sdiff_subset,apart _ _ ab,
    apart _ _ (away.mono_left subset_union_left),apart _ _ (away.mono_left subset_union_right),?_,
    fun v hv => ⟨(mem_filter.mp hv).2,density A asub v⟩,fun v hv => ⟨(mem_filter.mp hv).2,density B bsub v⟩⟩
  apply eq_univ_of_forall
  intro v
  by_cases h : v.val∈A∪B
  · rcases mem_union.mp h with ha|hb
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,ha⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,hb⟩))
  · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,mem_sdiff.mpr ⟨v.property,h⟩⟩)
end Conformability.CrossingSelection
