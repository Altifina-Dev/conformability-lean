import Conformability.EvenCutStarLabels
import Conformability.GlueStarPalettes
import Conformability.OneCoreMarkedWalks
import Conformability.OneCoreInstanceTransport

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private afterStars_degree from Conformability.ResidualStarPalettes
open private total_of_incident_labels from Conformability.OddCoreCompletion

variable {S U : Type*} [Fintype S] [Fintype U]
variable {G : SimpleGraph (S⊕U)} [DecidableRel G.Adj] {D : ℕ}

set_option maxHeartbeats 600000 in
/-- Removing the retained colors gives the exact private surplus on the
original shore. A missing color there can meet a moved vertex, a single
cut edge, a single exterior vertex of its color, or a colored star. -/
theorem EvenCorePreparation.retained_palettes (p : EvenCorePreparation G D) (Z : Finset (S⊕U))
    (cap : ∀ v, G.degree v ≤ D)
    (inside : ListEdgeColoring (shoreGraph G) p.palette)
    (stars : ListEdgeColoring (touchingCenters (exteriorGraph G) (outerCenters Z)) p.exteriorPalette) :
    ∃ P : StarRemainder Z → Finset (Fin (D+1)),
      (∀ v, (P v).card=(afterStars G Z).degree v + (D-G.degree v.val)) ∧
      (∀ i, (univ.filter (fun v => i ∉ P v)).card ≤
        (univ.filter (fun s : S => Sum.inl s ∉ Z)).card + (outerCenters Z).card+2) ∧
      (ListEdgeColoring (afterStars G Z) P → Nonempty (TotalColoring G (D+1))) := by
  classical
  let K := touchingCenters G Z
  obtain ⟨f,cut⟩ := p.retain_stars Z inside stars
  refine ⟨fun x => f.free x.val,fun x => ?_,fun i => ?_,fun g => ?_⟩
  · rw [f.free_card,card_compl,card_singleton,Fintype.card_fin]
    have split := afterStars_degree G Z x
    have d := cap x.val
    have eq : ∀ a b d : ℕ, d≤D → d=a+b → D+1-1-a=b+(D-d) := by omega
    exact (eq _ _ _ d ((core_degree_instance_eq G x.val).trans split)).trans
      (congrArg₂ Nat.add (core_degree_instance_eq _ _) (congrArg (D-·) (core_degree_instance_eq _ _)))
  · let L := univ.filter (fun s : S => Sum.inl s ∉ Z)
    let V := univ.filter (fun u : U => p.col (.inr u)=i)
    let B := univ.filter (fun u : U => ∃ (s : S) (h : K.Adj (.inl s) (.inr u)),
      p.boundary (.inl ⟨(s,u),h.1⟩)=i)
    let T := univ.filter (fun u : U => ∃ z ∈ outerCenters Z, K.Adj (.inr z) (.inr u) ∧ f.label (.inr z) (.inr u)=i)
    have vsize : V.card ≤ 1 := card_le_one.mpr (fun x hx y hy => p.exteriorInjective
      ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm))
    have bsize : B.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      obtain ⟨s,h,eq⟩ := (mem_filter.mp hx).2
      obtain ⟨t,h',eq'⟩ := (mem_filter.mp hy).2
      have same : (⟨(s,x),h.1⟩ : CrossingAt G) = ⟨(t,y),h'.1⟩ := Sum.inl_injective (p.assignment.inj (eq.trans eq'.symm))
      exact congrArg (fun e : CrossingAt G => e.val.2) same
    have tsize : T.card ≤ (outerCenters Z).card := by
      have witness (u : T) : ∃ z ∈ outerCenters Z, K.Adj (.inr z) (.inr u.val) ∧ f.label (.inr z) (.inr u.val)=i :=
        (mem_filter.mp u.property).2
      choose z inz adj eq using witness
      let g (u : T) : outerCenters Z := ⟨z u,inz u⟩
      have inj : Function.Injective g := by
        intro x y he
        have same : z x=z y := congrArg Subtype.val he
        have h := adj x
        have c := eq x
        rw [same] at h c
        exact Subtype.ext (Sum.inr.inj (f.proper _ _ _ h (adj y) (c.trans (eq y).symm)))
      simpa only [Fintype.card_coe] using Fintype.card_le_of_injective g inj
    let bad := univ.filter (fun x : StarRemainder Z => i ∉ f.free x.val)
    have count : bad.card ≤ (L.disjSum (V∪B∪T)).card := by
      apply card_le_card_of_injOn Subtype.val _ Subtype.val_injective.injOn
      intro x hx
      rcases x with ⟨s|u,hxZ⟩
      · simp only [mem_compl] at hxZ
        exact inl_mem_disjSum.mpr (mem_filter.mpr ⟨mem_univ _,hxZ⟩)
      · apply inr_mem_disjSum.mpr
        have absent := (mem_filter.mp hx).2
        by_cases vc : p.col (.inr u)=i
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vc⟩))
        have seen : i∈f.used (.inr u) := by
          by_contra miss
          apply absent
          simpa only [ListEdgeColoring.free,mem_sdiff,mem_compl,mem_singleton] using And.intro (Ne.symm vc) miss
        simp only [ListEdgeColoring.used,mem_image] at seen
        obtain ⟨w,hw,eq⟩ := seen
        have adj := (K.mem_neighborFinset _ w).mp hw
        cases w with
        | inl s =>
          exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,s,adj.symm,
            (cut _ _ adj.symm).symm.trans ((f.symm _ _).trans eq)⟩))
        | inr z =>
          simp only [mem_compl] at hxZ
          have center : Sum.inr z ∈ Z := adj.2.resolve_left hxZ
          exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,z,mem_filter.mpr ⟨mem_univ _,center⟩,
            adj.symm,(f.symm _ _).trans eq⟩)
    rw [card_disjSum] at count
    have c := card_union_le (V∪B) T
    have c' := card_union_le V B
    change bad.card ≤ L.card + (outerCenters Z).card+2
    omega
  · obtain ⟨h,_⟩ := f.glue_stars g
    exact total_of_incident_labels p.col (fun x y _ => h.label x y) (fun x y _ => h.symm x y)
      (fun x y z xy xz => h.proper x y z xy xz) (fun x y xy eq => mem_compl.mp (h.permitted x y xy)
        (mem_singleton.mpr eq.symm))

end Conformability
