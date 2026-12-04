import Conformability.RetainedShorePalettes
import Conformability.SplitMarkedCore
import Conformability.PhysicalBoundaryLists

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private filter_size from Conformability.PhysicalBoundaryLists

variable {V : Type*} [Fintype V] [DecidableEq V]

noncomputable def centersOffShore (T A : Finset V) :=
  univ.filter (fun v => coreSplitEquiv T v ∉ A)

theorem centers_geometry (T A : Finset V) :
    (outerCenters (centersOffShore T A)).card=(T∪A)ᶜ.card ∧
    (univ.filter (fun s : ↥(T : Set V) => Sum.inl s ∉ centersOffShore T A)).card=(T∩A).card ∧
    (∀ x : CoreOutside T, x∈outerCenters (centersOffShore T A) ↔ x.val∉A) := by
  classical
  have out (u : CoreOutside T) : u∈outerCenters (centersOffShore T A) ↔ u.val∉A := by
    simp only [outerCenters,centersOffShore,mem_filter,mem_univ,true_and]
    rfl
  have inn (s : ↥(T : Set V)) : Sum.inl s ∉ centersOffShore T A ↔ s.val ∈ A := by
    simp only [centersOffShore,mem_filter,mem_univ,true_and,not_not]
    rfl
  refine ⟨?_,?_,out⟩
  · apply card_bij (fun u _ => u.val)
    · intro u hu; exact mem_compl.mpr (fun h => (mem_union.mp h).elim u.property ((out u).mp hu))
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro v hv
      have h := mem_compl.mp hv
      let x : CoreOutside T := ⟨v,fun k => h (mem_union_left _ k)⟩
      exact ⟨x,(out x).mpr (fun k => h (mem_union_right _ k)),rfl⟩
  · apply card_bij (fun u _ => u.val)
    · intro u hu; exact mem_inter.mpr ⟨u.property,(inn u).mp (mem_filter.mp hu).2⟩
    · intro _ _ _ _ h; exact Subtype.ext h
    · intro v hv
      let x : ↥(T : Set V) := ⟨v,(mem_inter.mp hv).1⟩
      exact ⟨x,mem_filter.mpr ⟨mem_univ _,(inn x).mpr (mem_inter.mp hv).2⟩,rfl⟩

set_option maxHeartbeats 600000 in
/-- Transport the released palettes back to the original deficient shore,
including any vertex that moved into the even core. -/
theorem retained_original_palettes (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ) (T A : Finset V)
    (cap : ∀ v, G.degree v≤D)
    (p : EvenCorePreparation (coreSplitGraph G T) D)
    (inside : ListEdgeColoring (shoreGraph (coreSplitGraph G T)) p.palette)
    (stars : ListEdgeColoring (touchingCenters (exteriorGraph (coreSplitGraph G T))
      (outerCenters (centersOffShore T A))) p.exteriorPalette) :
    ∃ P : ↥(A : Set V) → Finset (Fin (D+1)),
      (∀ v, (P v).card=(G.induce (A : Set V)).degree v + (D-G.degree v.val)) ∧
      (∀ i, (univ.filter (fun v => i ∉ P v)).card ≤ (T∩A).card+(T∪A)ᶜ.card+2) ∧
      (ListEdgeColoring (G.induce (A : Set V)) P → Nonempty (TotalColoring G (D+1))) := by
  classical
  let e := coreSplitEquiv T
  let K := coreSplitGraph G T
  let h : K ≃g G := ⟨e,Iff.rfl⟩
  let Z := centersOffShore T A
  have stay (x) : x∉Z ↔ e x∈A := by simp only [Z,centersOffShore,mem_filter,mem_univ,true_and,not_not,e]
  let g : StarRemainder Z ≃ ↥(A : Set V) := {
    toFun := fun v => ⟨e v.val,(stay v.val).mp (by simpa only [mem_compl] using v.property)⟩
    invFun := fun x => ⟨e.symm x.val,by
      simp only [mem_compl]
      apply (stay (e.symm x.val)).mpr
      rw [e.apply_symm_apply]
      exact x.property⟩
    left_inv := fun v => Subtype.ext (e.symm_apply_apply _)
    right_inv := fun v => Subtype.ext (e.apply_symm_apply _) }
  let j : afterStars K Z ≃g G.induce (A : Set V) := ⟨g,Iff.rfl⟩
  obtain ⟨P,rows,cols,fin⟩ := p.retained_palettes Z (split_core_cap G T D cap) inside stars
  let Q (x : ↥(A : Set V)) := P (g.symm x)
  refine ⟨Q,?_,?_,?_⟩
  · intro x
    have r := rows (g.symm x)
    have one := j.degree_eq (g.symm x)
    change (G.induce (A : Set V)).degree (g (g.symm x)) = _ at one
    rw [g.apply_symm_apply] at one
    have two := h.degree_eq (g.symm x).val
    change G.degree (e (e.symm x.val)) = _ at two
    rw [e.apply_symm_apply] at two
    exact r.trans (congrArg₂ Nat.add one.symm (congrArg (D-·) two.symm))
  · intro i
    have cc := cols i
    obtain ⟨out,inn,_⟩ := centers_geometry T A
    have move : (univ.filter (fun x => i∉Q x)).card ≤ (univ.filter (fun v => i∉P v)).card :=
      card_le_card_of_injOn g.symm (fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩) g.symm.injective.injOn
    exact (move.trans cc).trans_eq (congrArg (· + 2) (congrArg₂ Nat.add ((filter_size _ _ _ _).trans inn) out))
  · intro f
    let r : ListEdgeColoring (afterStars K Z) P := {
      label := fun x y => f.label (g x) (g y)
      symm := fun x y => f.symm _ _
      proper := fun x y z xy xz eq => g.injective (f.proper (g x) (g y) (g z) (j.map_rel_iff'.mpr xy) (j.map_rel_iff'.mpr xz) eq)
      permitted := fun x y xy => by simpa [Q] using f.permitted (g x) (g y) (j.map_rel_iff'.mpr xy) }
    obtain ⟨col⟩ := fin r
    exact col.of_occurs ⟨e.symm.toEmbedding,fun {x y} xy => by change G.Adj (e (e.symm x)) (e (e.symm y));simpa using xy⟩

end Conformability
