import Conformability.ResidualPhysicalCrossings
import Conformability.CoreBoundaryMove

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable def survivingShore (Z W : Finset V) := univ.filter (fun v : ↥Zᶜ => v.val∈W)

theorem mem_surviving {Z W : Finset V} {v : ↥Zᶜ} : v∈survivingShore Z W ↔ v.val∈W := by simp [survivingShore]

theorem surviving_card (Z W : Finset V) (away : Disjoint W Z) : (survivingShore Z W).card=W.card := by
  classical
  apply card_bij (fun v _ => v.val)
  · intro v hv;exact mem_surviving.mp hv
  · intro _ _ _ _ eq;exact Subtype.ext eq
  · intro v hv
    let x : ↥Zᶜ := ⟨v,mem_compl.mpr (Finset.disjoint_left.mp away hv)⟩
    exact ⟨x,mem_surviving.mpr hv,rfl⟩

theorem surviving_neighbors (Z W : Finset V) (away : Disjoint W Z) (v : ↥Zᶜ) :
    ((afterStars G Z).neighborFinset v∩survivingShore Z W).card=(G.neighborFinset v.val∩W).card := by
  classical
  apply card_bij (fun x _ => x.val)
  · intro x hx
    obtain ⟨neighbor,inW⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (((afterStars G Z).mem_neighborFinset _ _).mp neighbor),mem_surviving.mp inW⟩
  · intro _ _ _ _ h;exact Subtype.ext h
  · intro x hx
    obtain ⟨neighbor,inW⟩ := mem_inter.mp hx
    let w : ↥Zᶜ := ⟨x,mem_compl.mpr (Finset.disjoint_left.mp away inW)⟩
    exact ⟨w,mem_inter.mpr ⟨((afterStars G Z).mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp neighbor),
      mem_surviving.mpr inW⟩,rfl⟩

theorem surviving_geometry (A B Z Y : Finset V) (ab : Disjoint A B)
    (az : Disjoint A (Z∪Y)) (bz : Disjoint B (Z∪Y)) (zy : Disjoint Z Y) (cover : A∪B∪(Z∪Y)=univ)
    (D h r : ℕ) (low : ∀ v∉Z, D≤G.degree v+h)
    (left : ∀ v∈A, (G.neighborFinset v\A).card≤r) (right : ∀ v∈B, (G.neighborFinset v\B).card≤r) :
    let a := survivingShore Z A
    let b := survivingShore Z B
    let y := survivingShore Z Y
    a.card=A.card ∧ b.card=B.card ∧ y.card=Y.card ∧ Disjoint a b ∧ Disjoint (a∪b) y ∧ a∪b∪y=univ ∧
    (∀ v∈a, ((afterStars G Z).neighborFinset v∩b).card≤r) ∧
    (∀ v∈b, ((afterStars G Z).neighborFinset v∩a).card≤r) ∧
    (∀ v : a, D≤((afterStars G Z).induce (a : Set ↥Zᶜ)).degree v+h+r) ∧
    (∀ v : b, D≤((afterStars G Z).induce (b : Set ↥Zᶜ)).degree v+h+r) := by
  classical
  dsimp only
  have aZ := az.mono_right (subset_union_left : Z⊆Z∪Y)
  have bZ := bz.mono_right (subset_union_left : Z⊆Z∪Y)
  have dif {W X : Finset V} (dis : Disjoint W X) (x : V) :
      G.neighborFinset x∩X⊆G.neighborFinset x\W := fun _ hz => mem_sdiff.mpr
        ⟨(mem_inter.mp hz).1,fun vw => Finset.disjoint_left.mp dis vw (mem_inter.mp hz).2⟩
  have inner (W : Finset V) (wz : Disjoint W Z) (bound : ∀ v∈W, (G.neighborFinset v\W).card≤r)
      (x : survivingShore Z W) :
      D≤((afterStars G Z).induce (survivingShore Z W : Set ↥Zᶜ)).degree x+h+r := by
    have eq : ((afterStars G Z).induce (survivingShore Z W : Set ↥Zᶜ)).degree x=
        ((afterStars G Z).neighborFinset x.val∩survivingShore Z W).card := by
      rw [degreeInto_induce];unfold degreeInto;congr 1;ext w;simp [and_comm]
    have count := card_sdiff_add_card_inter (G.neighborFinset x.val.val) W
    rw [G.card_neighborFinset_eq_degree] at count
    have := bound _ (mem_surviving.mp x.property)
    have := low x.val.val (mem_compl.mp x.val.property)
    rw [eq,surviving_neighbors _ _ wz];omega
  refine ⟨surviving_card Z A aZ,surviving_card Z B bZ,surviving_card Z Y zy.symm,
    Finset.disjoint_left.mpr (fun _ ha hb => Finset.disjoint_left.mp ab (mem_surviving.mp ha) (mem_surviving.mp hb)),
    Finset.disjoint_left.mpr (fun v hab hy => ?_),?_,fun v hv => ?_,fun v hv => ?_,
    inner A aZ left,inner B bZ right⟩
  · rcases mem_union.mp hab with ha|hb
    · exact Finset.disjoint_left.mp az (mem_surviving.mp ha) (mem_union_right _ (mem_surviving.mp hy))
    · exact Finset.disjoint_left.mp bz (mem_surviving.mp hb) (mem_union_right _ (mem_surviving.mp hy))
  · apply eq_univ_of_forall
    intro w
    have all' := (cover ▸ mem_univ w.val : w.val∈A∪B∪(Z∪Y))
    rcases mem_union.mp all' with hw|hw
    · exact mem_union_left _ ((mem_union.mp hw).elim (fun ha => mem_union_left _ (mem_surviving.mpr ha))
        (fun hb => mem_union_right _ (mem_surviving.mpr hb)))
    · exact mem_union_right _ (mem_surviving.mpr ((mem_union.mp hw).resolve_left (mem_compl.mp w.property)))
  · rw [surviving_neighbors _ _ bZ]
    exact (card_le_card (dif ab _)).trans (left _ (mem_surviving.mp hv))
  · rw [surviving_neighbors _ _ aZ]
    exact (card_le_card (dif ab.symm _)).trans (right _ (mem_surviving.mp hv))
end Conformability.CrossingSelection
