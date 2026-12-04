import Conformability.OneCoreSurvivors

/-! Walks in the graph left after the high-star preparation for a large boundary. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

noncomputable abbrev StarRemainder {Y : Type*} [Fintype Y] (A : Finset Y) := ↥Aᶜ

private theorem kept {Y : Type*} [Fintype Y] (A : Finset Y) (v : Y) : v ∈ Aᶜ ↔ v ∉ A := mem_compl

theorem marked_core_walk_density {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S W : Finset V) (A : Finset ↥(S : Set V)) (D ℓ t : ℕ) (b α : ℝ)
    (len : 3 ≤ ℓ) (pos : 0 ≤ b) (small : α ≤ 1/6) (loss : α*(ℓ:ℝ)*2^ℓ ≤ b)
    (order : Fintype.card V ≤ 2*D) (change : ((S \ W ∪ (W \ S)).card:ℝ)+A.card ≤ α*D)
    (room : 2*(t+A.card) ≤ D) (low : ∀ s ∉ A, D-(G.induce (S : Set V)).degree s ≤ t)
    (initial : ∀ u v : W, b*(D:ℝ)^(ℓ-1) ≤ (((G.induce (W : Set V)).finsetWalkLength ℓ u v).card:ℝ)) :
    ∀ x y : StarRemainder A, (b/2^(ℓ+6))*(Fintype.card (StarRemainder A):ℝ)^(ℓ+1) ≤
      (((afterStars (G.induce (S : Set V)) A).finsetWalkLength (ℓ+2) x y).card:ℝ) := by
  classical
  let Z := A.image Subtype.val
  let R := S \ Z
  have sizeZ : Z.card=A.card := card_image_of_injective _ Subtype.val_injective
  have member (s : ↥(S : Set V)) : s.val ∈ Z ↔ s ∈ A := by
    constructor
    · intro h; obtain ⟨a,ha,eq⟩ := mem_image.mp h
      exact (Subtype.ext eq : a=s) ▸ ha
    · exact fun h => mem_image.mpr ⟨s,h,rfl⟩
  have inc : R \ W ∪ (W \ R) ⊆ (S \ W ∪ (W \ S)) ∪ Z := by
    intro x h
    rcases mem_union.mp h with l | r
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp l).1).1,(mem_sdiff.mp l).2⟩))
    · by_cases s : x ∈ S
      · by_contra absent
        have nz : x ∉ Z := fun hz => absent (mem_union_right _ hz)
        exact (mem_sdiff.mp r).2 (mem_sdiff.mpr ⟨s,nz⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp r).1,s⟩))
  have close : ((R \ W ∪ (W \ R)).card:ℝ) ≤ α*D := by
    have bd := (card_le_card inc).trans (card_union_le _ _)
    rw [sizeZ] at bd
    exact (show _ ≤ ((S \ W ∪ (W \ S)).card:ℝ)+A.card by exact_mod_cast bd).trans change
  let e : ↥R ≃ StarRemainder A := {
    toFun := fun x => ⟨⟨x.val,(mem_sdiff.mp x.property).1⟩,(kept A _).mpr (fun h => (mem_sdiff.mp x.property).2 ((member _).mpr h))⟩
    invFun := fun x => ⟨x.val.val,mem_sdiff.mpr ⟨x.val.property,fun h => ((kept A _).mp x.property) ((member _).mp h)⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have deg (x : R) : D ≤ 2*(G.induce (R : Set V)).degree x := by
    let s := (e x).val
    have l := low s ((kept A _).mp (e x).property)
    rw [degreeInto_induce] at l ⊢
    change D-degreeInto G S x.val ≤ t at l
    have cover : S.filter (G.Adj x.val) ⊆ R.filter (G.Adj x.val) ∪ Z := by
      intro y hy
      by_cases marked : y ∈ Z
      · exact mem_union_right _ marked
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hy).1,marked⟩,(mem_filter.mp hy).2⟩)
    have bound := (card_le_card cover).trans (card_union_le _ _)
    change degreeInto G S x.val ≤ degreeInto G R x.val+Z.card at bound
    omega
  let j : (G.induce (R : Set V)).Copy (afterStars (G.induce (S : Set V)) A) := ⟨⟨e,fun h => h⟩,e.injective⟩
  have card : R.card=Fintype.card (StarRemainder A) := (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
  intro x y
  obtain ⟨u,rfl⟩ := e.surjective x
  obtain ⟨v,rfl⟩ := e.surjective y
  rw [← card]
  exact (nearby_core_walk_density G W R D ℓ b α len pos small loss order close deg initial u v).2.trans
    (by exact_mod_cast walk_count_copy_le j (ℓ+2) u v)

end Conformability
