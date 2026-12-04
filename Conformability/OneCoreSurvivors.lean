import Conformability.NearbyWalkDensity
import Conformability.EvenCoreLowStars
import Conformability.Transport
import Conformability.CoreBoundaryMove

/-! The induced high-degree survivors in one-core Step 3 and their walk counts. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private common_shore_neighbors from Conformability.NearbyWalkDensity

noncomputable abbrev highCoreSet {X : Type*} [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : ℕ) :=
  (lowCoreVertices H D)ᶜ

theorem mem_highCoreSet {X : Type*} [Fintype X] (H : SimpleGraph X) [DecidableRel H.Adj] (D : ℕ) (x : X) :
    x ∈ highCoreSet H D ↔ D-H.degree x ≤ D.sqrt := by
  classical
  simp [highCoreSet,lowCoreVertices]

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def remainingCore (S : Finset V) (D : ℕ) := S.filter (fun v => D-degreeInto G S v ≤ D.sqrt)

omit [Fintype V] [DecidableEq V] in
def remainingCoreEquiv (S : Finset V) (D : ℕ) :
    ↥(remainingCore G S D) ≃ ↥(highCoreSet (G.induce (S : Set V)) D) where
  toFun := fun x => ⟨⟨x.val,(mem_filter.mp x.property).1⟩,(mem_highCoreSet _ _ _).mpr (by
    rw [degreeInto_induce]; exact (mem_filter.mp x.property).2)⟩
  invFun := fun x => ⟨x.val.val,mem_filter.mpr ⟨x.val.property,by
    rw [← degreeInto_induce G S x.val]
    exact (mem_highCoreSet _ _ _).mp x.property⟩⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

omit [Fintype V] in
/-- The high-degree remainder costs at most √Δ further vertices, and its
minimum degree is at least Δ−2√Δ. Both facts refer to the ambient finite set. -/
theorem remainingCore_bounds (S W : Finset V) (D : ℕ) (budget : deficiency (G.induce (S : Set V)) D ≤ D) :
    let R := remainingCore G S D
    (R \ W ∪ (W \ R)).card ≤ (S \ W ∪ (W \ S)).card + D.sqrt ∧
      ∀ x : R, D ≤ (G.induce (R : Set V)).degree x+2*D.sqrt := by
  classical
  let R := remainingCore G S D
  let U := lowCoreVertices (G.induce (S : Set V)) D
  have few : U.card ≤ D.sqrt := heavy_square_root_count (fun v : S => D-(G.induce (S : Set V)).degree v) D budget
  have sub : R ⊆ S := filter_subset _ _
  have eqv := Fintype.card_congr (remainingCoreEquiv G S D)
  have sizeS : Fintype.card ↥(S : Set V) = S.card := Fintype.card_coe S
  change Fintype.card ↥R = Fintype.card ↥(highCoreSet (G.induce (S : Set V)) D) at eqv
  simp only [Fintype.card_coe,highCoreSet,card_compl,sizeS] at eqv
  change R.card = S.card-U.card at eqv
  have ub := U.card_le_univ
  rw [sizeS] at ub
  have diff : (S \ R).card ≤ D.sqrt := by rw [card_sdiff_of_subset sub]; omega
  have inc : R \ W ∪ (W \ R) ⊆ (S \ W ∪ (W \ S)) ∪ (S \ R) := by
    intro x hx
    rcases mem_union.mp hx with a | a
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.mpr ⟨sub (mem_sdiff.mp a).1,(mem_sdiff.mp a).2⟩))
    · by_cases s : x ∈ S
      · exact mem_union_right _ (mem_sdiff.mpr ⟨s,(mem_sdiff.mp a).2⟩)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨(mem_sdiff.mp a).1,s⟩))
  refine ⟨(card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add_left diff _)),?_⟩
  intro x
  have lost : degreeInto G S x.val ≤ degreeInto G R x.val+(S \ R).card := by
    have cover : S.filter (G.Adj x.val) ⊆ R.filter (G.Adj x.val) ∪ (S \ R) := by
      intro y hy
      by_cases yes : y ∈ R
      · exact mem_union_left _ (mem_filter.mpr ⟨yes,(mem_filter.mp hy).2⟩)
      · exact mem_union_right _ (mem_sdiff.mpr ⟨(mem_filter.mp hy).1,yes⟩)
    exact (card_le_card cover).trans (card_union_le _ _)
  have original : D-degreeInto G S x.val ≤ D.sqrt := (mem_filter.mp x.property).2
  rw [degreeInto_induce]
  change D ≤ degreeInto G R x.val+2*D.sqrt
  omega

theorem remainingCore_walk_supply (S W : Finset V) (D ℓ : ℕ) (b α : ℝ)
    (len : 3 ≤ ℓ) (pos : 0 ≤ b) (small : α ≤ 1/6) (loss : α*(ℓ:ℝ)*2^ℓ ≤ b)
    (order : Fintype.card V ≤ 2*D) (change : ((S \ W ∪ (W \ S)).card:ℝ) + D.sqrt ≤ α*D)
    (room : 4*D.sqrt ≤ D) (budget : deficiency (G.induce (S : Set V)) D ≤ D)
    (walks : ∀ u v : W, b*(D:ℝ)^(ℓ-1) ≤ (((G.induce (W : Set V)).finsetWalkLength ℓ u v).card:ℝ)) :
    let H := G.induce (S : Set V)
    let U := lowCoreVertices H D
    (∀ x y : ↥(highCoreSet H D), (b/2^(ℓ+6))*(Fintype.card ↥(highCoreSet H D):ℝ)^(ℓ+1) ≤
      (((afterStars H U).finsetWalkLength (ℓ+2) x y).card:ℝ)) ∧
    (∀ x y : S, D-H.degree x ≤ D.sqrt → D-H.degree y ≤ D.sqrt →
      (b/32)*(D:ℝ)^(ℓ+1) ≤ ((H.finsetWalkLength (ℓ+2) x y).card:ℝ)) := by
  classical
  let H := G.induce (S : Set V)
  let U := lowCoreVertices H D
  let R := remainingCore G S D
  let e := remainingCoreEquiv G S D
  obtain ⟨diff,degrees⟩ := remainingCore_bounds G S W D budget
  have close : ((R \ W ∪ (W \ R)).card:ℝ) ≤ α*D := (show _ ≤ ((S \ W ∪ (W \ S)).card:ℝ)+D.sqrt by exact_mod_cast diff).trans change
  have lower (x : R) : D ≤ 2*(G.induce (R : Set V)).degree x := by
    have h : D ≤ (G.induce (R : Set V)).degree x+2*D.sqrt := degrees x
    omega
  have density := nearby_core_walk_density G W R D ℓ b α len pos small loss order close lower walks
  have card : R.card = Fintype.card ↥(highCoreSet H D) := (Fintype.card_coe _).symm.trans (Fintype.card_congr e)
  let j : (G.induce (R : Set V)).Copy (afterStars H U) := ⟨⟨e,fun ha => ha⟩,e.injective⟩
  constructor
  · intro x y
    obtain ⟨a,rfl⟩ := e.surjective x
    obtain ⟨z,rfl⟩ := e.surjective y
    rw [← card]
    exact (density a z).2.trans (by exact_mod_cast walk_count_copy_le j (ℓ+2) a z)
  · intro x y hx hy
    let a : R := ⟨x.val,mem_filter.mpr ⟨x.property,by rwa [← degreeInto_induce G S x]⟩⟩
    let z : R := ⟨y.val,mem_filter.mpr ⟨y.property,by rwa [← degreeInto_induce G S y]⟩⟩
    let j' : (G.induce (R : Set V)).Copy H := ⟨⟨fun v => (e v).val,fun h => h⟩,Subtype.val_injective.comp e.injective⟩
    exact (density a z).1.trans (by exact_mod_cast walk_count_copy_le j' (ℓ+2) a z)

end Conformability
