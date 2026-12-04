import Conformability.BoundedClassSeparator
import Conformability.MarkedCrossingAllocation

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

set_option maxHeartbeats 800000 in
/-- Apply the bounded-class separator in the actual small-deficiency
graph. Each marked color can avoid its whole class, all forbidden vertices
outside that class, every high star, and all previous marked crossings. -/
theorem marked_crossings_of_separator (s₀ : ℕ) :
    ∃ ε : ℝ, 0<ε ∧ ∃ D₀ : ℕ, ∀ {V L : Type*} [Fintype V] [Fintype L]
      {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ} {Y : Finset V}
      (c : G.Coloring (Fin (D+1))), ExtremalSaturated Y c →
      D₀≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D →
      D+1+deficiency G D≤Fintype.card V → ((2*D-Fintype.card V:ℕ):ℝ)≤ε*D →
      ∀ (A B T U₀ : Finset V), Disjoint A B → Disjoint A T → Disjoint T B → A∪B∪T∪U₀=univ →
      ∀ (F : Family G A B D) (ℓ : ℕ),
      (∀ j e a, (F.path j).Uses e → (a.val ∈ e.val ↔ F.start j=a ∧ e=(F.path j).first)) →
      (∀ j e b, (F.path j).Uses e → (b.val ∈ e.val ↔ F.finish j=b ∧ e=(F.path j).last)) →
      (∀ t∈T, (univ.filter (fun j => (F.path j).Touches t)).card≤ℓ) →
      ∀ (label : L → Fin (D+1)) (extra : L → Finset V), Fintype.card L≤D →
      (∀ l, U₀.card+(extra l).card+3*Fintype.card L≤s₀) →
      (∀ l, (sz c (label l):ℝ)≤ε*D) →
      (∀ l, D+2*(sz c (label l)+s₀)<2*A.card ∧ D+2*(sz c (label l)+s₀)<2*B.card) →
      (∀ l, ∀ t∈T, sz c (label l)+s₀+ℓ < (G.neighborFinset t∩A).card ∧
        sz c (label l)+s₀+ℓ < (G.neighborFinset t∩B).card) →
      ∃ (p : L → MarkedCrossing G A B) (U : Finset (Fin D)),
        U.card+Fintype.card L=D ∧
        (∀ l, Disjoint (touchedVertices (p l).path) (cls c (label l)∪extra l∪U₀)) ∧
        (∀ l k, l≠k → Disjoint (touchedVertices (p l).path) (touchedVertices (p k).path)) ∧
        ∀ j∈U, ∀ l e, (F.path j).Uses e → ¬(p l).path.Uses e := by
  classical
  obtain ⟨ε,pos,D₀,separator⟩ := bounded_class_separator s₀
  refine ⟨ε,pos,D₀,?_⟩
  intro V L _ _ G _ D Y c hc big cap order room gamma A B T U₀ ab at' tb part F ℓ oldLeft oldRight
    load label extra nL sSize small shore centers
  apply reserve_marked_crossings _ D F nL
  intro l P pSize
  let I := cls c (label l)
  let X := U₀∪extra l∪P
  let S := X\I
  let W := I∪X
  have xSize : X.card≤s₀ := (card_union_le ..).trans ((Nat.add_le_add_right (card_union_le ..) _).trans (by have := sSize l;omega))
  have sS : S.card ≤ s₀ := (card_le_card sdiff_subset).trans xSize
  have wS : W.card≤I.card+s₀ := (card_union_le ..).trans (Nat.add_le_add_left xSize _)
  have wEq : I∪S=W := by ext v;simp [S,W]
  have dis : Disjoint I S := Finset.disjoint_left.mpr fun _ vi vs => (mem_sdiff.mp vs).2 vi
  have ub : U₀⊆W := fun _ h => mem_union_right _ (mem_union_left _ (mem_union_left _ h))
  have crosses : (∃ a∈A, ∃ b∈B, a∉W ∧ b∉W ∧ G.Adj a b) ∨ ∃ t∈T, t∉W := by
    by_cases ct : ∃ t∈T, t∉W
    · exact Or.inr ct
    have tw : T⊆W := fun t ht => by_contra (fun bad => ct ⟨t,ht,bad⟩)
    have cover : (A\W)∪(B\W)=(I∪S)ᶜ := by
      rw [wEq]
      ext v
      constructor
      · intro hv
        exact mem_compl.mpr ((mem_union.mp hv).elim (fun h => (mem_sdiff.mp h).2) (fun h => (mem_sdiff.mp h).2))
      · intro hv
        have vw := mem_compl.mp hv
        have inAll : v∈A∪B∪T∪U₀ := part ▸ mem_univ v
        have abv := (mem_union.mp ((mem_union.mp inAll).resolve_right (fun h => vw (ub h)))).resolve_right
          (fun h => vw (tw h))
        exact (mem_union.mp abv).elim (fun h => mem_union_left _ (mem_sdiff.mpr ⟨h,vw⟩))
          (fun h => mem_union_right _ (mem_sdiff.mpr ⟨h,vw⟩))
    obtain ⟨hA,hB⟩ := shore l
    change D+2*(I.card+s₀)<2*A.card at hA
    change D+2*(I.card+s₀)<2*B.card at hB
    have ca := card_le_card_sdiff_add_card (s:=A) (t:=W)
    have cb := card_le_card_sdiff_add_card (s:=B) (t:=W)
    obtain ⟨a,ha,b,hb,edge⟩ := separator c hc big cap order room gamma (label l) (small l)
      (A\W) (B\W) S sS dis (ab.mono sdiff_subset sdiff_subset) cover (by omega) (by omega)
    exact Or.inl ⟨a,(mem_sdiff.mp ha).1,b,(mem_sdiff.mp hb).1,(mem_sdiff.mp ha).2,(mem_sdiff.mp hb).2,edge⟩
  obtain ⟨p,clean,loss⟩ := one_marked_crossing at' ab tb F oldLeft oldRight load W
    (fun t ht => (Nat.add_le_add_right wS _).trans_lt (centers l t ht).1)
    (fun t ht => (Nat.add_le_add_right wS _).trans_lt (centers l t ht).2) crosses
  refine ⟨p,Finset.disjoint_left.mpr (fun v hv notFree => clean v (mem_filter.mp hv).2 ?_),
    (congrArg Finset.card (filter_congr_decidable _ _ _)).le.trans loss⟩
  change v∈I∪X
  change v∈(I∪extra l∪U₀)∪P at notFree
  dsimp [X]
  simp only [mem_union] at notFree ⊢
  tauto
end Conformability.CrossingSelection
