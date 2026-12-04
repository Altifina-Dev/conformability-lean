import Conformability.TerminalFreeClasses
import Conformability.OppositeShoreSingletons

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap

/-- Select a near-complete-to-source vertex from each of sufficiently
many free labels on the anticomplete shores. -/
theorem separator_free_shore_vertices {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} {Y F : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (room : D+1+deficiency G D≤Fintype.card V)
    (sub : F ⊆ Y) (few : F.card≤2) (supp : ∀ l, sz c l%2=0 → ∃ v∈F, c v≠l)
    (i : Fin (D+1)) (large : 5≤sz c i) (A B S : Finset V)
    (dis : Disjoint A B) (cover : A∪B=(cls c i∪S)ᶜ) (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    {x z : V} (xa : x∈A) (zb : z∈B) (sx : sz c (c x)=1) (sz' : sz c (c z)=1)
    (safe : ∀ v∈F∪S, c v≠c x ∧ c v≠c z) (g : ℕ) (gSize : S.card+2≤g) :
    ∃ H ⊆ A ∪ B, H.card=D-g ∧ ∀ v∈H, sz c i≤(classNeighbors c v i).card+1 := by
  classical
  let L : Finset (Fin (D+1)) := (insert i ((F∪S).image (fun v => c v)))ᶜ
  let H := (A∪B).filter (fun v => sz c i ≤ (classNeighbors c v i).card+1)
  have size := card_add_card_compl L
  have banned : Lᶜ.card≤g+1 := by
    have := card_insert_le i ((F∪S).image (fun v => c v))
    have := card_image_le (s:=F∪S) (f:=fun v => c v)
    have := card_union_le F S
    simp only [L,compl_compl];omega
  have xf : x∉F := fun h => (safe x (mem_union_left _ h)).1 rfl
  have zf : z∉F := fun h => (safe z (mem_union_left _ h)).2 rfl
  have supply : L ⊆ H.image (fun v => c v) := by
    intro l hl
    have out := mem_compl.mp hl
    have li : l≠i := fun e => out (mem_insert.mpr (Or.inl e))
    have no (v : V) (vl : c v=l) : v∉F∪S := fun hv => out
      (mem_insert_of_mem (mem_image.mpr ⟨v,hv,vl⟩))
    have ab : cls c l ⊆ A∪B := by
      intro v vc
      have cv := (mem_filter.mp vc).2
      rw [cover]
      exact mem_compl.mpr (fun h => (mem_union.mp h).elim
        (fun vi => li (cv.symm.trans (mem_filter.mp vi).2)) (fun vs => no v cv (mem_union_right _ vs)))
    have free : Disjoint (cls c l) F := Finset.disjoint_left.mpr
      fun v vc vf => no v (mem_filter.mp vc).2 (mem_union_left _ vf)
    have bound := (terminal_free_class_supply c hc sub supp i l large li (extremal_class_sizes Y c hc room l).1
      A B dis anti ab free xa zb xf zf sx sz').2
    obtain ⟨v,hv⟩ := card_pos.mp (show 0<((cls c l).filter (fun v => sz c i≤(classNeighbors c v i).card+1)).card by omega)
    obtain ⟨vc,good⟩ := mem_filter.mp hv
    exact mem_image.mpr ⟨v,mem_filter.mpr ⟨ab vc,good⟩,(mem_filter.mp vc).2⟩
  have enough := (card_le_card supply).trans card_image_le
  simp only [Fintype.card_fin] at size
  obtain ⟨U,us,eq⟩ := exists_subset_card_eq (show D-g≤H.card by omega)
  exact ⟨U,us.trans (filter_subset _ _),eq,fun v hv => (mem_filter.mp (us hv)).2⟩
end Conformability
