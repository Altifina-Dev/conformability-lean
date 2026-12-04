import Conformability.CappedListColoring
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-! Repairing conflicts of a temporary edge coloring, Lemma 3.4. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V C : Type*} [Fintype V] [Fintype C]

/-- A set of spare colors repairs the conflicting edges, preserving every
nonconflicting edge. The forbidden set may vary independently with the edge. -/
theorem repair_edge_conflicts [Nonempty C] (G : SimpleGraph V) (col : G.lineGraph.Coloring C)
    (main : Finset C) (uses : ∀ e, col e ∈ main) (bad : G.edgeSet → Finset C) (B t : ℕ)
    (bound : ∀ e, (bad e).card ≤ B)
    (few : ∀ v, (univ.filter (fun e : G.edgeSet => v ∈ e.val ∧ col e ∈ bad e)).card < t)
    (room : main.card+B+2*(t-1) < Fintype.card C) :
    ∃ f : G.lineGraph.Coloring C, (∀ e, f e ∉ bad e) ∧ (∀ e, col e ∉ bad e → f e = col e) := by
  classical
  let F := univ.filter (fun e : G.edgeSet => col e ∈ bad e)
  let H := G.lineGraph.comap (fun e : F => e.val)
  let row (e : F) := mainᶜ \ bad e.val
  have localBound (u : V) : (univ.filter (fun e : F => u ∈ e.val.val)).card < t := by
    apply lt_of_le_of_lt ?_ (few u)
    apply card_le_card_of_injOn Subtype.val
    · intro e he
      exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2,(mem_filter.mp e.property).2⟩
    · exact Subtype.val_injective.injOn
  have degree (e : F) : H.degree e ≤ 2*(t-1) := by
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective e.val.val
    let X := univ.filter (fun f : F => x ∈ f.val.val)
    let Y := univ.filter (fun f : F => y ∈ f.val.val)
    have covered : H.neighborFinset e ⊆ X ∪ Y := by
      intro f hf
      obtain ⟨_,v,ve,vf⟩ := lineGraph_adj_iff_exists.mp (show G.lineGraph.Adj e.val f.val from (H.mem_neighborFinset _ _).mp hf)
      rw [← eq] at ve
      rcases Sym2.mem_iff.mp ve with rfl | rfl
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,vf⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,vf⟩)
    have card := (card_le_card covered).trans (card_union_le X Y)
    rw [H.card_neighborFinset_eq_degree] at card
    have lx : X.card < t := localBound x
    have ly : Y.card < t := localBound y
    omega
  have space (e : F) : H.degree e+1 ≤ (row e).card := by
    have part := card_inter_add_card_sdiff mainᶜ (bad e.val)
    have small : (mainᶜ ∩ bad e.val).card ≤ (bad e.val).card := card_le_card inter_subset_right
    rw [card_compl] at part
    have := bound e.val
    have := degree e
    change _ ≤ (mainᶜ \ bad e.val).card
    omega
  obtain ⟨new,allowed,_⟩ := list_coloring_with_cap H row 1 (Fintype.card F) space (by simp)
  let paint (e : G.edgeSet) := if he : e ∈ F then new ⟨e,he⟩ else col e
  have kept (e : G.edgeSet) (h : e ∉ F) : paint e = col e := by simp [paint,h]
  have fixed (e : G.edgeSet) (h : e ∈ F) : paint e = new ⟨e,h⟩ := by simp [paint,h]
  have separate (e f : G.edgeSet) (he : e ∈ F) (hf : f ∉ F) : paint e ≠ paint f := by
    rw [kept _ hf,fixed _ he]
    exact fun eq => (mem_compl.mp (mem_sdiff.mp (allowed ⟨e,he⟩)).1) (eq.symm ▸ uses f)
  let outcome : G.lineGraph.Coloring C := Coloring.mk paint (by
    intro e f adj eq
    by_cases he : e ∈ F <;> by_cases hf : f ∈ F
    · exact new.valid (show H.Adj ⟨e,he⟩ ⟨f,hf⟩ from adj) (by rwa [fixed _ he,fixed _ hf] at eq)
    · exact separate _ _ he hf eq
    · exact separate _ _ hf he eq.symm
    · exact col.valid adj (by rwa [kept _ he,kept _ hf] at eq))
  refine ⟨outcome,fun e => ?_,fun e he => kept e (fun hit => he (mem_filter.mp hit).2)⟩
  change paint e ∉ _
  by_cases he : e ∈ F
  · rw [fixed _ he]
    exact (mem_sdiff.mp (allowed ⟨e,he⟩)).2
  · rw [kept _ he]
    exact fun h => he (mem_filter.mpr ⟨mem_univ _,h⟩)

end Conformability
