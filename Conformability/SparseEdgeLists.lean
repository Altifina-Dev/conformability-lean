import Conformability.PermutationConflicts
import Conformability.SparseConflictBound
import Conformability.RepairEdgeConflicts
import Mathlib.Data.ZMod.Basic

/-! Sparse forbidden lists on edges, Lemma 3.4. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V]

private theorem same_filtered_card {A : Type*} [Fintype A] (p : A → Prop) (a b : DecidablePred p) :
    (@Finset.filter A p a univ).card = (@Finset.filter A p b univ).card := by
  rw [Subsingleton.elim a b]

private theorem cyclic_edge_coloring (G : SimpleGraph V) [Nonempty V] (r : ℕ) (order : Fintype.card V ≤ r) :
    ∃ (col : G.lineGraph.Coloring (Fin r)) (main : Finset (Fin r)), main.card ≤ Fintype.card V ∧
      ∀ e, col e ∈ main := by
  classical
  let n := Fintype.card V
  let _ : NeZero n := ⟨Fintype.card_ne_zero⟩
  let z : V ≃ ZMod n := Fintype.equivOfCardEq (by simp [n])
  let embed : ZMod n ↪ Fin r := (Fintype.equivFin (ZMod n)).toEmbedding.trans
    (Fin.castLEEmb (by simpa only [ZMod.card] using order))
  let point : Sym2 V → ZMod n := Sym2.lift ⟨fun a b => z a + z b,fun a b => add_comm _ _⟩
  let col : G.lineGraph.Coloring (Fin r) := Coloring.mk (fun e => embed (point e.val)) (by
    intro e f adj eq
    obtain ⟨ne,x,hx,hy⟩ := lineGraph_adj_iff_exists.mp adj
    obtain ⟨y,ey⟩ := Sym2.mem_iff_exists.mp hx
    obtain ⟨w,fw⟩ := Sym2.mem_iff_exists.mp hy
    have same := embed.injective eq
    rw [ey,fw] at same
    have yw : y = w := z.injective (add_left_cancel (show z x+z y = z x+z w from same))
    exact ne (Subtype.ext (ey.trans (yw ▸ fw.symm))))
  refine ⟨col,univ.map embed,?_,fun e => mem_map.mpr ⟨point e.val,mem_univ _,rfl⟩⟩
  simp [n]

/-- Lemma 3.4. Every edge receives an allowed color and incident edges receive
distinct colors, with the original numerical threshold. -/
theorem sparse_edge_list_coloring (G : SimpleGraph V) (γ : ℝ) (r : ℕ)
    (bad : G.edgeSet → Finset (Fin r)) (gpos : 0 < γ) (gsmall : γ < 1)
    (large : 16/γ^2 ≤ r) (order : (Fintype.card V:ℝ) ≤ (1-γ)*r)
    (bound : ∀ e, ((bad e).card:ℝ) ≤ γ*r/100) :
    ∃ f : G.lineGraph.Coloring (Fin r), ∀ e, f e ∉ bad e := by
  classical
  obtain ⟨B,t,hB,tr,tail,room⟩ := sparse_conflict_constants γ r (Fintype.card V) gpos gsmall large order
  have : NeZero r := ⟨by omega⟩
  rcases isEmpty_or_nonempty V with empty | nonempty
  · have no : IsEmpty G.edgeSet := ⟨fun e => by
      obtain ⟨⟨x,_⟩,_⟩ := Sym2.mk_surjective e.val
      exact isEmptyElim x⟩
    exact ⟨Coloring.mk (fun e => isEmptyElim e) (fun {e _} => isEmptyElim e),fun e => isEmptyElim e⟩
  obtain ⟨col,main,small,uses⟩ := cyclic_edge_coloring G r (by omega)
  let lookup (u : V) (c : Fin r) := ∃ e : G.edgeSet, u ∈ e.val ∧ col e = c
  let banned (u : V) (c : Fin r) := if h : lookup u c then bad h.choose else ∅
  have atEdge (u : V) (e : G.edgeSet) (hu : u ∈ e.val) : banned u (col e) = bad e := by
    have h : lookup u (col e) := ⟨e,hu,rfl⟩
    have same : h.choose = e := by
      by_contra diff
      exact col.valid (lineGraph_adj_iff_exists.mpr ⟨diff,u,h.choose_spec.1,hu⟩) h.choose_spec.2
    simp [banned,h,same]
  obtain ⟨σ,few⟩ := permutation_few_conflicts banned B t (by
    intro u c
    unfold banned
    split
    · exact hB _ (bound _)
    · simp) (by simpa using tr) tail
  let temp : G.lineGraph.Coloring (Fin r) := Coloring.mk (fun e => σ (col e))
    (fun {e f} adj eq => col.valid adj (σ.injective eq))
  have localBound (u : V) :
      (univ.filter (fun e : G.edgeSet => u ∈ e.val ∧ temp e ∈ bad e)).card < t := by
    have count : (univ.filter (fun a : Fin r => σ a ∈ banned u a)).card < t :=
      lt_of_eq_of_lt (same_filtered_card _ _ _) (few u)
    apply lt_of_le_of_lt ?_ count
    apply card_le_card_of_injOn col
    · intro e he
      have ends := (mem_filter.mp he).2
      exact mem_filter.mpr ⟨mem_univ _,(atEdge u e ends.1).symm ▸ ends.2⟩
    · intro e he f hf eq
      by_contra diff
      exact col.valid (lineGraph_adj_iff_exists.mpr ⟨diff,u,(mem_filter.mp he).2.1,(mem_filter.mp hf).2.1⟩) eq
  obtain ⟨repaired,allowed,_⟩ := repair_edge_conflicts G temp (main.map σ.toEmbedding)
    (fun e => mem_map.mpr ⟨col e,uses e,rfl⟩) bad B t (fun e => hB _ (bound e)) (by
      intro u
      exact lt_of_eq_of_lt (same_filtered_card _ _ _) (localBound u))
    (by rw [card_map,Fintype.card_fin]; omega)
  exact ⟨repaired,allowed⟩

end Conformability
