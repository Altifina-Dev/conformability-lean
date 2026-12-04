import Conformability.OriginalEndWeights
import Conformability.MaximumCutDeficits

/-! Initial edge set and its original-end count for the upper assignment in §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private def mark (A : Finset V) (D : ℕ) : Vertex G D → ℤ
  | .inl v => if v ∈ A then 1 else 0
  | .inr _ => 0

noncomputable def ownEdges (A : Finset V) (D : ℕ) : Finset (Sym2 (Vertex G D)) :=
  (graph G A ∅ D).edgeFinset.filter fun e => 0 < signedEdge (sign G A ∅ D) e

def zEdge (D : ℕ) (u : V) : Sym2 (Vertex G D) := s(Sum.inl u,Sum.inr (Sum.inl ()))

noncomputable def upperBase (A U : Finset V) (D : ℕ) : Finset (Sym2 (Vertex G D)) :=
  ownEdges G A D ∪ (U \ A).image (zEdge G D)

theorem upperBase_subset (A U : Finset V) (D : ℕ) :
    upperBase G A U D ⊆ (graph G A U D).edgeFinset := by
  intro e he
  rcases mem_union.mp he with h | h
  · have adj := (graph G A ∅ D).mem_edgeFinset.mp (mem_filter.mp h).1
    apply (graph G A U D).mem_edgeFinset.mpr
    obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
    rcases a with x | z | p <;> rcases b with y | w | q <;> try exact adj
    · change keep G A ∅ x y at adj
      change keep G A U x y
      simp only [keep,notMem_empty,false_or] at adj
      exact ⟨adj.1,Or.inr (Or.inr adj.2)⟩
    all_goals exact (notMem_empty _ adj).elim
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    apply (graph G A U D).mem_edgeFinset.mpr
    exact (mem_sdiff.mp hu).1

private theorem positive_weight (A : Finset V) (D : ℕ) (e : Sym2 (Vertex G D))
    (he : e ∈ (graph G A ∅ D).edgeFinset) :
    (if 0 < signedEdge (sign G A ∅ D) e then signedEdge (sign G A ∅ D) e else 0) =
      signedEdge (mark G A D) e := by
  obtain ⟨⟨a,b⟩,rfl⟩ := Sym2.mk_surjective e
  have adj := (graph G A ∅ D).mem_edgeFinset.mp he
  rcases a with x | z | p <;> rcases b with y | w | q
  · change keep G A ∅ x y at adj
    have same : x ∈ A ↔ y ∈ A := by simpa [keep] using adj.2
    by_cases h : x ∈ A
    · simp [signedEdge,mark,sign,h,same.mp h]
    · have hy : y ∉ A := fun hy => h (same.mpr hy)
      simp [signedEdge,mark,sign,h,hy]
  all_goals simp [signedEdge,mark,sign] <;> split <;> decide

private theorem own_ends (A : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D) :
    (∑ e ∈ ownEdges G A D, signedEdge (sign G A ∅ D) e) =
      ∑ u ∈ A, ((D-(crossNeighbors G A u).card:ℕ):ℤ) := by
  rw [ownEdges,sum_filter]
  rw [sum_congr rfl (fun e he => positive_weight G A D e he),sum_edge_weights,Fintype.sum_sum_type]
  have drop : (∑ v : Unit ⊕ Leaf G D, ((graph G A ∅ D).degree (.inr v):ℤ)*mark G A D (.inr v)) = 0 := by
    simp [mark]
  rw [drop,add_zero]
  have eq (v : V) : (remaining G A ∅).neighborFinset v = crossNeighbors G A v := by
    ext x
    simp only [mem_neighborFinset,crossNeighbors,mem_filter]
    change (G.Adj v x ∧ v ∉ (∅ : Finset V) ∧ x ∉ (∅ : Finset V) ∧ ¬(v ∈ A ↔ x ∈ A)) ↔ _
    simp
  have counts (v : V) : (graph G A ∅ D).degree (.inl v) = D-(crossNeighbors G A v).card := by
    have rem := (remaining G A ∅).card_neighborFinset_eq_degree v
    rw [eq] at rem
    have := ordinary_degree_add_remaining G A ∅ D cap v (notMem_empty _)
    omega
  simp only [mark,mul_ite,mul_one,mul_zero,counts]
  rw [← sum_filter]
  simp

/-- The initial assignment of the internal and private edges, with the opposite-family
choice for every `uz`, has original-end weight exactly the crossing-deficit total
on the first shore minus the number of exceptional vertices on the second shore. -/
theorem upperBase_weight (A U : Finset V) (D : ℕ) (cap : ∀ v, G.degree v ≤ D) :
    (∑ e ∈ upperBase G A U D, signedEdge (sign G A ∅ D) e) =
      (∑ u ∈ A, ((D-(crossNeighbors G A u).card:ℕ):ℤ)) - (U \ A).card := by
  have dis : Disjoint (ownEdges G A D) ((U \ A).image (zEdge G D)) := by
    apply Finset.disjoint_left.mpr
    intro e he hf
    obtain ⟨u,_,rfl⟩ := mem_image.mp hf
    exact notMem_empty u ((graph G A ∅ D).mem_edgeFinset.mp (mem_filter.mp he).1)
  have inject : Function.Injective (zEdge G D) := by
    intro x y he
    simpa [zEdge,Sym2.eq_iff] using he
  rw [upperBase,sum_union dis,own_ends G A D cap,sum_image (fun _ _ _ _ h => inject h)]
  have each (u : V) (hu : u ∈ U \ A) : signedEdge (sign G A ∅ D) (zEdge G D u) = -1 := by
    simp [signedEdge,sign,zEdge,(mem_sdiff.mp hu).2]
  rw [sum_congr rfl each]
  simp [sub_eq_add_neg]

end Conformability.BipartiteAuxiliary
