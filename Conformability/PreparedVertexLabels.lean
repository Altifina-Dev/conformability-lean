import Conformability.PhysicalSignedPreparation
import Conformability.SignedShoreLabels

/-! Ordinary vertex-label assignments for the complete signed preparation with no exceptional vertices. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev shoreInclusion (D : ℕ) (S : Finset V) : S ↪ Vertex G D :=
  (Function.Embedding.subtype (fun v => v ∈ S)).trans Function.Embedding.inl

private theorem internal_degree_bound (A : Finset V) (D t : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (small : ∀ v, D-(crossNeighbors G A v).card ≤ t) (u : A) :
    (G.induce (A : Set V)).degree u ≤ t := by
  have eq : ((G.induce (A : Set V)).neighborFinset u).map
      (Function.Embedding.subtype (fun v => v ∈ A)) = G.neighborFinset u.val ∩ A := by
    ext x
    simp
  have cross : crossNeighbors G A u.val = G.neighborFinset u.val \ A := by
    ext x
    simp [crossNeighbors,u.property]
  have induced := congrArg Finset.card eq
  rw [card_map,card_neighborFinset_eq_degree] at induced
  have split := card_inter_add_card_sdiff (G.neighborFinset u.val) A
  rw [G.card_neighborFinset_eq_degree,← cross] at split
  have := small u.val
  have := cap u.val
  omega

private theorem assign_part (A S : Finset V) (D t k r e : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (small : ∀ v, D-(crossNeighbors G A v).card ≤ t)
    (inside : ∀ v : S, (G.induce (S : Set V)).degree v ≤ t)
    (F : Finset (Sym2 (Vertex G D))) (f : (part (graph G A ∅ D) F).lineGraph.Coloring (Fin r))
    (m : Fin r → ℤ) (positive : 0 < r) (nonneg : ∀ i, 0 ≤ m i)
    (total : (∑ i, m i) = S.card) (spread : ∀ i j, m i ≤ m j+2)
    (two : 2 ≤ k) (mean : S.card ≤ r*(k-2))
    (classes : ∀ i, r*(colorClass f i).card ≤ (part (graph G A ∅ D) F).edgeFinset.card+3*r)
    (edgeBudget : (graph G A ∅ D).edgeFinset.card + 3*r ≤ r*e)
    (room : t*k+2*e+2*t*k < S.card) :
    ∃ c : (G.induce (S : Set V)).Coloring (Fin r),
      (∀ i, ((univ.filter (fun v => c v = i)).card:ℤ) = m i) ∧
      ∀ v, c v ∈ missingColors _ f (shoreInclusion G D S v) := by
  let J := graph G A ∅ D
  let H := part J F
  have clr := label_signed_shore (G.induce (S : Set V)) H f (shoreInclusion G D S) m k t e t positive
    nonneg (by simpa using total) spread two (by simpa using mean) inside
  apply clr _ _ (by simpa using room)
  · intro v
    have low := ordinary_degree_le G A ∅ D cap (u := v.val) (notMem_empty _)
    have h := H.degree_le_of_le (v := Sum.inl v.val) (part_le J F)
    change H.degree (Sum.inl v.val) ≤ t
    exact h.trans ((by simpa using low : J.degree (.inl v.val) ≤
      D-(crossNeighbors G A v.val).card).trans (small v.val))
  · intro i
    have edgeSub : H.edgeFinset ⊆ J.edgeFinset := by
      intro e he
      exact J.mem_edgeFinset.mpr ((SimpleGraph.edgeSet_mono (part_le J F)) (H.mem_edgeFinset.mp he))
    exact (classes i).trans ((Nat.add_le_add_right (card_le_card edgeSub) _).trans edgeBudget)

/-- The prescribed-multiplicity proper vertex labelings on *both actual shores*. Each
ordinary vertex receives a color missing from all its already-colored incident edges
in its family. The two families are disjoint, so crossing vertex pairs differ. -/
theorem label_without_centers (A : Finset V) (D j t k e : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (small : ∀ v, D-(crossNeighbors G A v).card ≤ t) (p : Preparation G A ∅ D j 0)
    (one : 0 < j) (two : 0 < D+1-j) (mult : 2 ≤ k)
    (mean₁ : Aᶜ.card ≤ j*(k-2)) (mean₂ : A.card ≤ (D+1-j)*(k-2))
    (edges₁ : (graph G A ∅ D).edgeFinset.card+3*j ≤ j*e)
    (edges₂ : (graph G A ∅ D).edgeFinset.card+3*(D+1-j) ≤ (D+1-j)*e)
    (room₁ : t*k+2*e+2*t*k < Aᶜ.card) (room₂ : t*k+2*e+2*t*k < A.card) :
    let L := originals G D (A \ ∅)
    let R := originals G D (Aᶜ \ ∅)
    (∃ c : (G.induce (Aᶜ : Finset V)).Coloring (Fin j),
      (∀ i, ((univ.filter (fun v => c v = i)).card:ℤ) = -demand p.first.coloring L R i) ∧
      ∀ v, c v ∈ missingColors _ p.first.coloring (shoreInclusion G D Aᶜ v)) ∧
    (∃ c : (G.induce (A : Set V)).Coloring (Fin (D+1-j)),
      (∀ i, ((univ.filter (fun v => c v = i)).card:ℤ) = demand p.second.coloring L R i) ∧
      ∀ v, c v ∈ missingColors _ p.second.coloring (shoreInclusion G D A v)) := by
  intro L R
  have complement (v : V) : crossNeighbors G Aᶜ v = crossNeighbors G A v := by
    ext u
    simp [crossNeighbors]
    tauto
  constructor
  · apply assign_part G A Aᶜ D t k j e cap small
      (internal_degree_bound G Aᶜ D t cap (fun v => by rw [complement]; exact small v))
      p.edges p.first.coloring (fun i => -demand p.first.coloring L R i) one
      (fun i => neg_nonneg.mpr (p.firstSign i)) _ _ mult mean₁ p.first.classSize edges₁ room₁
    · rw [sum_neg_distrib,p.firstSum]
      simp
    · intro i h
      have v := abs_le.mp (p.first.spread i h)
      change -2 ≤ demand p.first.coloring L R i - demand p.first.coloring L R h ∧ _ at v
      omega
  · apply assign_part G A A D t k (D+1-j) e cap small (internal_degree_bound G A D t cap small)
      _ p.second.coloring (fun i => demand p.second.coloring L R i) two p.secondSign
      _ _ mult mean₂ p.second.classSize edges₂ room₂
    · simpa [L,R] using p.secondSum
    · intro i h
      have v := abs_le.mp (p.second.spread i h)
      change _ ∧ demand p.second.coloring L R i - demand p.second.coloring L R h ≤ 2 at v
      omega

end Conformability.BipartiteAuxiliary
