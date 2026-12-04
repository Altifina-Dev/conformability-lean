import Conformability.RigidDemandParity

/-! Selecting one physical edge color absent at both ends of a reserved independent pair. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]

/-- A nonnegative signed demand can be used without converting the input
hypotheses or their sums to truncated natural differences. -/
theorem signed_common_zero {r : ℕ} (f : H.lineGraph.Coloring (Fin r)) (m : Fin r → ℤ)
    (nonneg : ∀ i, 0 ≤ m i) (even : ∀ i, Even (m i)) (spread : ∀ i j, m i ≤ m j+2)
    (u v : V) (budget : (∑ i,m i)+2*(H.degree u+H.degree v:ℕ) < 2*(r:ℤ)) :
    ∃ i, m i=0 ∧ i ∈ missingColors H f u ∧ i ∈ missingColors H f v := by
  let t (i : Fin r) := (m i).toNat
  have eq (i : Fin r) : (t i:ℤ)=m i := Int.toNat_of_nonneg (nonneg i)
  have sum : ((∑ i,t i):ℤ)=∑ i,m i := by simp only [eq]
  have en (i : Fin r) : Even (t i) := by
    obtain ⟨z,hz⟩ := even i
    have := eq i
    exact ⟨t i/2,by omega⟩
  have sp (i j : Fin r) : t i ≤ t j+2 := by have := eq i; have := eq j; have := spread i j; omega
  have cap : (∑ i,t i)+2*(H.degree u+H.degree v) < 2*r := by
    exact_mod_cast (show ((∑ i,t i):ℤ)+2*(H.degree u+H.degree v:ℕ)<2*(r:ℤ) by rwa [sum])
  obtain ⟨i,hi,hu,hv⟩ := common_zero_color H f t en sp (by omega) u v cap
  exact ⟨i,by have := eq i; omega,hu,hv⟩

end Conformability.SignedRequests

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem reserved_pair_color (A U : Finset V) (D j t : ℕ) (p : Preparation G A U D j 1)
    (u v : V) (hu : u ∉ U) (hv : v ∉ U) (cap : ∀ x, G.degree x ≤ D)
    (small : ∀ x ∉ U, D-(crossNeighbors G A x).card ≤ t)
    (isolated : ∀ x ∈ U, ∀ y ∉ U, ¬G.Adj x y) (full : ∀ x ∉ U, G.degree x=D)
    (diff : Even (((A \ U).card:ℤ)-(Aᶜ \ U).card))
    (large : (Aᶜ \ U).card+4*(t+U.card) ≤ 2*j ∨ (A \ U).card+4*(t+U.card) ≤ 2*(D+1-j)) :
    let S := originals G D (A \ U)
    let T := originals G D (Aᶜ \ U)
    let f := p.first.coloring
    let g := p.second.coloring
    (∃ i, demand f S T i=0 ∧ i ∈ missingColors _ f (Sum.inl u) ∧ i ∈ missingColors _ f (Sum.inl v)) ∨
    (∃ i, demand g S T i=0 ∧ i ∈ missingColors _ g (Sum.inl u) ∧ i ∈ missingColors _ g (Sum.inl v)) := by
  intro S T f g
  let J := graph G A U D
  have degree (F : Finset (Sym2 (Vertex G D))) (x : V) (hx : x ∉ U) :
      (part J F).degree (Sum.inl x) ≤ t+U.card := by
    have z := ordinary_degree_le G A U D cap hx
    have d := (part J F).degree_le_of_le (v := Sum.inl x) (part_le J F)
    change J.degree (Sum.inl x) ≤ D-(crossNeighbors G A x).card+U.card at z
    have := small x hx
    omega
  rcases large with fst|snd
  · apply Or.inl
    let F := p.edges
    let H := part J F
    let m (i) := -demand f S T i
    have eq : ∑ i,m i=((Aᶜ \ U).card:ℤ)-1 := by
      dsimp only [m]
      rw [sum_neg_distrib,p.firstSum,neg_neg,Nat.cast_one]
    have even (i) : Even (m i) := (rigid_part_demand_even G A U D j F f i isolated full diff).neg
    have spread (i h) : m i ≤ m h+2 := by
      have hh := (abs_le.mp (p.first.spread h i)).2
      change demand f S T h-demand f S T i ≤ 2 at hh
      dsimp [m]
      omega
    obtain ⟨i,zero,h₁,h₂⟩ := signed_common_zero H f m (fun i => neg_nonneg.mpr (p.firstSign i))
      even spread (.inl u) (.inl v) (by
        rw [eq]
        have := degree F u hu
        have := degree F v hv
        change _+2*((((part J F).degree (.inl u)+(part J F).degree (.inl v):ℕ)):ℤ)<_
        omega)
    exact ⟨i,neg_eq_zero.mp zero,h₁,h₂⟩
  · apply Or.inr
    let F := J.edgeFinset \ p.edges
    let H := part J F
    have even (i) := rigid_part_demand_even G A U D (D+1-j) F g i isolated full diff
    have spread (i h) : demand g S T i ≤ demand g S T h+2 := by
      have hh := (abs_le.mp (p.second.spread i h)).2
      change demand g S T i-demand g S T h ≤ 2 at hh
      omega
    exact signed_common_zero H g (demand g S T) p.secondSign even spread (.inl u) (.inl v) (by
      rw [p.secondSum]
      have := degree F u hu
      have := degree F v hv
      change _+2*((((part J F).degree (.inl u)+(part J F).degree (.inl v):ℕ)):ℤ)<_
      omega)

end Conformability.BipartiteAuxiliary
