import Conformability.ReservedPairColor
import Conformability.CutAllocation

/-! The two reserved ordinary positions and their common physical color in §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The reserved positions carry one common vertex color. If the set is
nonempty the color has zero signed demand and misses each reserved vertex. -/
structure OrdinaryReserve (A U : Finset V) (D j p : ℕ) (prep : Preparation G A U D j p) where
  positions : Finset V
  color : Fin j ⊕ Fin (D+1-j)
  outside : Disjoint positions U
  leftSize : ((A \ U) ∩ positions).card=p
  rightSize : ((Aᶜ \ U) ∩ positions).card=p
  independent : ∀ x ∈ positions, ∀ y ∈ positions, ¬G.Adj x y
  away : ∀ u ∈ U, ∀ x ∈ positions, ¬G.Adj u x
  first : ∀ i, color=Sum.inl i → ∀ v ∈ positions,
    demand prep.first.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i=0 ∧
      i ∈ missingColors _ prep.first.coloring (Sum.inl v)
  second : ∀ i, color=Sum.inr i → ∀ v ∈ positions,
    demand prep.second.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i=0 ∧
      i ∈ missingColors _ prep.second.coloring (Sum.inl v)

theorem reserve_positions (A U : Finset V) (D j p t l : ℕ) (prep : Preparation G A U D j p)
    (cap : ∀ x, G.degree x ≤ D) (small : ∀ x ∉ U, D-(crossNeighbors G A x).card ≤ t)
    (pos : 0 < j) (one : p ≤ 1) (lo : l ≤ D+1)
    (budget : max (A \ U).card (Aᶜ \ U).card+4*(t+U.card) ≤ 2*(D+1-l))
    (reserved : p=1 → (j=l ∨ j=D+1-l) ∧ Even (((A \ U).card:ℤ)-(Aᶜ \ U).card) ∧
      (∀ u ∈ U, ∀ v ∉ U, ¬G.Adj u v) ∧ (∀ v ∉ U,G.degree v=D) ∧
      ∃ x ∈ A \ U, ∃ y ∈ Aᶜ \ U, ¬G.Adj x y) :
    Nonempty (OrdinaryReserve G A U D j p prep) := by
  by_cases zero : p=0
  · subst p
    exact ⟨⟨∅,Sum.inl ⟨0,pos⟩,by simp,by simp,by simp,by simp,by simp,by simp,by simp⟩⟩
  have hp : p=1 := by omega
  subst p
  obtain ⟨dir,ed,isolated,full,u,hu,v,hv,separate⟩ := reserved rfl
  have h₁ := mem_sdiff.mp hu
  have h₂ := mem_sdiff.mp hv
  have ne : u ≠ v := fun eq => (mem_compl.mp h₂.1) (eq ▸ h₁.1)
  let Z : Finset V := {u,v}
  have away : ∀ x ∈ Z,x ∉ U := by
    intro x h
    rcases (show x=u ∨ x=v by simpa [Z] using h) with rfl|rfl
    · exact h₁.2
    · exact h₂.2
  have first : ((A \ U) ∩ Z).card=1 := by
    have eq : (A \ U) ∩ Z={u} := by
      ext x
      simp only [mem_inter,mem_sdiff,Z,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · rfl
        · exact ((mem_compl.mp h₂.1) h.1).elim
      · rintro rfl
        exact ⟨h₁,Or.inl rfl⟩
    rw [eq,card_singleton]
  have second : ((Aᶜ \ U) ∩ Z).card=1 := by
    have eq : (Aᶜ \ U) ∩ Z={v} := by
      ext x
      simp only [mem_inter,mem_sdiff,Z,mem_insert,mem_singleton]
      constructor
      · rintro ⟨h,rfl|rfl⟩
        · exact ((mem_compl.mp h.1) h₁.1).elim
        · rfl
      · rintro rfl
        exact ⟨h₂,Or.inr rfl⟩
    rw [eq,card_singleton]
  have independent : ∀ x ∈ Z,∀ y ∈ Z,¬G.Adj x y := by
    intro x hx y hy
    simp only [Z,mem_insert,mem_singleton] at hx hy
    rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
    · exact G.loopless.irrefl _
    · exact separate
    · exact fun h => separate h.symm
    · exact G.loopless.irrefl _
  have large : (Aᶜ \ U).card+4*(t+U.card) ≤ 2*j ∨ (A \ U).card+4*(t+U.card) ≤ 2*(D+1-j) := by
    rcases dir with eq|eq <;> omega
  rcases reserved_pair_color G A U D j t prep u v h₁.2 h₂.2 cap small isolated full ed large with
    ⟨i,z,iu,iv⟩|⟨i,z,iu,iv⟩
  · refine ⟨⟨Z,Sum.inl i,Finset.disjoint_left.mpr away,first,second,independent,
      fun x hx y hy => isolated x hx y (away y hy),?_,by simp⟩⟩
    intro j h x hx
    obtain rfl := Sum.inl.inj h
    rcases (show x=u ∨ x=v by simpa [Z] using hx) with rfl|rfl
    · exact ⟨z,iu⟩
    · exact ⟨z,iv⟩
  · refine ⟨⟨Z,Sum.inr i,Finset.disjoint_left.mpr away,first,second,independent,
      fun x hx y hy => isolated x hx y (away y hy),by simp,?_⟩⟩
    intro j h x hx
    obtain rfl := Sum.inr.inj h
    rcases (show x=u ∨ x=v by simpa [Z] using hx) with rfl|rfl
    · exact ⟨z,iu⟩
    · exact ⟨z,iv⟩

end Conformability.BipartiteAuxiliary
