import Conformability.PlaceBoundaryGroups

/-! Encoding the high inner groups and the independent low pairs before assigning low labels. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {C V : Type*} [Fintype C]

noncomputable abbrev BoundaryPositions (I O P : Finset C) :=
  ↥I ⊕ ↥(I ∩ P) ⊕ (↥O × Bool) ⊕ (↥(P \ (I ∪ O)) × Bool)

def positionName {I O P : Finset C} : BoundaryPositions I O P → C × Bool
  | .inl i => (i.val,false)
  | .inr (.inl i) => (i.val,true)
  | .inr (.inr (.inl (i,d))) => (i.val,d)
  | .inr (.inr (.inr (i,d))) => (i.val,d)

noncomputable def pairPosition (I O P : Finset C) (i : P) (d : Bool) : BoundaryPositions I O P :=
  if h : i.val ∈ I then
    if d then .inr (.inl ⟨i.val,mem_inter.mpr ⟨h,i.property⟩⟩) else .inl ⟨i.val,h⟩
  else if g : i.val ∈ O then .inr (.inr (.inl (⟨i.val,g⟩,d)))
  else .inr (.inr (.inr (⟨i.val,mem_sdiff.mpr ⟨i.property,fun mem => (mem_union.mp mem).elim h g⟩⟩,d)))

noncomputable def highSingletons (I O P : Finset C) := univ.filter (fun i : ↥Pᶜ => i.val ∈ I ∪ O)

noncomputable def singletonPosition (I O P : Finset C) (i : highSingletons I O P) : BoundaryPositions I O P :=
  if h : i.val.val ∈ I then .inl ⟨i.val.val,h⟩
  else .inr (.inr (.inl (⟨i.val.val,(mem_union.mp (mem_filter.mp i.property).2).resolve_left h⟩,false)))

omit [Fintype C] in
theorem positionName_pair (I O P : Finset C) (i : P) (d : Bool) :
    positionName (pairPosition I O P i d) = (i.val,d) := by
  by_cases h : i.val ∈ I <;> by_cases g : i.val ∈ O <;> cases d <;> simp [pairPosition,positionName,h,g]

theorem positionName_single (I O P : Finset C) (i : highSingletons I O P) :
    positionName (singletonPosition I O P i) = (i.val.val,false) := by
  by_cases h : i.val.val ∈ I <;> simp [singletonPosition,positionName,h]

/-- Convert assigned high groups and a spare matching into a proper core
coloring with exactly the designated one- and two-vertex color classes. -/
theorem place_high_groups [Fintype V] [Nonempty V] (J : SimpleGraph V) (I O P : Finset C)
    (places : BoundaryPositions I O P ↪ V)
    (ok : ∀ i : P, ¬J.Adj (places (pairPosition I O P i false)) (places (pairPosition I O P i true)))
    (size : Fintype.card V = Fintype.card C+P.card) :
    ∃ c : J.Coloring C,
      (∀ i : P, ∀ d, c (places (pairPosition I O P i d)) = i.val) ∧
      (∀ i : highSingletons I O P, c (places (singletonPosition I O P i)) = i.val.val) ∧
      (∀ i : P, ∀ v, c v=i.val → ∃ d, v=places (pairPosition I O P i d)) ∧
      ∀ i, boundaryGroupSize (fun v => c v) i = if i ∈ P then 2 else 1 := by
  let e : ↥P × Bool ↪ V := ⟨fun p => places (pairPosition I O P p.1 p.2),by
    rintro ⟨i,b⟩ ⟨j,d⟩ h
    have same := congrArg positionName (places.injective h)
    rw [positionName_pair,positionName_pair] at same
    change (i.val,b)=(j.val,d) at same
    exact Prod.ext (Subtype.ext (congrArg Prod.fst same)) (congrArg (fun a : C × Bool => a.2) same)⟩
  let f : highSingletons I O P ↪ V := ⟨fun i => places (singletonPosition I O P i),by
    intro i j h
    have same := congrArg positionName (places.injective h)
    rw [positionName_single,positionName_single] at same
    exact Subtype.ext (Subtype.ext (congrArg Prod.fst same))⟩
  have dis (i : ↥P × Bool) (x : highSingletons I O P) : e i ≠ f x := by
    intro h
    have same := congrArg positionName (places.injective h)
    rw [positionName_pair,positionName_single] at same
    have eq : i.1.val=x.val.val := congrArg Prod.fst same
    exact (mem_compl.mp x.val.property) (eq ▸ i.1.property)
  obtain ⟨c,pairs,single,members,count⟩ := place_boundary_groups J P (highSingletons I O P) e f dis ok size
  exact ⟨c,pairs,single,fun i v h => (members i v h).elim (fun h => ⟨false,h⟩) (fun h => ⟨true,h⟩),count⟩

end Conformability
