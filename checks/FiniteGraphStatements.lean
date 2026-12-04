import Conformability.Publication
import Conformability.Components

/-! Relabeling checks for the publication theorems. Both the host and every
candidate noninduced subgraph may use arbitrary finite vertex types. -/

open SimpleGraph Conformability
open scoped Classical

universe u v

namespace Conformability.FiniteGraphChecks

/-- Quantify over all labelled finite obstruction graphs in an independently
chosen universe. The embedding only has to preserve the edges of H. -/
def AllCopies {V : Type u} (G : SimpleGraph V) (D : ℕ) : Prop :=
  (∀ (W : Type v) [Fintype W] (H : SimpleGraph W) [DecidableRel H.Adj],
    Occurs H G → H.maxDegree=D → Conformable H D) ∧
  (Even D → ∀ a b : Fin (D+1), a≠b → ¬Occurs (subdividedClique a b) G)

private theorem trans_occurs {X Y Z : Type*} {F : SimpleGraph X} {G : SimpleGraph Y} {H : SimpleGraph Z}
    (fg : Occurs F G) (gh : Occurs G H) : Occurs F H := by
  obtain ⟨i,hi⟩ := fg; obtain ⟨j,hj⟩ := gh
  exact ⟨i.trans j,fun {_ _} h => hj (hi h)⟩

private theorem restrict_admissible {X Y : Type*} {H : SimpleGraph X} {G : SimpleGraph Y} {D : ℕ}
    (hg : Occurs H G) (valid : Admissible G D) : Admissible H D :=
  ⟨fun m K _ sub deg => valid.1 m K (trans_occurs sub hg) deg,
    fun even a b diff sub => valid.2 even a b diff (trans_occurs sub hg)⟩

theorem all_copies_iff {V : Type u} (G : SimpleGraph V) (D : ℕ) :
    Admissible G D ↔ AllCopies.{u,v} G D := by
  classical
  constructor
  · intro h
    exact ⟨fun W _ H _ sub deg => h.conformable_of_occurs sub deg,h.2⟩
  rintro ⟨first,second⟩
  refine ⟨?_,second⟩
  intro m H _ sub degree
  let e : (Fin m) ≃ ULift.{v} (Fin m) := Equiv.ulift.symm
  let K := H.comap e.symm
  let iso : H ≃g K := ⟨e,by simp [K]⟩
  have down : Occurs K H := ⟨e.symm.toEmbedding,fun {_ _} h => iso.symm.map_rel_iff.mpr h⟩
  exact conformable_of_iso iso (first _ K (trans_occurs down sub) (iso.maxDegree_eq.symm.trans degree))

theorem main_on_arbitrary_vertices {n₀ : ℕ} (main : MainAt n₀) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (large : n₀≤Fintype.card V) (range : Fintype.card V+1≤2*G.maxDegree) :
    Nonempty (TotalColoring G (G.maxDegree+1)) ↔ AllCopies.{u,v} G G.maxDegree := by
  classical
  let e := Fintype.equivFin V
  let K := G.comap e.symm
  let iso : G ≃g K := ⟨e,by simp [K]⟩
  have up : Occurs G K := ⟨e.toEmbedding,fun {_ _} h => iso.map_rel_iff.mpr h⟩
  have down : Occurs K G := ⟨e.symm.toEmbedding,fun {_ _} h => iso.symm.map_rel_iff.mpr h⟩
  have degrees : K.maxDegree=G.maxDegree := iso.maxDegree_eq.symm
  have result := main _ large K (by rwa [degrees])
  rw [degrees] at result
  rw [←all_copies_iff]
  constructor
  · rintro ⟨c⟩
    exact restrict_admissible up (result.mp (c.of_occurs down))
  · intro h
    obtain ⟨c⟩ := result.mpr (restrict_admissible down h)
    exact c.of_occurs up

theorem bound_on_arbitrary_vertices {n₀ : ℕ} (bound : TotalBoundAt n₀) {V : Type u} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (large : n₀≤Fintype.card V) (range : Fintype.card V≤2*G.maxDegree+1) :
    Nonempty (TotalColoring G (G.maxDegree+2)) := by
  classical
  let e := Fintype.equivFin V
  let K := G.comap e.symm
  let iso : G ≃g K := ⟨e,by simp [K]⟩
  have degrees : K.maxDegree=G.maxDegree := iso.maxDegree_eq.symm
  obtain ⟨c⟩ := bound _ large K (by rwa [degrees])
  rw [degrees] at c
  exact c.of_occurs ⟨e.toEmbedding,fun {_ _} h => iso.map_rel_iff.mpr h⟩

/-- The threshold is chosen once, before either the host or its obstruction
graphs. Both conclusions keep the threshold of the frozen input. -/
theorem same_threshold_on_arbitrary_vertices (both : ∃ n₀, MainAt n₀ ∧ TotalBoundAt n₀) :
    ∃ n₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], n₀≤Fintype.card V →
      (Fintype.card V+1≤2*G.maxDegree →
        (Nonempty (TotalColoring G (G.maxDegree+1)) ↔ AllCopies.{u,v} G G.maxDegree)) ∧
      (Fintype.card V≤2*G.maxDegree+1 → Nonempty (TotalColoring G (G.maxDegree+2))) := by
  obtain ⟨n₀,main,bound⟩ := both
  refine ⟨n₀,?_⟩
  intro V _ G _ large
  exact ⟨main_on_arbitrary_vertices main G large,bound_on_arbitrary_vertices bound G large⟩

/-- Theorem 1.1 on any finite vertex type, including every obstruction
whose independently chosen finite vertex type belongs to universe v. -/
theorem theorem_1_1_on_finite_graphs :
    ∃ n₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      n₀≤Fintype.card V → Fintype.card V+1≤2*G.maxDegree →
        (Nonempty (TotalColoring G (G.maxDegree+1)) ↔ AllCopies.{u,v} G G.maxDegree) := by
  obtain ⟨n₀,main⟩ := theorem_1_1
  refine ⟨n₀,?_⟩
  intro V _ G _ large range
  exact main_on_arbitrary_vertices main G large range

/-- Corollary 1.2 keeps one common threshold for the characterization and
the two-extra-colors bound, with arbitrary finite vertex labels. -/
theorem corollary_1_2_on_finite_graphs :
    ∃ n₀, ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], n₀≤Fintype.card V →
      (Fintype.card V+1≤2*G.maxDegree →
        (Nonempty (TotalColoring G (G.maxDegree+1)) ↔ AllCopies.{u,v} G G.maxDegree)) ∧
      (Fintype.card V≤2*G.maxDegree+1 → Nonempty (TotalColoring G (G.maxDegree+2))) :=
  same_threshold_on_arbitrary_vertices corollary_1_2

#print axioms theorem_1_1_on_finite_graphs
#print axioms corollary_1_2_on_finite_graphs
#print axioms all_copies_iff
#print axioms main_on_arbitrary_vertices
#print axioms bound_on_arbitrary_vertices
#print axioms same_threshold_on_arbitrary_vertices

end Conformability.FiniteGraphChecks
