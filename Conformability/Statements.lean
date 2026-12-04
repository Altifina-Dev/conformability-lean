import Conformability.Parity
import Mathlib.Combinatorics.SimpleGraph.LineGraph
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! The two publication targets of the 3 December manuscript. -/

namespace Conformability

open SimpleGraph

/-- Proper vertex and edge colorings from the same palette. -/
structure TotalColoring {V : Type*} (G : SimpleGraph V) (k : ℕ) where
  vertex : G.Coloring (Fin k)
  edge : G.lineGraph.Coloring (Fin k)
  compatible : ∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → vertex v ≠ edge e

def Conformable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin (D + 1)), oppositeParityCount (fun v => c v) ≤ deficiency G D

/-- `a` and `b` name the ends of the subdivided edge; `none` is the new vertex. -/
def subdividedClique {D : ℕ} (a b : Fin (D + 1)) : SimpleGraph (Option (Fin (D + 1))) where
  Adj
    | none, none => False
    | none, some x | some x, none => x = a ∨ x = b
    | some x, some y => x ≠ y ∧ ¬ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))
  symm := by
    constructor
    rintro (_|x) (_|y) <;> dsimp
    · exact id
    · exact id
    · exact id
    · rintro ⟨h, forbidden⟩
      exact ⟨Ne.symm h, fun h' => forbidden (by tauto)⟩
  loopless := ⟨by rintro (_|x) <;> simp⟩

/-- Occurrence as a subgraph allows the host to have further edges on the image. -/
def Occurs {V W : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ f : W ↪ V, ∀ ⦃u v⦄, H.Adj u v → G.Adj (f u) (f v)

/-- Restrict both colorings to an arbitrary subgraph. -/
theorem TotalColoring.of_occurs {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    {k : ℕ} (C : TotalColoring G k) (h : Occurs H G) : Nonempty (TotalColoring H k) := by
  obtain ⟨f, hf⟩ := h
  let j : H.Copy G := ⟨⟨f, fun hAdj => hf hAdj⟩, f.injective⟩
  refine ⟨⟨C.vertex.comap j.toHom, C.edge.comap j.toLineGraphEmbedding.toHom, ?_⟩⟩
  intro e v hv
  apply C.compatible
  exact Sym2.mem_map.mpr ⟨v, hv, rfl⟩

def Admissible {V : Type*} (G : SimpleGraph V) (D : ℕ) : Prop :=
  (∀ (m : ℕ) (H : SimpleGraph (Fin m)) [DecidableRel H.Adj],
    Occurs H G → H.maxDegree = D → Conformable H D) ∧
  (Even D → ∀ a b : Fin (D + 1), a ≠ b → ¬ Occurs (subdividedClique a b) G)

/-- Theorem 1.1. The doubled inequality includes exactly the requested odd-order endpoint. -/
def MainAt (n₀ : ℕ) : Prop :=
  ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n + 1 ≤ 2 * G.maxDegree →
    (Nonempty (TotalColoring G (G.maxDegree + 1)) ↔ Admissible G G.maxDegree)

/-- Corollary 1.2, with room for two colors above the maximum degree. -/
def TotalBoundAt (n₀ : ℕ) : Prop :=
  ∀ (n : ℕ), n₀ ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    n ≤ 2 * G.maxDegree + 1 → Nonempty (TotalColoring G (G.maxDegree + 2))

def LargeOrderConjecture : Prop := ∃ n₀, MainAt n₀

end Conformability
