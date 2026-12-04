import Conformability.PreparedSignedDemands
import Conformability.AllocationWithoutCenters

/-! Balanced proper colorings with prescribed demand signs on the actual augmented graph of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests
open scoped Classical

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev originals (D : ℕ) (S : Finset V) : Finset (Vertex G D) := S.map Function.Embedding.inl

/-- All Step 4 conclusions for a single physical assignment and the same two proper
colorings. The ordinary shores are viewed as vertices of the augmented graph. -/
structure Preparation (A U : Finset V) (D k κ : ℕ) where
  edges : Finset (Sym2 (Vertex G D))
  subset : edges ⊆ (graph G A U D).edgeFinset
  quota : ∀ u ∈ exceptional G U D, ((graph G A U D).incidenceFinset u ∩ edges).card = k
  first : Balanced (part (graph G A U D) edges) k
    (originals G D (A \ U)) (originals G D (Aᶜ \ U))
  second : Balanced (part (graph G A U D) ((graph G A U D).edgeFinset \ edges)) (D+1-k)
    (originals G D (A \ U)) (originals G D (Aᶜ \ U))
  firstSum : (∑ i, demand first.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i) =
    -(((Aᶜ \ U).card:ℤ)-κ)
  secondSum : (∑ i, demand second.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i) =
    ((A \ U).card:ℤ)-κ
  firstSign : ∀ i, demand first.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i ≤ 0
  secondSign : ∀ i, 0 ≤ demand second.coloring (originals G D (A \ U)) (originals G D (Aᶜ \ U)) i

/-- A physical signed allocation yields both proper balanced colorings from the crossing
deficit bound at ordinary vertices and the numerical shore and palette capacities. -/
theorem prepare_physical (A U : Finset V) (D k κ t : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (small : ∀ u ∉ U, D-(crossNeighbors G A u).card ≤ t) (positive : 0 < t+U.card)
    (few₁ : U.card+(t+U.card) ≤ k) (few₂ : U.card+(t+U.card) ≤ D+1-k)
    (small₁ : t+U.card < k) (small₂ : t+U.card < D+1-k)
    (largeA : D+1-k+κ < (A \ U).card) (largeB : k+κ < (Aᶜ \ U).card)
    (F : Finset (Sym2 (Vertex G D))) (sub : F ⊆ (graph G A U D).edgeFinset)
    (quota : ∀ u ∈ exceptional G U D, ((graph G A U D).incidenceFinset u ∩ F).card = k)
    (target : (∑ e ∈ F, signedEdge (sign G A U D) e) =
      (Aᶜ \ U).card-(κ:ℤ)+k*(((A \ U).card:ℤ)-(Aᶜ \ U).card)) :
    Nonempty (Preparation G A U D k κ) := by
  let L := originals G D (A \ U)
  let R := originals G D (Aᶜ \ U)
  have dis : Disjoint L R := by
    apply Finset.disjoint_left.mpr
    intro x h g
    obtain ⟨u,hu,rfl⟩ := mem_map.mp h
    have hu' : u ∈ Aᶜ \ U := by simpa [R,originals] using g
    exact (mem_compl.mp (mem_sdiff.mp hu').1) (mem_sdiff.mp hu).1
  have sg : sideSign L R = sign G A U D := by
    funext v
    rcases v with x | y
    · by_cases hu : x ∈ U <;> by_cases ha : x ∈ A <;>
        simp [L,R,sideSign,originals,sign,hu,ha]
    · simp [L,R,sideSign,originals,sign]
  obtain ⟨f,g,totF,totG,signF,signG⟩ := SignedRequests.prepare (graph G A U D)
    (exceptional G U D) L R dis D k (t+U.card) κ F sub (exceptional_degree G A U D cap)
    (fun _ out => auxiliary_degree_bound G A U D t cap small positive out) quota (by omega) small₁ small₂
    (by simpa using few₁) (by simpa using few₂) (by simpa [L] using largeA) (by simpa [R] using largeB)
    (by rw [sg]; simpa [L,R] using total_edge_weight G A U D cap)
    (by rw [sg]; simpa [L,R] using target)
  exact ⟨⟨F,sub,quota,f,g,by simpa [R] using totF,by simpa [L] using totG,signF,signG⟩⟩

/-- With no exceptional vertices, Steps 3 and 4 produce the same two proper
colorings, their signs and their prescribed demand totals, with no supplied assignment. -/
theorem prepare_without_centers (A : Finset V) (D k c m t : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (pos : 1 ≤ c) (part₁ : A.card+1 = D+c) (part₂ : Aᶜ.card+c = D)
    (missing : edgeCutSize G A+m = A.card*Aᶜ.card) (half : 2*k ≤ D+1)
    (room : k ≤ m+c) (positive : 0 < t) (small : ∀ u, D-(crossNeighbors G A u).card ≤ t)
    (palette₁ : t+1 < k)
    (largeA : D+2-k < A.card) (largeB : k < Aᶜ.card) :
    ∃ j : ℕ, (j=k ∨ j=k-1) ∧ Nonempty (Preparation G A ∅ D j 0) := by
  obtain ⟨j,hj,F,sub,weight⟩ := allocate_without_centers G A D k c m cap pos part₁ part₂ missing
    half room (by omega)
  refine ⟨j,hj,prepare_physical G A ∅ D j 0 t cap (fun u _ => small u) (by simpa using positive)
    (by simp; omega) (by simp; omega) (by simp; omega) (by simp; omega)
    (by simp; omega) (by simp; omega) F sub (by simp [exceptional]) (by simpa using weight)⟩

end Conformability.BipartiteAuxiliary
