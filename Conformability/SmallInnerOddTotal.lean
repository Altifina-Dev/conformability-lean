import Conformability.OddOneCoreCompletion
import Conformability.SplitMarkedCore
import Conformability.DenseMatchingBounds

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [Fintype V] in
theorem admissible_core_split (G : SimpleGraph V) (S : Finset V) {D : ℕ} (a : Admissible G D) :
    Admissible (coreSplitGraph G S) D := by
  let e := coreSplitEquiv S
  rcases a with ⟨conf,exclude⟩
  constructor
  · intro m J _ h d
    obtain ⟨i,hi⟩ := h
    exact conf _ _ ⟨i.trans e.toEmbedding,fun {_ _} hx => hi hx⟩ d
  · intro even a z az h
    obtain ⟨i,hi⟩ := h
    exact exclude even a z az ⟨i.trans e.toEmbedding,fun {_ _} hx => hi hx⟩

set_option maxHeartbeats 1000000 in
/-- An odd shore close to Δ cannot need a further two-core argument when
its deficiency fits into the excess of its order over Δ+1. Its own
minimum degree already supplies all required three-edge walks. -/
theorem small_inner_odd_total :
    ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (D a : ℕ) (S : Finset V), N≤D → (∀ v, G.degree v≤D) → Admissible G D →
      Fintype.card V+1≤2*D → 20*a≤D → S.card≤D+a → Odd S.card →
      D+1+deficiency (G.induce (S : Set V)) D≤S.card → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨N,finish⟩ := odd_core_total_of_walks (1/4) (by norm_num) 3 (by decide) (by decide)
  refine ⟨N,?_⟩
  intro V _ _ G _ D a S big cap adm order scale upper odd budget
  classical
  let K := coreSplitGraph G S
  let J := shoreGraph K
  let e := coreSplitEquiv S
  have card : Fintype.card ↥(S : Set V)=S.card := Fintype.card_coe S
  have ext := split_core_order S
  have eqd : deficiency J D = deficiency (G.induce (S : Set V)) D := core_deficiency_instance_eq _ _
  have small : deficiency J D ≤ a := by omega
  have dense (x : ↥(S : Set V)) : (1/2+1/4 : ℝ)*Fintype.card ↥(S : Set V) ≤ J.degree x := by
    have d : D-J.degree x ≤ deficiency J D :=
      single_le_sum (f := fun z => D-J.degree z) (fun _ _ => Nat.zero_le _) (mem_univ x)
    have nat : 3*Fintype.card ↥(S : Set V)≤4*J.degree x := by omega
    have real : 3*(Fintype.card ↥(S : Set V):ℝ)≤4*(J.degree x:ℝ) := by exact_mod_cast nat
    linarith
  have walked (x y : ↥(S : Set V)) : (1/4:ℝ)*(D:ℝ)^(3-1:ℕ) ≤ (J.finsetWalkLength 3 x y).card := by
    have w := dense_three_walks J (ε := 1/4) (by norm_num) dense x y
    have n : (D:ℝ)≤Fintype.card ↥(S : Set V) := by exact_mod_cast (show D≤Fintype.card ↥(S : Set V) by omega)
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg D) n 2) (by norm_num : (0:ℝ)≤1/4)).trans w
  have fits : D+1+deficiency J D ≤ Fintype.card ↥(S : Set V) := by omega
  obtain ⟨col⟩ := finish (D := D) big K (admissible_core_split G S adm)
    (fun v => (core_degree_instance_eq K v).le.trans (split_core_cap G S D cap v))
    (by omega) (by rwa [card]) ((Nat.add_le_add_left (core_deficiency_instance_eq J D).le (D+1)).trans fits)
    (fun u v _ _ => (walked u v).trans_eq (by exact_mod_cast core_walk_instance_eq J 3 u v))
  exact col.of_occurs ⟨e.symm.toEmbedding,fun {x y} xy => by change G.Adj (e (e.symm x)) (e (e.symm y));simpa using xy⟩

end Conformability
