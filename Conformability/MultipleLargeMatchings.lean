import Conformability.SecondLargeClass

namespace Conformability
open SimpleGraph Finset
open scoped Classical

/-- All large colors have edge-disjoint perfect matchings as soon as there
are at least two such colors. This is the multiple-large-class case of
Theorem 3.8, without any mixing assumption on walks. -/
theorem disjoint_matchings_of_multiple_large_classes (β : ℝ) (hβ : 0 < β) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))),
      ExtremalSaturated Y c → ∀ {O : V → Finset (Fin (D+1))}, LegalOmissions c O →
      n₀ ≤ Fintype.card V → Odd (Fintype.card V) → (∀ v, G.degree v ≤ D) →
      Fintype.card V+1 ≤ 2*D → D+1+deficiency G D ≤ Fintype.card V →
      ∀ I : Finset (Fin (D+1)), 2 ≤ I.card →
      (∀ i ∈ I, β*Fintype.card V ≤ ((augmentedClass c O i).card : ℝ)) →
      ∃ M, DisjointRequestMatchings G (augmentedClass c O) I M := by
  classical
  obtain ⟨d₀,hd₀⟩ := exists_nat_ge ((2:ℝ)/β)
  obtain ⟨N,matchable⟩ := matching_of_second_large_class β hβ d₀
  refine ⟨N,?_⟩
  intro V _ G _ D Y c hc O hO hn odd degree order room I many size
  let n := Fintype.card V
  have mass := (augmented_class_budget c hc.1 hO 0 I (fun _ _ => Nat.zero_le _)).2.1
  have s : (∑ i ∈ I, (augmentedClass c O i).card) ≤ n + deficiency G D :=
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq mass
  have ss : (∑ i ∈ I, ((augmentedClass c O i).card : ℝ)) ≤ n + (deficiency G D : ℝ) := by
    exact_mod_cast s
  have lower := sum_le_sum size
  simp only [sum_const,nsmul_eq_mul] at lower
  have dp : (deficiency G D : ℝ) ≤ n := by exact_mod_cast (show deficiency G D ≤ n by omega)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lower' : (I.card : ℝ)*(β*n) ≤ (n:ℝ)+n := lower.trans (ss.trans (by linarith))
  have small : (I.card : ℝ) ≤ 2/β := by
    apply (le_div_iff₀ hβ).mpr
    apply (mul_le_mul_iff_left₀ np).mp
    nlinarith
  have cardI : I.card ≤ d₀ := by exact_mod_cast small.trans hd₀
  rcases augmented_matchings_or_barrier c hc hO odd order room I with done | barrier
  · exact done
  obtain ⟨S,sub,M,partialFamily,i,hi,_,X,excess,_,_,_⟩ := barrier
  obtain ⟨j,hj,ji⟩ : ∃ j ∈ I, j ≠ i := by
    by_contra! no
    have := card_le_card (show I ⊆ {i} from fun v hv => mem_singleton.mpr (no v hv))
    simp at this
    omega
  have dS : S.card ≤ d₀ := (card_le_card sub).trans cardI
  obtain ⟨P,perfect⟩ := matchable c hc hO ji.symm (matchedEdges S M)
    (fun v => (matched_neighbors_le partialFamily v).trans dS) hn (size i hi) (size j hj)
    odd degree order room
  have no := SimpleGraph.tutte.mp ⟨P,perfect⟩ X
  apply False.elim (no _)
  change X.ncard < _
  omega
end Conformability
