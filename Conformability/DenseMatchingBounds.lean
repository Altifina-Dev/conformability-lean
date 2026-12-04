import Conformability.LargeMatchings
import Conformability.Walks
import Conformability.Transport

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- A fixed margin above half the order in each degree supplies the
length-three walk condition before and after the matching edges are deleted. -/
theorem dense_three_walks {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {ε : ℝ} (pos : 0 ≤ ε)
    (dense : ∀ v, (1/2+ε)*Fintype.card V ≤ (G.degree v : ℝ)) (u v : V) :
    ε*(Fintype.card V : ℝ)^2 ≤ ((G.finsetWalkLength 3 u v).card : ℝ) := by
  let : Nonempty V := ⟨u⟩
  obtain ⟨x,hx⟩ := G.exists_minimal_degree_vertex
  have h := dense x
  rw [← hx] at h
  let n := Fintype.card V
  change (1/2+ε)*(n : ℝ) ≤ G.minDegree at h
  have en : 0 ≤ ε*(n : ℝ) := by positivity
  have half : (n : ℝ)/2 ≤ G.minDegree := by linarith
  have hn : n ≤ 2*G.minDegree := by exact_mod_cast (show (n : ℝ) ≤ 2*G.minDegree by linarith)
  have lower := three_walks_lower_bound G u v
  have realLower : (G.minDegree : ℝ)*(2*G.minDegree-n) ≤ ((G.finsetWalkLength 3 u v).card : ℝ) := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_sub hn] using
      (Nat.cast_le.mpr lower : ((G.minDegree*(2*G.minDegree-n) : ℕ) : ℝ) ≤ _)
  have two : 2*(ε*n) ≤ 2*(G.minDegree : ℝ)-n := by linarith
  have product := mul_le_mul half two (by positivity) (by positivity)
  exact (by nlinarith only [product] : ε*(n:ℝ)^2 ≤ (G.minDegree : ℝ)*(2*G.minDegree-n)).trans realLower

/-- An induced copy on the full vertex set suffices as the mixing set in
Theorem 3.8. The length and the walk count are preserved by the inclusion. -/
theorem walks_on_full_set {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (ℓ : ℕ) (u v : (univ : Finset V)) :
    (G.finsetWalkLength ℓ u.val v.val).card ≤
    (((G.induce ((univ : Finset V) : Set V)).finsetWalkLength ℓ u v).card) := by
  let j : G.Copy (G.induce ((univ : Finset V) : Set V)) :=
    ⟨⟨fun x => ⟨x,mem_univ _⟩,fun h => h⟩,fun _ _ h => congrArg Subtype.val h⟩
  exact walk_count_copy_le j ℓ u.val v.val

/-- The selected large colors have bounded cardinality, independently of
the order. Each such color consumes at least βn of the n+deficiency incidences. -/
theorem count_large_request_classes {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (hc : SaturatedSupported Y c)
    {O : V → Finset (Fin (D+1))} (legal : LegalOmissions c O) {β : ℝ} (hβ : 0 < β)
    (room : D+1+deficiency G D ≤ Fintype.card V) (S : Finset (Fin (D+1)))
    (big : ∀ i ∈ S, β*Fintype.card V ≤ ((augmentedClass c O i).card : ℝ)) :
    (S.card : ℝ) ≤ 2/β := by
  let n := Fintype.card V
  have mass := (augmented_class_budget c hc legal 0 S (by simp)).2.1
  have upper : (∑ i ∈ S, (augmentedClass c O i).card) ≤ n+deficiency G D :=
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _).trans_eq mass
  have ru : (∑ i ∈ S, ((augmentedClass c O i).card : ℝ)) ≤ n+(deficiency G D : ℝ) := by
    exact_mod_cast upper
  have low := sum_le_sum big
  simp only [sum_const,nsmul_eq_mul] at low
  have dn : (deficiency G D : ℝ) ≤ n := by exact_mod_cast (show deficiency G D ≤ n by omega)
  have np : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h : (S.card : ℝ)*(β*n) ≤ (n:ℝ)+n := low.trans (ru.trans (by linarith))
  apply (le_div_iff₀ hβ).mpr
  apply (mul_le_mul_iff_left₀ np).mp
  nlinarith

end Conformability
