import Conformability.MatchedPaletteEstimates
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private augmented_size from Conformability.Exchange

/-- After completing h classes of augmented size at least seven, the
minimum class sizes leave at least 4h positions already accounted for.
An uncompleted class has only the remaining excess available to it. -/
theorem large_matching_surplus {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (hc : ExtremalSaturated Y c)
    {O : V → Finset (Fin (D+1))} (legal : LegalOmissions c O)
    (room : D+1+deficiency G D ≤ Fintype.card V) (S : Finset (Fin (D+1)))
    (big : ∀ i ∈ S, 7 ≤ (augmentedClass c O i).card) :
    D+1+deficiency G D+4*S.card ≤ Fintype.card V ∧
    ∀ i ∉ S, (augmentedClass c O i).card+D+deficiency G D+4*S.card ≤ Fintype.card V+2 := by
  classical
  let m i := colorClassSize (fun v => c v) i
  let δ i := evenClassIndicator (m i)
  let x i := m i - (1+δ i)
  have size (i : Fin (D+1)) : (augmentedClass c O i).card = m i + δ i := augmented_size c legal i
  have one (i : Fin (D+1)) : δ i ≤ 1 := by dsimp [δ,evenClassIndicator]; omega
  have baseline (i : Fin (D+1)) : 1+δ i ≤ m i := by
    have pos : 0 < m i := (extremal_class_sizes Y c hc room i).1
    dsimp [δ,evenClassIndicator]
    omega
  have eq (i : Fin (D+1)) : 1+δ i+x i = m i := Nat.add_sub_of_le (baseline i)
  have total : (D+1)+deficiency G D+(∑ i, x i) = Fintype.card V := by
    have s := sum_congr (s₁ := (univ : Finset (Fin (D+1)))) rfl (fun i _ => eq i)
    simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at s
    have hδ : (∑ i, δ i) = deficiency G D := hc.1.1
    have hm : (∑ i, m i) = Fintype.card V := sum_colorClassSize _
    simpa [hδ,hm] using s
  have charge (i : Fin (D+1)) (hi : i ∈ S) : 4 ≤ x i := by
    have h := big i hi
    rw [size] at h
    have := one i
    have := eq i
    omega
  have lower : 4*S.card ≤ ∑ i ∈ S, x i := by
    simpa [Nat.mul_comm] using sum_le_sum charge
  have hsub := sum_le_univ_sum_of_nonneg (s := S) (f := x) (fun _ => Nat.zero_le _)
  constructor
  · omega
  · intro j hj
    have h' := sum_le_univ_sum_of_nonneg (s := insert j S) (f := x) (fun _ => Nat.zero_le _)
    rw [sum_insert hj] at h'
    have h := eq j
    have := one j
    rw [size]
    omega

/-- Every residual request has an available neighbor as soon as at least
one large color was completed. This applies before choosing any low-degree
center stars. -/
theorem neighbor_after_large_matchings {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (hc : ExtremalSaturated Y c)
    {O : V → Finset (Fin (D+1))} (legal : LegalOmissions c O) (room : D+1+deficiency G D ≤ Fintype.card V)
    (order : Fintype.card V+1 ≤ 2*D) (odd : Odd (Fintype.card V)) (cap : ∀ v, G.degree v ≤ D)
    (S : Finset (Fin (D+1))) (ne : S.Nonempty) (big : ∀ i ∈ S, 7 ≤ (augmentedClass c O i).card)
    {M : Fin (D+1) → G.Subgraph} (matchings : DisjointRequestMatchings G (augmentedClass c O) S M) :
    ∀ v, ∀ i ∉ S, ∃ w, (G.deleteEdges (matchedEdges S M)).Adj v w ∧ w ∉ augmentedClass c O i := by
  classical
  intro v i hi
  let R := G.deleteEdges (matchedEdges S M)
  have sum : D-G.degree v ≤ deficiency G D :=
    single_le_sum (f := fun z => D-G.degree z) (fun _ _ => Nat.zero_le _) (mem_univ v)
  have drop := (matched_palette_estimates c legal hc.1 cap odd S matchings).2.2.1 v
  have small := (large_matching_surplus c hc legal room S big).2 i hi
  have pos := card_pos.mpr ne
  have beyond : (augmentedClass c O i).card < (R.neighborFinset v).card := by
    rw [card_neighborFinset_eq_degree]
    change G.degree v ≤ R.degree v + S.card at drop
    have := cap v
    omega
  obtain ⟨w,hw,free⟩ := exists_mem_notMem_of_card_lt_card beyond
  exact ⟨w,(R.mem_neighborFinset _ _).mp hw,free⟩

end Conformability
