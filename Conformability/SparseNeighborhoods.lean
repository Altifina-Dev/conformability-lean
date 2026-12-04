import Conformability.Walks
import Conformability.BlockedCut

/-! The neighborhood dichotomy in §2.3, Step 1, after the low-degree vertices have been removed. -/

open Finset SimpleGraph

namespace Conformability

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem count_across (x y : V) :
    (G.finsetWalkLength 3 x y).card =
    ∑ w ∈ G.neighborFinset x, (G.neighborFinset w ∩ G.neighborFinset y).card := by
  rw [Overfull.Expansion.walk_count_rec G 2 x y]
  apply sum_congr rfl
  intro w _
  have hset : (G.commonNeighbors w y).toFinset = G.neighborFinset w ∩ G.neighborFinset y := by
    ext z
    rw [Set.mem_toFinset]
    simp [SimpleGraph.commonNeighbors]
  rw [← hset, Set.toFinset_card, ← G.card_set_walk_length_eq]
  exact Fintype.card_congr (G.walkLengthTwoEquivCommonNeighbors w y)

private theorem transpose_count (A B : Finset V) :
    ∑ w ∈ A, (G.neighborFinset w ∩ B).card = ∑ z ∈ B, (G.neighborFinset z ∩ A).card := by
  have h (w : V) (T : Finset V) :
      (G.neighborFinset w ∩ T).card = ∑ z ∈ T, (if G.Adj w z then 1 else 0) := by
    rw [← card_filter]
    congr 1
    ext z
    simp [and_comm]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro w _
  by_cases a : G.Adj w z
  · simp [a, a.symm]
  · simp [a, show ¬ G.Adj z w from fun b => a b.symm]

private theorem few_bad_rows (A B : Finset V) {h : ℝ} (hh : 0 < h)
    (hcount : ((∑ w ∈ A, (G.neighborFinset w ∩ B).card : ℕ) : ℝ) < h ^ 2) :
    ((A.filter fun w => h < ((G.neighborFinset w ∩ B).card : ℝ)).card : ℝ) < h := by
  let bad := A.filter fun w => h < ((G.neighborFinset w ∩ B).card : ℝ)
  change (bad.card : ℝ) < h
  have hsum : ∑ w ∈ bad, h ≤ ∑ w ∈ A, ((G.neighborFinset w ∩ B).card : ℝ) := by
    calc
      _ ≤ ∑ w ∈ bad, ((G.neighborFinset w ∩ B).card : ℝ) :=
        sum_le_sum fun _ hw => (mem_filter.mp hw).2.le
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  simp only [sum_const, nsmul_eq_mul] at hsum
  push_cast at hcount
  by_contra! hbad
  nlinarith [mul_le_mul_of_nonneg_right hbad hh.le]

private theorem crossing_partition_bound (N A B : Finset V) :
    N.card ≤ (N ∩ A).card + (N ∩ B).card + (A ∪ B)ᶜ.card := by
  have hs : N ⊆ (N ∩ A) ∪ (N ∩ B) ∪ (A ∪ B)ᶜ := by
    intro x hx
    by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [hx, ha, hb]
  have hc := card_le_card hs
  have hc₁ := card_union_le (N ∩ A) (N ∩ B)
  have hc₂ := card_union_le ((N ∩ A) ∪ (N ∩ B)) (A ∪ B)ᶜ
  omega

private theorem small_remainder {A B : Finset V} (hAB : Disjoint A B) {D h : ℝ}
    (hn : (Fintype.card V : ℝ) ≤ 2 * D)
    (hA : D - 2*h ≤ A.card) (hB : D - 2*h ≤ B.card) : ((A ∪ B)ᶜ.card : ℝ) ≤ 4*h := by
  have he : (A ∪ B)ᶜ.card + (A.card + B.card) = Fintype.card V := by
    rw [← card_union_of_disjoint hAB, card_compl]
    exact Nat.sub_add_cancel (card_le_univ _)
  have he' := congrArg (fun k : ℕ => (k : ℝ)) he
  push_cast at he'
  linarith

private theorem few_walks_shore (x y : V) {D h : ℝ} (hh : 0 < h)
    (hmin : ∀ v, D - h ≤ (G.degree v : ℝ))
    (hfew : ((G.finsetWalkLength 3 x y).card : ℝ) < h^2) :
    ∃ A ⊆ G.neighborFinset x, D - 2*h ≤ (A.card : ℝ) ∧
      ∀ w ∈ A, ((G.neighborFinset w ∩ G.neighborFinset y).card : ℝ) ≤ h := by
  let N := G.neighborFinset x
  let M := G.neighborFinset y
  let bad := N.filter fun w => h < ((G.neighborFinset w ∩ M).card : ℝ)
  have hs : bad ⊆ N := filter_subset _ _
  have hb : (bad.card : ℝ) < h := few_bad_rows G N M hh (by simpa [N, M, ← count_across] using hfew)
  refine ⟨N \ bad, sdiff_subset, ?_, ?_⟩
  · have hc := card_sdiff_add_card_eq_card hs
    have hc' := congrArg (fun k : ℕ => (k : ℝ)) hc
    push_cast at hc'
    have hN : D - h ≤ (N.card : ℝ) := by simpa [N, G.card_neighborFinset_eq_degree] using hmin x
    linarith
  · intro w hw
    have hp := mem_sdiff.mp hw
    exact le_of_not_gt (fun ha => hp.2 (mem_filter.mpr ⟨hp.1, ha⟩))

private theorem inside_shore (A B M : Finset V) {D h : ℝ}
    (hdeg : ∀ w, D - h ≤ (G.degree w : ℝ))
    (hrem : ((A ∪ B)ᶜ.card : ℝ) ≤ 4*h)
    (hBM : B ⊆ M) (hcross : ∀ w ∈ A, ((G.neighborFinset w ∩ M).card : ℝ) ≤ h) :
    ∀ w ∈ A, D - 6*h ≤ ((G.neighborFinset w ∩ A).card : ℝ) := by
  intro w hw
  have hrow := crossing_partition_bound (G.neighborFinset w) A B
  rw [G.card_neighborFinset_eq_degree] at hrow
  have hsub : G.neighborFinset w ∩ B ⊆ G.neighborFinset w ∩ M := fun _ hz =>
    mem_inter.mpr ⟨(mem_inter.mp hz).1, hBM (mem_inter.mp hz).2⟩
  have hcross' : ((G.neighborFinset w ∩ B).card : ℝ) ≤ h :=
    le_trans (by exact_mod_cast card_le_card hsub) (hcross w hw)
  have hrow' : (G.degree w : ℝ) ≤ (G.neighborFinset w ∩ A).card +
      ((G.neighborFinset w ∩ B).card : ℝ) + (A ∪ B)ᶜ.card := by exact_mod_cast hrow
  linarith [hdeg w]

/-- In the graph left after trimming, a deficient walk count gives two dense
disjoint shores or one cut with at least (D-2h)(D-6h) edges. The shore sizes,
internal degrees, and cut here all refer to actual sets in the graph. -/
theorem dichotomy_of_few_three_walks {D h : ℝ} (hh : 0 < h) (hhD : 6*h ≤ D)
    (hn : (Fintype.card V : ℝ) ≤ 2*D)
    (hmin : ∀ w, D-h ≤ (G.degree w : ℝ)) (hmax : ∀ w, (G.degree w : ℝ) ≤ D)
    (x y : V) (hfew : ((G.finsetWalkLength 3 x y).card : ℝ) < h^2) :
    (∃ A B : Finset V, Disjoint A B ∧
      D-2*h ≤ (A.card : ℝ) ∧ (A.card : ℝ) ≤ D ∧
      D-2*h ≤ (B.card : ℝ) ∧ (B.card : ℝ) ≤ D ∧ ((A ∪ B)ᶜ.card : ℝ) ≤ 4*h ∧
      (∀ w ∈ A, D-6*h ≤ ((G.neighborFinset w ∩ A).card : ℝ)) ∧
      (∀ w ∈ B, D-6*h ≤ ((G.neighborFinset w ∩ B).card : ℝ))) ∨
    ∃ S : Finset V, (D-2*h)*(D-6*h) ≤ (edgeCutSize G S : ℝ) := by
  let N := G.neighborFinset x
  let M := G.neighborFinset y
  have hfew' : (G.finsetWalkLength 3 y x).card = (G.finsetWalkLength 3 x y).card := by
    rw [count_across, count_across]
    exact transpose_count G M N
  obtain ⟨A, hAN, hA, har⟩ := few_walks_shore G x y hh hmin hfew
  obtain ⟨B, hBM, hB, hbr⟩ := few_walks_shore G y x hh hmin (hfew' ▸ hfew)
  by_cases hd : Disjoint A B
  · left
    have hr := small_remainder hd hn hA hB
    have hcap (u : V) (T : Finset V) (ht : T ⊆ G.neighborFinset u) : (T.card : ℝ) ≤ D := by
      have h := card_le_card ht
      rw [G.card_neighborFinset_eq_degree] at h
      exact le_trans (by exact_mod_cast h) (hmax u)
    exact ⟨A, B, hd, hA, hcap x A hAN, hB, hcap y B hBM, hr,
      inside_shore G A B M hmin hr hBM har,
      inside_shore G B A N hmin (by rwa [union_comm]) hAN hbr⟩
  · right
    obtain ⟨z, hzA, hzB⟩ := not_disjoint_iff.mp hd
    have hrow := crossing_partition_bound (G.neighborFinset z) N M
    rw [G.card_neighborFinset_eq_degree] at hrow
    have hrow' : (G.degree z : ℝ) ≤ (G.neighborFinset z ∩ N).card +
        ((G.neighborFinset z ∩ M).card : ℝ) + (N ∪ M)ᶜ.card := by exact_mod_cast hrow
    have htotal : ((N ∪ M)ᶜ.card : ℝ) + (N ∪ M).card = Fintype.card V := by
      exact_mod_cast (show (N ∪ M)ᶜ.card + (N ∪ M).card = Fintype.card V by
        rw [card_compl, Nat.sub_add_cancel (card_le_univ _)])
    have hM : D - h ≤ (M.card : ℝ) := by simpa [M, G.card_neighborFinset_eq_degree] using hmin y
    have hdiff : ((N \ M).card : ℝ) ≤ 4*h := by
      have hc : ((N \ M).card : ℝ) + M.card = (N ∪ M).card := by
        exact_mod_cast card_sdiff_add_card (s := N) (t := M)
      have ha : ((G.neighborFinset z ∩ M).card : ℝ) ≤ h := har z hzA
      have hb : ((G.neighborFinset z ∩ N).card : ℝ) ≤ h := hbr z hzB
      linarith [hmin z]
    have hout (w : V) (hw : w ∈ A) : D-6*h ≤ ((G.neighborFinset w \ N).card : ℝ) := by
      have hs : G.neighborFinset w ∩ N ⊆ (G.neighborFinset w ∩ M) ∪ (N \ M) := by
        intro v hv
        obtain ⟨hv₁,hv₂⟩ := mem_inter.mp hv
        by_cases hm : v ∈ M <;> simp [hv₁, hv₂, hm]
      have hc := (card_le_card hs).trans (card_union_le _ _)
      have hc' : ((G.neighborFinset w ∩ N).card : ℝ) ≤
          (G.neighborFinset w ∩ M).card + ((N \ M).card : ℝ) := by exact_mod_cast hc
      have he := card_inter_add_card_sdiff (G.neighborFinset w) N
      rw [G.card_neighborFinset_eq_degree] at he
      have he' := congrArg (fun k : ℕ => (k : ℝ)) he
      push_cast at he'
      have ha : ((G.neighborFinset w ∩ M).card : ℝ) ≤ h := har w hw
      linarith [hmin w]
    refine ⟨N, ?_⟩
    unfold edgeCutSize
    push_cast
    calc
      _ ≤ (A.card : ℝ)*(D-6*h) := mul_le_mul_of_nonneg_right hA (by linarith)
      _ = ∑ _w ∈ A, (D-6*h) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ A, ((G.neighborFinset w \ N).card : ℝ) := sum_le_sum hout
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hAN fun _ _ _ => by positivity

end Conformability
