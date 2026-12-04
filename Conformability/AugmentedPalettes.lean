import Conformability.RegularExtension
import Conformability.Pairs
import Conformability.ForbiddenLabels

/-! Choose all omission labels in the regular extension of §2.3, Step 3. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

open private count_slots from Conformability.ForbiddenLabels

/-- Every color class of the embedded graph can be filled to size four. The
prescribed labels on the copy, including its original vertex coloring, are preserved. -/
theorem extend_omission_labels {V W : Type*} [Fintype V] [Fintype W] {k : ℕ}
    (j : V ↪ W) (c : V → Fin k) (order : Fintype.card W = 4*k)
    (bound : ∀ i, (univ.filter fun v => c v = i).card ≤ 4) :
    ∃ l : W → Fin k, (∀ v, l (j v) = c v) ∧ ∀ i, (univ.filter fun w => l w = i).card = 4 := by
  let O := {w : W // w ∉ Set.range j}
  let eqv : V ⊕ O ≃ W := ((Equiv.ofInjective j j.injective).sumCongr (Equiv.refl O)).trans
    (Equiv.Set.sumCompl (Set.range j))
  let s (i : Fin k) := (univ.filter fun v => c v = i).card
  let m (i : Fin k) := 4 - s i
  have ho : Fintype.card V + Fintype.card O = 4*k := by
    simpa only [Fintype.card_sum, order] using Fintype.card_congr eqv
  have sum_s : ∑ i, s i = Fintype.card V := by
    simpa [s] using sum_card_fiberwise_eq_card_filter univ univ c
  have sums : ∑ i, m i = Fintype.card O := by
    have plus : (∑ i, m i) + (∑ i, s i) = k*4 := by
      rw [← sum_add_distrib]
      have h (i : Fin k) : m i + s i = 4 := Nat.sub_add_cancel (bound i)
      simp [h]
    omega
  let e : O ≃ (Σ i, Fin (m i)) := Fintype.equivOfCardEq (by simp [Fintype.card_sigma, sums])
  let label : V ⊕ O → Fin k := Sum.elim c (fun w => (e w).1)
  let l (w : W) := label (eqv.symm w)
  refine ⟨l, ?_, ?_⟩
  · intro v
    have hi : eqv (Sum.inl v) = j v := rfl
    simp [l, ← hi, label]
  · intro i
    have cardinal := Fintype.sum_equiv eqv
      (fun z => if label z = i then 1 else 0 : V ⊕ O → ℕ)
      (fun w => if l w = i then 1 else 0 : W → ℕ) (fun z => by simp [l])
    have ho' := count_slots m e i
    rw [card_filter] at ho' ⊢
    rw [← cardinal, Fintype.sum_sum_type]
    change (∑ v, if c v = i then 1 else 0) + (∑ w, if (e w).1 = i then 1 else 0) = 4
    rw [ho', ← card_filter]
    exact Nat.add_sub_of_le (bound i)

/-- Once the regular supergraph and its walk counts have been constructed, the
vertex coloring, omitted colors, and total coloring follow without further hypotheses. -/
theorem regular_augmentation_colors (b : ℝ) (hb : 0 < b) (L : ℕ)
    (odd : Odd L) (length : 3 ≤ L) :
    ∃ N : ℕ, ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      {n D : ℕ}, N ≤ n → n = 4*(D+1) → Fintype.card V ≤ 2*(D+1) →
      (∀ v, G.degree v ≤ D) → ∀ (H : SimpleGraph (Fin n)) [DecidableRel H.Adj] (_j : G.Copy H),
      (∀ w, H.degree w = D) →
      (∀ u v, b*(n : ℝ)^(L-1) ≤ ((H.finsetWalkLength L u v).card : ℝ)) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨N, complete⟩ := regular_four_omissions b hb L odd length
  refine ⟨N, ?_⟩
  intro V _ G _ n D hn order size cap H _ j reg walk
  obtain ⟨c, _, _, _, hc⟩ := pairSingletonColoring G (Nat.zero_lt_succ D)
    (fun v => Nat.lt_succ_of_le (cap v)) size
  obtain ⟨l, hold, four⟩ := extend_omission_labels (⟨j, j.injective⟩ : V ↪ Fin n)
    (fun v => c v) (by rwa [Fintype.card_fin]) (fun i => (hc i).trans (by decide))
  exact complete hn order H j c l reg hold four walk

end Conformability
