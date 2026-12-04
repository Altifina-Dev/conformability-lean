import Conformability.OddDenseCompletion

namespace Conformability

open SimpleGraph

/-- At every fixed positive degree margin above half the order, the
characterization holds for all sufficiently large regular graphs of either
order parity. The odd case uses the simultaneous matchings of Theorem 3.8. -/
theorem regular_above_half (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n → ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.IsRegularOfDegree G.maxDegree → (1/2+ε)*n ≤ (G.maxDegree : ℝ) →
      (Nonempty (TotalColoring G (G.maxDegree+1)) ↔ Admissible G G.maxDegree) := by
  obtain ⟨N₁,evenCase⟩ := even_regular_above_half ε hε
  obtain ⟨N₂,oddCase⟩ := odd_dense_total ε hε
  refine ⟨max (max N₁ N₂) 1,?_⟩
  intro n hn G _ reg dense
  by_cases even : Even n
  · exact evenCase ((le_max_left ..).trans ((le_max_left ..).trans hn)) even G reg dense
  constructor
  · exact admissible_of_totalColoring
  · intro adm
    have pos : 0 < n := (le_max_right ..).trans hn
    have : NeZero n := ⟨Nat.ne_of_gt pos⟩
    have np : 0 < (n : ℝ) := by exact_mod_cast pos
    have less : (n : ℝ) < 2*(G.maxDegree : ℝ) := by nlinarith [mul_pos hε np]
    have order : n < 2*G.maxDegree := by exact_mod_cast less
    have room := G.maxDegree_lt_card_verts
    have zero : deficiency G G.maxDegree = 0 := by simp [deficiency,reg.degree_eq]
    apply oddCase ((le_max_right ..).trans ((le_max_left ..).trans hn)) (Nat.not_even_iff_odd.mp even)
      G adm G.degree_le_maxDegree (by omega)
    · simpa only [zero,Nat.add_zero,Fintype.card_fin] using (Nat.succ_le_of_lt room)
    · simpa [reg.degree_eq] using fun _v : Fin n => dense

end Conformability
