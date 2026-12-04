import Conformability.TutteSeparator
import Mathlib.Algebra.Order.Archimedean.Real.Basic

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private augmented_size from Conformability.Exchange

private theorem floor_ratio_bound {n w : ℕ} (m : ℕ) {lam : ℝ} (hl : 0 < lam)
    (hn : 0 < (n : ℝ)) (size : lam * n ≤ (w : ℝ)) :
    ((m*n/w : ℕ) : ℝ) ≤ m/lam := by
  let z := m*n/w
  have divbound : z*w ≤ m*n := Nat.div_mul_le_self _ _
  have divreal : (z : ℝ)*w ≤ (m : ℝ)*n := by exact_mod_cast divbound
  apply (le_div_iff₀ hl).mpr
  apply (mul_le_mul_iff_left₀ hn).mp
  calc
    (z : ℝ)*lam*n = (z : ℝ)*(lam*n) := mul_assoc _ _ _
    _ ≤ (z : ℝ)*w := mul_le_mul_of_nonneg_left size (Nat.cast_nonneg z)
    _ ≤ _ := divreal

/-- The actual manuscript constant for the separator of the first failed
large-class matching. Its order threshold depends only on the fixed
density lower bound and a uniform bound on the earlier matching degree. -/
theorem sufficiently_large_bounded_tutte_separator (lam : ℝ) (hl : 0 < lam) (d₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))),
      ExtremalSaturated Y c → ∀ {O : V → Finset (Fin (D+1))}, LegalOmissions c O →
      ∀ (i : Fin (D+1)) (E : Set (Sym2 V)) (d : ℕ), d ≤ d₀ →
      (∀ w, (univ.filter (fun r => s(w,r) ∈ E)).card ≤ d) →
      n₀ ≤ Fintype.card V → lam * Fintype.card V ≤ ((augmentedClass c O i).card : ℝ) →
      Odd (Fintype.card V) → (∀ x, G.degree x ≤ D) → Fintype.card V+1 ≤ 2*D →
      D+1+deficiency G D ≤ Fintype.card V →
      (∀ M : (requestGraph G (augmentedClass c O i) E).Subgraph, ¬M.IsPerfectMatching) →
      ∃ X : Set {v : V // v ∉ augmentedClass c O i},
        X.ncard + 2 ≤ ((⊤ : (requestGraph G (augmentedClass c O i) E).Subgraph).deleteVerts X).coe.oddComponents.ncard ∧
        (X.ncard : ℝ) ≤ 96/lam + (4/lam)*(1+d) + d + 4 := by
  obtain ⟨N,hN⟩ := exists_nat_gt ((8*(d₀:ℝ)+60+4/lam)/lam)
  refine ⟨max N 1,?_⟩
  intro V _ G _ D Y c hc O hO i E d hd used hn density odd degree order room fails
  let n := Fintype.card V
  let w := (augmentedClass c O i).card
  let raw := colorClassSize (fun v => c v) i
  have npos : 0 < (n : ℝ) := by
    exact_mod_cast (show 0 < n from (le_max_right N 1).trans hn)
  have thresholds : 8*(d₀:ℝ)+60+4/lam < (w : ℝ) := by
    have H : ((8*(d₀:ℝ)+60+4/lam)/lam) < (n : ℝ) :=
      hN.trans_le (by exact_mod_cast (le_max_left N 1).trans hn)
    exact (by simpa [mul_comm] using (div_lt_iff₀ hl).mp H : _ < lam*n).trans_le density
  have reald : (d : ℝ) ≤ d₀ := by exact_mod_cast hd
  have nz : 0 ≤ (d₀ : ℝ) := Nat.cast_nonneg _
  have qz : (0 : ℝ) ≤ 4/lam := div_nonneg (by norm_num) hl.le
  have rawn : w ≤ raw+1 := by
    have aug : w = raw+evenClassIndicator raw := augmented_size c hO i
    unfold evenClassIndicator at aug
    omega
  have rawreal : (w : ℝ) ≤ (raw : ℝ)+1 := by exact_mod_cast rawn
  have large : 7 ≤ raw := by exact_mod_cast (show (7 : ℝ) ≤ (raw : ℝ) by linarith)
  have margin : 8*d+40 ≤ w := by exact_mod_cast (show 8*(d:ℝ)+40 ≤ (w:ℝ) by linarith)
  have r₄ : ((4*n/w : ℕ) : ℝ) ≤ 4/lam := by
    exact_mod_cast floor_ratio_bound (n := n) (w := w) 4 hl npos density
  have r₉₆ : ((96*n/w : ℕ) : ℝ) ≤ 96/lam := by
    exact_mod_cast floor_ratio_bound (n := n) (w := w) 96 hl npos density
  have gap : 4*n/w+3 < raw := by
    exact_mod_cast (show ((4*n/w : ℕ):ℝ)+3 < (raw:ℝ) by linarith)
  obtain ⟨X,more,bound⟩ := failing_class_bounded_tutte_separator c hc hO i E d used odd degree
    order room large margin gap fails
  refine ⟨X,more,?_⟩
  have realbound : (X.ncard : ℝ) ≤ ((96*n/w : ℕ):ℝ) + ((4*n/w : ℕ):ℝ)*(1+(d:ℝ)) + d + 4 := by
    exact_mod_cast bound
  have co : 0 ≤ 1+(d:ℝ) := by positivity
  exact realbound.trans (by linarith [mul_le_mul_of_nonneg_right r₄ co])
end Conformability
