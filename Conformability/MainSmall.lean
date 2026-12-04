import Conformability.CliqueReduction
import Conformability.SmallCoreReduction

/-! The complete small-deficiency reduction of §2.3, Step 1, conditional on
the three completion theorems with their exact asymptotic quantifiers. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

theorem small_core_coloring (two : TwoCores) (one : OneCore) (bip : BipartiteCore) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, ∀ {n : ℕ}, N ≤ n →
      ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
        let D := G.maxDegree
        n + 1 = 2*D → Admissible G D → ∀ S : Finset (Fin n),
        3*D + 1 ≤ 2*S.card →
        (deficiency (G.induce (S : Set _)) D : ℝ) ≤ ρ * D^2 →
        ((S = univ ∧ ∀ u v, u ≠ v → G.degree u < D → G.degree v < D → G.Adj u v) ∨
          deficiency (G.induce (S : Set _)) D < D) →
        Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η, hη, N₂, complete₂⟩ := two
  obtain ⟨θ, hθ, N₃, complete₃⟩ := bip
  let t := min 1 (min η θ) / 10
  have ht : 0 < t := by dsimp [t]; positivity
  have t₁ : 10*t ≤ 1 := by dsimp [t]; linarith [min_le_left (1:ℝ) (min η θ)]
  have t₂ : 10*t ≤ η := by dsimp [t]; linarith [(min_le_right 1 (min η θ)).trans (min_le_left η θ)]
  have t₃ : 10*t ≤ θ := by dsimp [t]; linarith [(min_le_right 1 (min η θ)).trans (min_le_right η θ)]
  obtain ⟨tol₁, htol, N₁, complete₁⟩ := one (1/3) (t^2) (by norm_num) (by positivity)
    3 (by decide) (by decide)
  let a := min (1/20 : ℝ) (min (t/2) (tol₁/4))
  have ha : 0 < a := by dsimp [a]; positivity
  have a₁ : a ≤ 1/20 := min_le_left _ _
  have a₂ : a ≤ t/2 := (min_le_right _ _).trans (min_le_left _ _)
  have a₃ : a ≤ tol₁/4 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨a^2, by positivity, max N₁ (max N₂ N₃), ?_⟩
  intro n hn G _ D horder adm S size budget eligibility
  have hdpos : 0 < D := by omega
  have dpos : 0 < (D : ℝ) := by exact_mod_cast hdpos
  have dnon := dpos.le
  have ncap : (Fintype.card (Fin n) : ℝ) ≤ 2*D := by
    rw [Fintype.card_fin]; exact_mod_cast (show n ≤ 2*D by omega)
  obtain ⟨W, sub, keep, mindeg, defW⟩ :=
    trim_deficient_vertices_sharp G S ha hdpos G.degree_le_maxDegree budget
  let J := G.induce (W : Set _)
  let cp : J.Copy G := ⟨⟨Subtype.val, fun {_ _} a => a⟩, Subtype.val_injective⟩
  have hmin (w : W) : (D : ℝ) - t*D ≤ (J.degree w : ℝ) := by
    exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_right a₂ dnon]) (mindeg w)
  have hmax (w : W) : (J.degree w : ℝ) ≤ D := by
    exact_mod_cast (cp.degree_le w).trans (G.degree_le_maxDegree _)
  have tDpos := mul_pos ht dpos
  have six : 6*(t*D) ≤ D := by
    nlinarith only [mul_le_mul_of_nonneg_right (show 6*t ≤ 1 by linarith) dnon]
  obtain walks | cores | cut := trimmed_core_alternatives G S W sub tDpos six ncap hmin hmax
  · apply complete₁ ((le_max_left _ _).trans hn) G W horder.le adm
    · have hsize : 3*(D : ℝ)+1 ≤ 2*S.card := by exact_mod_cast size
      nlinarith only [keep, hsize, mul_le_mul_of_nonneg_right a₁ dnon, dnon]
    · apply defW.trans
      have bound : a^2+a ≤ tol₁ := by nlinarith [mul_nonneg ha.le (show 0 ≤ 1-a by linarith)]
      exact mul_le_mul_of_nonneg_right bound (sq_nonneg _)
    · intro u v
      simpa only [show 3-1 = 2 by decide, mul_pow] using walks u v
  · obtain ⟨A,B,U,ab,au,bu,cover,small,haL,haU,hbL,hbU,da,db⟩ := cores
    have tol : 6*(t*D) ≤ η*D := by
      nlinarith only [mul_le_mul_of_nonneg_right (show 6*t ≤ η by linarith) dnon]
    have nearby (k : ℕ) (lo : (D : ℝ)-2*(t*D) ≤ k) (hi : (k : ℝ) ≤ D) :
        |(k : ℝ)-D| ≤ η*D := abs_le.mpr ⟨by linarith, by linarith⟩
    apply complete₂ ((le_max_left N₂ N₃).trans ((le_max_right _ _).trans hn))
      G S A B U horder.le adm ab au bu cover (by linarith) (nearby _ haL haU) (nearby _ hbL hbU)
      (by linarith only [da, tol]) (by linarith only [db, tol])
    exact eligibility.imp (fun ⟨h,c⟩ => ⟨h,horder.symm,c⟩) id
  · obtain ⟨T, count⟩ := cut
    apply complete₃ ((le_max_right N₂ N₃).trans ((le_max_right _ _).trans hn)) G horder.le
    · refine ⟨T, le_trans ?_ count⟩
      have gap := mul_le_mul_of_nonneg_right (show 8*t ≤ θ by linarith) (sq_nonneg (D : ℝ))
      nlinarith only [gap, sq_nonneg (t*D)]
    · intro C _ reg
      exact adm.conformable_regular_component C reg

end Conformability
