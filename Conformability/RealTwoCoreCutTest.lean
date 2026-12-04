import Conformability.WeightedCutTest
import Conformability.TwoShoreCount

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- The cut criterion of Section 4.2 with the manuscript's real tolerances and
floored path cap. The conclusion also holds below its extremal order. -/
theorem real_two_core_cut_test :
    ∃ γ lam₀ : ℝ, 0<γ ∧ γ<lam₀ ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), N≤D → Admissible G D → (∀ v, G.degree v≤D) →
      Fintype.card V+1≤2*D → ∀ A B Y : Finset V, Disjoint A B → Disjoint (A∪B) Y → A∪B∪Y=univ →
      (Y.card:ℝ)≤γ*D → |(A.card:ℝ)-D|≤γ*D → |(B.card:ℝ)-D|≤γ*D →
      (1-γ)*D≤((G.induce (A : Set _)).minDegree:ℝ) → (1-γ)*D≤((G.induce (B : Set _)).minDegree:ℝ) →
      D≤ShoreCount.links G A B+∑ v∈Y.filter (fun v => (1-γ)*D≤(G.degree v:ℝ)),
        min (min (G.neighborFinset v∩A).card (G.neighborFinset v∩B).card) ⌊lam₀*D⌋₊ →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨k,large,η,pos,N,cut⟩ := weighted_cut_test
  have kp : 0<k := by omega
  have kr : (0:ℝ)<k := by exact_mod_cast kp
  let lam : ℝ := 1/k
  have lp : 0<lam := one_div_pos.mpr kr
  let γ := min (η/2) (lam/2)
  have gp : 0<γ := lt_min (by positivity) (by positivity)
  have gl : γ<lam := (min_le_right ..).trans_lt (by linarith)
  refine ⟨γ,lam,gp,gl,max N ⌈2/γ⌉₊,?_⟩
  intro V _ _ G _ D big ad cap order A B Y ab away cover ys ca cb da db test
  let a := ⌈γ*D⌉₊
  let T := Y.filter (fun v => (1-γ)*D≤(G.degree v:ℝ))
  have gd : γ*D≤(a:ℝ) := Nat.le_ceil _
  have ge : 0≤γ*D := mul_nonneg gp.le (Nat.cast_nonneg D)
  have ceiling : (a:ℝ)<γ*D+1 := Nat.ceil_lt_add_one ge
  have floor : 2/γ≤(D:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right ..).trans big : ⌈2/γ⌉₊≤D))
  have two := (div_le_iff₀ gp).mp floor
  have half := mul_le_mul_of_nonneg_right (min_le_left (η/2) (lam/2)) (Nat.cast_nonneg D)
  change γ*D≤η/2*D at half
  have small : (a+1:ℝ)≤η*D := by nlinarith only [two,half,ceiling]
  have low (W : Finset V) (den : (1-γ)*D≤((G.induce (W : Set V)).minDegree:ℝ)) (v) (vw : v∈W) :
      D≤degreeInto G W v+a := by
    have d := (G.induce (W : Set V)).minDegree_le_degree (⟨v,vw⟩ : W)
    rw [degreeInto_induce] at d
    have rd : ((G.induce (W : Set V)).minDegree:ℝ)≤degreeInto G W v := by exact_mod_cast d
    exact_mod_cast (show (D:ℝ)≤degreeInto G W v+a by nlinarith only [den,rd,gd])
  have clip : ⌊lam*D⌋₊≤D/k := by
    apply (Nat.le_div_iff_mul_le kp).mpr
    have hi := Nat.floor_le (mul_nonneg lp.le (Nat.cast_nonneg D))
    have mult := mul_le_mul_of_nonneg_right hi kr.le
    have id : lam*(D:ℝ)*k=D := by dsimp [lam];field_simp
    rw [id] at mult
    exact_mod_cast mult
  apply cut G D a ((le_max_left ..).trans big) small ad cap order A B Y T ab away cover (filter_subset ..)
    (by exact_mod_cast ys.trans gd) (by have := (abs_le.mp ca).1;exact_mod_cast (show (D:ℝ)≤A.card+a by linarith))
    (by have := (abs_le.mp cb).1;exact_mod_cast (show (D:ℝ)≤B.card+a by linarith)) (low A da) (low B db)
    (fun v hv => by have h := (mem_filter.mp hv).2;exact_mod_cast (show (D:ℝ)≤G.degree v+a by nlinarith only [gd,h]))
  exact test.trans (Nat.add_le_add_left (sum_le_sum (fun v _ => min_le_min le_rfl clip)) _)

end Conformability.CrossingSelection
