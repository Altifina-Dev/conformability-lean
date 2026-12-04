import Conformability.FinitePaletteCompletion
import Conformability.Walks

/-! Ordinary prescribed lists on the inner dense shore after its exceptional stars. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- Uniform completion of degree-sized even lists with sparse omissions
when the order and minimum degree are within a small error of Δ. -/
theorem dense_even_shore :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj] (D a : ℕ) (Q : V → Finset (Fin (D+1))),
      N≤D → ((a+1:ℕ):ℝ)≤η*D → D≤Fintype.card V+a → Fintype.card V≤D+a →
      (∀ v, (Q v).card=J.degree v) → (∀ v, D+1-(Q v).card≤a) →
      (∀ i, Even ((univ.filter (fun v => i ∈ Q v)).card) ∧ (univ.filter (fun v => i ∉ Q v)).card≤a) →
      Nonempty (ListEdgeColoring J Q) := by
  obtain ⟨ε,ep,N,finish⟩ := ordinary_palette_on_fintypes (1/4) (by norm_num) 3 (by decide) (by decide)
  let η := min (1/100) (ε/100)
  refine ⟨η,lt_min (by norm_num) (by positivity),max 2 (2*N),?_⟩
  intro V _ _ J _ D a Q big tol lower upper rows rm cols
  classical
  let n := Fintype.card V
  have dreal : 0≤(D:ℝ) := Nat.cast_nonneg _
  have s := tol.trans (mul_le_mul_of_nonneg_right (min_le_left ..) dreal)
  have e := tol.trans (mul_le_mul_of_nonneg_right (min_le_right ..) dreal)
  push_cast at s e
  have tiny : 100*(a+1)≤D := by exact_mod_cast (show 100*((a:ℝ)+1)≤D by linarith)
  have nr : D≤2*n := by dsimp [n];omega
  have near : (a:ℝ)≤ε*n := by
    have rr : (D:ℝ)≤2*n := by exact_mod_cast nr
    nlinarith [mul_le_mul_of_nonneg_left rr ep.le]
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w,wd⟩ := J.exists_minimal_degree_vertex
  have row := rm w
  rw [rows] at row
  have deg : 3*n≤4*J.minDegree := by dsimp [n];omega
  have walk (x y : V) : (1/4:ℝ)*(Fintype.card V:ℝ)^(3-1)≤((J.finsetWalkLength 3 x y).card:ℝ) := by
    have count := three_walks_lower_bound J x y
    change J.minDegree*(2*J.minDegree-n) ≤ _ at count
    have mult := Nat.mul_le_mul (show n≤2*J.minDegree by omega) (show n≤2*(2*J.minDegree-n) by omega)
    have bd : n^2≤4*(J.finsetWalkLength 3 x y).card := by nlinarith
    have rr : (n:ℝ)^2≤4*((J.finsetWalkLength 3 x y).card:ℝ) := by exact_mod_cast bd
    change (1/4:ℝ)*(n:ℝ)^2≤_;linarith
  obtain ⟨f,real⟩ := @finish V (Fin (D+1)) _ _ _ (instDecidableEqFin _) J _ Q (by simp) (by dsimp [n] at nr;omega)
    rows (fun v => by rw [Fintype.card_fin];exact (Nat.cast_le.mpr (rm v)).trans near) (fun i =>
      ⟨(cols i).1,(Nat.cast_le.mpr (cols i).2).trans near⟩) walk
  exact ⟨ListEdgeColoring.ofLineGraph f (fun x y h => (real x _).mpr ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,rfl⟩)⟩

end Conformability
