import Conformability.PrivateSurplusPalettes
import Conformability.Walks

/-! Completing the private-deficient core of §4.3 from its actual palettes. -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

/-- The order and palette-loss tolerance is uniform over all hosts and
all initial lists. No parity restriction is imposed on the initial lists. -/
theorem dense_private_shore (τ : ℝ) (hp : 0<τ) :
    ∃ η : ℝ, 0<η ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] [DecidableEq V]
      (J : SimpleGraph V) [DecidableRel J.Adj] (D a : ℕ) (P : V → Finset (Fin (D+1))) (d : V → ℕ),
      N ≤ D → ((a+1:ℕ):ℝ) ≤ η*D → D ≤ Fintype.card V+a → Fintype.card V ≤ D+a →
      (∀ v, D+1-J.degree v ≤ a) → (∀ v, (P v).card=J.degree v+d v) →
      (∀ i, (univ.filter (fun v => i ∉ P v)).card ≤ a) → D+1 ≤ ∑ v, d v →
      τ*D ≤ ((univ.filter (fun v => 0<d v)).card:ℝ) → Nonempty (ListEdgeColoring J P) := by
  obtain ⟨ε,ep,N,finish⟩ := ordinary_palette_on_fintypes (1/4) (by norm_num) 3 (by decide) (by decide)
  let η := min (1/100) (min (τ/100) (ε/100))
  have pos : 0<η := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have one : η≤1/100 := min_le_left ..
  have tau : η≤τ/100 := (min_le_right ..).trans (min_le_left ..)
  have eps : η≤ε/100 := (min_le_right ..).trans (min_le_right ..)
  refine ⟨η,pos,max 2 (2*N),?_⟩
  intro V _ _ J _ D a P d big tol lower upper dense rows col total support
  classical
  let n := Fintype.card V
  have dreal : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
  have s := tol.trans (mul_le_mul_of_nonneg_right one dreal)
  have t := tol.trans (mul_le_mul_of_nonneg_right tau dreal)
  have e := tol.trans (mul_le_mul_of_nonneg_right eps dreal)
  push_cast at s t e
  have tiny : 100*(a+1) ≤ D := by exact_mod_cast (show 100*((a:ℝ)+1) ≤ D by linarith)
  have load : ∀ v, d v ≤ a := by
    intro v
    have bd := (P v).card_le_univ
    rw [Fintype.card_fin] at bd
    have := dense v
    have := rows v
    omega
  have sum : ∑ v, d v ≤ n*a := (sum_le_sum (s := (univ : Finset V)) (fun v _ => load v)).trans (by simp [n])
  have half : D ≤ 3*(D/2) := by omega
  have lim : ∑ v, d v ≤ (D/2)*(6*a)+(D+1) := by
    have nn : n ≤ 2*D := by dsimp [n];omega
    nlinarith only [sum,Nat.mul_le_mul_right a nn,Nat.mul_le_mul_right a half]
  let h := min (D+1) (univ.filter (fun v => 0<d v)).card
  have space : 6*a+(a+6*a)<h := by
    apply lt_min (by omega)
    exact_mod_cast (show 6*(a:ℝ)+(a+6*a) < ((univ.filter (fun v => 0<d v)).card:ℝ) by linarith)
  obtain ⟨Q,sub,sz,even,thin⟩ := private_surplus_palettes J P d a a (D/2) (6*a) h rows
    (by simpa only [Fintype.card_fin] using dense) (fun i =>
      (congrArg Finset.card (filter_congr_decidable _ _ _)).le.trans (col i))
    (by simpa only [Fintype.card_fin] using total)
    (by simp [h]) (by rw [Fintype.card_fin];omega) (by simpa only [Fintype.card_fin] using lim) space
  have nr : D ≤ 2*n := by dsimp [n];omega
  have near : ((a+6*a+2:ℕ):ℝ) ≤ ε*n := by
    have rr : (D:ℝ) ≤ 2*n := by exact_mod_cast nr
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left rr ep.le]
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨w,wd⟩ := J.exists_minimal_degree_vertex
  have wx := dense w
  have deg : 3*n ≤ 4*J.minDegree := by dsimp [n];omega
  have walk (x y : V) : (1/4:ℝ)*(Fintype.card V:ℝ)^(3-1) ≤ ((J.finsetWalkLength 3 x y).card:ℝ) := by
    have count := three_walks_lower_bound J x y
    change J.minDegree*(2*J.minDegree-n) ≤ _ at count
    have mult := Nat.mul_le_mul (show n ≤ 2*J.minDegree by omega) (show n≤2*(2*J.minDegree-n) by omega)
    have bd : n^2 ≤ 4*(J.finsetWalkLength 3 x y).card := by nlinarith
    have rr : (n:ℝ)^2 ≤ 4*((J.finsetWalkLength 3 x y).card:ℝ) := by exact_mod_cast bd
    change (1/4:ℝ)*(n:ℝ)^2≤_;linarith
  obtain ⟨f,real⟩ := @finish V (Fin (D+1)) _ _ _ (Classical.decEq _) J _ Q (by simp) (by dsimp [n] at nr;omega) sz (by
    intro v
    rw [Fintype.card_fin,sz]
    have h := dense v
    exact (Nat.cast_le.mpr (h.trans (by omega : a≤a+6*a+2))).trans near)
    (fun i => ⟨even i,(Nat.cast_le.mpr (thin i)).trans near⟩) walk
  exact ⟨ListEdgeColoring.ofLineGraph f (fun x y h => sub x ((real x _).mpr ⟨⟨s(x,y),h⟩,Sym2.mem_mk_left _ _,rfl⟩))⟩

end Conformability
