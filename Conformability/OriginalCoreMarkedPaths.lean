import Conformability.SmallDeficiencyMarkedPaths
import Conformability.MarkedCrossingScale

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- The odd small-boundary case of the path construction with its original
asymptotic quantifiers. The tolerance for the two cores can be chosen
after the universal high-star scale. -/
theorem original_core_marked_paths (k : ℕ) (large : 10000≤k) :
    ∃ α : ℝ, 0<α ∧ ∃ N : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))) (O : V → Finset (Fin (D+1))),
      ExtremalSaturated Y c → LegalOmissions c O → (∀ v∈Y, G.degree v<D) →
      (2≤Y.card ∨ ∀ v, G.degree v<D → v∈Y) →
      N≤D → (∀ v, G.degree v≤D) → Fintype.card V+1≤2*D → D+1+deficiency G D≤Fintype.card V →
      ∀ (A B U : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U →
      A∪B∪U=univ → (a:ℝ)≤α*D → U.card≤a →
      D≤A.card+a → A.card≤D+a → D≤B.card+a → B.card≤D+a →
      (∀ v∈A, D≤(G.neighborFinset v∩A).card+a) → (∀ v∈B, D≤(G.neighborFinset v∩B).card+a) →
      ∃ (Z A' B' T : Finset V) (O' : V → Finset (Fin (D+1)))
        (p : ListEdgeColoring (touchingCenters G Z) (omissionPalette c O')),
        Z⊆U ∧ Z.card≤k ∧ (∀ v∉Z, D-G.degree v≤D/k) ∧ A⊆A' ∧ B⊆B' ∧ T⊆U ∧ Disjoint A' B' ∧
        Disjoint A' (Z∪T) ∧ Disjoint B' (Z∪T) ∧ A'∪B'∪(Z∪T)=univ ∧ LegalOmissions c O' ∧
        (Fintype.card V+1<2*D → O'=O) ∧ Nonempty (PhysicalCrossingTree G A' B' Z D p.free) := by
  obtain ⟨ε,pos,N,paths⟩ := small_deficiency_marked_paths k
  obtain ⟨M,scale⟩ := marked_path_scale k large
  let α : ℝ := min (ε/5) (1/(100*k*k))
  have kn : 0<k := by omega
  have kr : 0<(k:ℝ) := by exact_mod_cast kn
  have dm : 0<(100:ℝ)*k*k := by positivity
  have aP : 0<α := lt_min (by positivity) (one_div_pos.mpr dm)
  refine ⟨α,aP,max N M,?_⟩
  intro V _ G _ D Y c O hc hO hY hYs big cap order room A B U a ab au bu cover ascale us
    lowerA upperA lowerB upperB left right
  have small := (ascale.trans (mul_le_mul_of_nonneg_right (min_le_right (ε/5) _) (Nat.cast_nonneg D)))
  have tight := (ascale.trans (mul_le_mul_of_nonneg_right (min_le_left (ε/5) _) (Nat.cast_nonneg D)))
  have cs : 5*(a:ℝ)≤ε*D := by linarith
  have ak : ((100*a)*(k*k))≤D := by
    have hh : (a:ℝ)≤(D:ℝ)/(100*k*k) := by simpa [div_eq_mul_inv,mul_comm] using small
    have hh' := (le_div_iff₀ dm).mp hh
    exact_mod_cast (show (100*(a:ℝ))*((k:ℝ)*k)≤D by linarith)
  have cut : 100*a≤D/(k*k) := (Nat.le_div_iff_mul_le (Nat.mul_pos kn kn)).mpr ak
  obtain ⟨gap,capacity,move,rate,rows,cols,step⟩ := scale D ((le_max_right ..).trans big) a cut
  have aa : a≤D/k := by omega
  obtain ⟨Z,zu,zs,low,high⟩ := high_star_vertices D k a kn A B U cover aa (by omega) left right
  obtain ⟨A',B',T,O',p,aa',bb',tu,dis,az,bz,part,legal,keep,tree⟩ :=
    paths c O hc hO hY hYs ((le_max_left ..).trans big) cap order room A B U Z a
      (D/(k*k)) (D/k) (D/(k*k)/2) ab au bu cover zu us zs lowerA upperA lowerB upperB left right
      low (fun v hv => step.trans (high v hv).le) cs gap capacity move rate rows cols
  exact ⟨Z,A',B',T,O',p,zu,zs,low,aa',bb',tu,dis,az,bz,part,legal,keep,tree⟩
end Conformability.CrossingSelection
