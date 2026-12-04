import Conformability.ExpandedCoreGeometry

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical

/-- Integer choices for the small-deficiency geometry. The reciprocal
scale k can be made arbitrarily large before the degree is chosen. -/
theorem marked_path_scale (k : ℕ) (large : 10000≤k) :
    ∃ N : ℕ, ∀ D≥N, ∀ a : ℕ, 100*a≤D/(k*k) →
      let h := D/k
      let t := D/(k*k)
      let ℓ := t/2
      5*a+(2*k+82)+ℓ<t ∧ 2*D+3*ℓ≤2*ℓ*ℓ ∧ 2*t+a+h≤D ∧
        300*(a+t+1)≤D+1 ∧ 300*(1+h+k)≤D+1 ∧ 18*(1+k)*(a+t)≤D ∧ ℓ≤h := by
  refine ⟨(100*k*k)*(k*k),?_⟩
  intro D d a small
  dsimp only
  let t := D/(k*k)
  let h := D/k
  let ℓ := t/2
  change 100*a≤t at small
  change 5*a+(2*k+82)+ℓ<t ∧ 2*D+3*ℓ≤2*ℓ*ℓ ∧ 2*t+a+h≤D ∧
    300*(a+t+1)≤D+1 ∧ 300*(1+h+k)≤D+1 ∧ 18*(1+k)*(a+t)≤D ∧ ℓ≤h
  have pos : 0<k := by omega
  have k₂ : 0<k*k := Nat.mul_pos pos pos
  have low : 100*k*k≤t := (Nat.le_div_iff_mul_le k₂).mpr d
  have lower : t*(k*k)≤D := Nat.div_mul_le_self ..
  have upper : D<(t+1)*(k*k) := by simpa [t,Nat.mul_comm] using Nat.lt_mul_div_succ D k₂
  have hlo : h*k≤D := Nat.div_mul_le_self ..
  have ht : t*k≤h := by
    apply (Nat.le_div_iff_mul_le pos).mpr
    simpa [Nat.mul_assoc] using lower
  have tk : k≤t := by
    have := Nat.mul_le_mul_right (100*k) (show 1≤k by omega)
    nlinarith
  have tk100 : 100*k≤t := by
    have g := Nat.mul_le_mul_right (100*k) (show 1≤k by omega)
    nlinarith
  have ik : 10000*t≤t*k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right t large
  have ih : 10000*h≤h*k := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right h large
  have ih₂ : 10000*(t*k)≤t*(k*k) := by
    simpa [Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using Nat.mul_le_mul_right (t*k) large
  have ka : (1+k)*(a+t)≤(2*k)*(2*t) := Nat.mul_le_mul (by omega) (by omega)
  have multiply : 100*(k*k)≤t := by simpa [Nat.mul_assoc] using low
  have top : (t+1)*(k*k)≤(t+1)*(t/100) := Nat.mul_le_mul_left _
    ((Nat.le_div_iff_mul_le (by decide : 0<100)).mpr (by nlinarith))
  have top₂ : (t+1)*(t/100)*100≤(t+1)*t := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left (t+1) (Nat.div_mul_le_self t 100)
  have half : t≤2*ℓ+1 ∧ 2*ℓ≤t := by dsimp [ℓ];omega
  have square := Nat.mul_le_mul half.1 half.1
  have quad : 10*ℓ≤ℓ*ℓ := Nat.mul_le_mul_right ℓ (by omega)
  refine ⟨by omega,?_,by omega,by omega,by omega,?_,by omega⟩
  · nlinarith
  · have := Nat.mul_le_mul_left 18 ka
    nlinarith

/-- The actual set of high-star vertices lies outside both original cores
and has at most k members by the total deficiency budget. -/
theorem high_star_vertices {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (D k a : ℕ) (pos : 0<k) (A B U : Finset V) (cover : A∪B∪U=univ) (little : a≤D/k)
    (budget : deficiency G D<D) (left : ∀ v∈A, D≤(G.neighborFinset v∩A).card+a)
    (right : ∀ v∈B, D≤(G.neighborFinset v∩B).card+a) :
    ∃ Z : Finset V, Z⊆U ∧ Z.card≤k ∧ (∀ v∉Z, D-G.degree v≤D/k) ∧
      ∀ v∈Z, D/k<D-G.degree v := by
  classical
  let Z := univ.filter (fun v => D/k<D-G.degree v)
  have high (v) (hv : v∈Z) := (mem_filter.mp hv).2
  have core (W : Finset V) (internal : ∀ v∈W, D≤(G.neighborFinset v∩W).card+a)
      (v) (hv : v∈W) : D-G.degree v≤a := by
    have bd : (G.neighborFinset v∩W).card≤G.degree v := card_le_card inter_subset_left
    have := internal v hv;omega
  refine ⟨Z,?_,?_,?_,high⟩
  · intro v hv
    have hv' := high v hv
    have allv : v∈A∪B∪U := cover ▸ mem_univ v
    rcases (mem_union.mp allv) with left'|triv'
    · rcases mem_union.mp left' with ha|hb
      · have := core A left v ha;omega
      · have := core B right v hb;omega
    · exact triv'
  · have row := sum_le_sum (s:=Z) (fun v hv => (show D/k+1≤D-G.degree v from high v hv))
    simp only [sum_const,Nat.nsmul_eq_mul] at row
    have total : (∑v∈Z, (D-G.degree v))≤deficiency G D := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
    have bound : D<(D/k+1)*k := by simpa [Nat.mul_comm] using Nat.lt_mul_div_succ D pos
    by_contra! h
    have mul := Nat.mul_le_mul_right (D/k+1) h.le
    nlinarith
  · intro v hv
    by_contra! bad
    exact hv (mem_filter.mpr ⟨mem_univ _,bad⟩)
end Conformability.CrossingSelection
