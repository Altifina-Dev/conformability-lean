import Conformability.LargeClasses

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private sz size_sum from Conformability.LargeClasses

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

private abbrev weight (c : G.Coloring (Fin (D+1))) (i : Fin (D+1)) :=
  sz c i + evenClassIndicator (sz c i)

private theorem row_lower (n : ℕ) :
    4*(n+evenClassIndicator n) ≤ (n+evenClassIndicator n)^2+3 := by
  let w := n+evenClassIndicator n
  have p : w=1 ∨ 3≤w := by dsimp [w];unfold evenClassIndicator;omega
  change 4*w ≤ w^2+3
  rcases p with e|e
  · rw [e];decide
  · nlinarith [Nat.sub_add_cancel e, Nat.zero_le ((w-3)*(w-1))]

private theorem row_equal {n : ℕ} (tiny : n ≤ 3) :
    4*(n+evenClassIndicator n) = (n+evenClassIndicator n)^2+3 := by
  have cases : n=0 ∨ n=1 ∨ n=2 ∨ n=3 := by omega
  rcases cases with rfl|rfl|rfl|rfl <;> decide

private theorem separate_class (c : G.Coloring (Fin (D+1))) {Y : Finset V}
    (sat : SaturatedSupported Y c) (i : Fin (D+1)) :
    let L := (univ : Finset (Fin (D+1))).erase i
    (∑ l ∈ L, 4*weight c l)+4*weight c i = 4*(Fintype.card V+deficiency G D) ∧
    (∑ l ∈ L, ((weight c l)^2+3))+(weight c i)^2 = augmentedPotential c+3*D := by
  classical
  intro L
  have m : (∑ l, weight c l) = Fintype.card V + deficiency G D := by
    exact (sum_add_distrib ..).trans (congrArg₂ Nat.add (size_sum c) sat.1)
  have size : L.card=D := by simp [L]
  constructor
  · rw [sum_erase_add _ _ (mem_univ i),←mul_sum,m]
  · rw [sum_add_distrib,sum_const,Nat.nsmul_eq_mul,size]
    have tot := sum_erase_add univ (fun l => (weight c l)^2) (mem_univ i)
    change (∑ l ∈ L, (weight c l)^2)+(weight c i)^2 = augmentedPotential c at tot
    omega

/-- The lower bound on the outside-class contribution to the extremal potential
holds for every saturated coloring, and is attained by classes of size at most three. -/
theorem terminal_potential_bound {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (sat : SaturatedSupported Y c) (i : Fin (D+1)) :
    (weight c i)^2+4*(Fintype.card V+deficiency G D) ≤
      augmentedPotential c+3*D+4*weight c i ∧
    ((∀ l, l≠i → sz c l ≤ 3) →
      (weight c i)^2+4*(Fintype.card V+deficiency G D) =
        augmentedPotential c+3*D+4*weight c i) := by
  classical
  let L := (univ : Finset (Fin (D+1))).erase i
  obtain ⟨mass,pot⟩ := separate_class c sat i
  change (∑ l ∈ L, 4*weight c l)+_ = _ at mass
  change (∑ l ∈ L, ((weight c l)^2+3))+_ = _ at pot
  have low := sum_le_sum (s := L) (fun l _ => row_lower (sz c l))
  change (∑ l ∈ L, 4*weight c l) ≤ ∑ l ∈ L, ((weight c l)^2+3) at low
  refine ⟨by omega,?_⟩
  intro tiny
  have eq := sum_congr (s₁ := L) rfl (fun l hl => row_equal (tiny l (mem_erase.mp hl).1))
  change (∑ l ∈ L, 4*weight c l) = ∑ l ∈ L, ((weight c l)^2+3) at eq
  omega

/-- Extracting two vertices from the large class and allocating the
remaining vertices to classes of size at most three beats the optimum. -/
theorem no_small_classes_after_release {Y : Finset V} (c c' : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sat : SaturatedSupported Y c') (i : Fin (D+1))
    (large : 4 ≤ sz c i) (release : sz c' i+2=sz c i)
    (tiny : ∀ l, l≠i → sz c' l ≤ 3) : False := by
  obtain ⟨lower,_⟩ := terminal_potential_bound c hc.1 i
  obtain ⟨_,upper⟩ := terminal_potential_bound c' sat i
  have eq := upper tiny
  have opt := (hc.2 c' sat).1
  have inc : weight c' i+2=weight c i := by
    unfold weight evenClassIndicator
    omega
  have w : 4 ≤ weight c i := large.trans (Nat.le_add_right _ _)
  rw [←inc] at lower w
  nlinarith

/-- A saturated replacement attaining the outside-class lower bound,
with the same large-class size and no empty colors, is itself extremal. -/
theorem extremal_of_small_classes_outside {Y : Finset V} (c c' : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) (sat : SaturatedSupported Y c') (i : Fin (D+1))
    (same : sz c' i=sz c i) (tiny : ∀ l, l≠i → sz c' l ≤ 3)
    (pos : ∀ l, 0<sz c' l) : ExtremalSaturated Y c' := by
  have lower := (terminal_potential_bound c hc.1 i).1
  have exact' := (terminal_potential_bound c' sat i).2 tiny
  have eq : weight c' i=weight c i := by simp only [weight,same]
  rw [eq] at exact'
  have cp : augmentedPotential c' ≤ augmentedPotential c := by omega
  have zero : emptyClassCount c'=0 := by
    unfold emptyClassCount
    exact sum_eq_zero fun l _ => by simp [Nat.ne_of_gt (pos l)]
  refine ⟨sat,?_⟩
  intro d legal
  exact ⟨cp.trans (hc.2 d legal).1,fun _ => zero ▸ Nat.zero_le _⟩

end Conformability
