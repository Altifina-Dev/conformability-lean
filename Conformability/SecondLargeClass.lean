import Conformability.SecondClassObstruction

namespace Conformability
open SimpleGraph Finset
open scoped Classical
open private cls sz from Conformability.SeparatorSwap
open private augmented_size from Conformability.Exchange

/-- Two large augmented classes preclude a failed matching for either one,
after any bounded-degree set of earlier edges has been removed. The order
threshold depends only on the large-class fraction and the degree bound. -/
theorem matching_of_second_large_class (β : ℝ) (hβ : 0 < β) (d₀ : ℕ) :
    ∃ n₀ : ℕ, ∀ {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
      {D : ℕ} {Y : Finset V} (c : G.Coloring (Fin (D+1))),
      ExtremalSaturated Y c → ∀ {O : V → Finset (Fin (D+1))}, LegalOmissions c O →
      ∀ {i j : Fin (D+1)}, i ≠ j → ∀ (E : Set (Sym2 V)),
      (∀ v, (univ.filter (fun w => s(v,w) ∈ E)).card ≤ d₀) →
      n₀ ≤ Fintype.card V → β*Fintype.card V ≤ ((augmentedClass c O i).card : ℝ) →
      β*Fintype.card V ≤ ((augmentedClass c O j).card : ℝ) →
      Odd (Fintype.card V) → (∀ v, G.degree v ≤ D) → Fintype.card V+1 ≤ 2*D →
      D+1+deficiency G D ≤ Fintype.card V →
      ∃ M : (requestGraph G (augmentedClass c O i) E).Subgraph, M.IsPerfectMatching := by
  obtain ⟨N,sep⟩ := sufficiently_large_bounded_tutte_separator β hβ d₀
  obtain ⟨h,hh⟩ := exists_nat_ge (1/β)
  obtain ⟨s,hs⟩ := exists_nat_ge ((96:ℝ)/β + (4/β)*(1+d₀)+d₀+4)
  let q := 2*(s+d₀+9)
  let cap := 4*h^2*(40*h^2+s+1+2*d₀)
  refine ⟨max N (max (h*q) cap + 1),?_⟩
  intro V _ G _ D Y c hc O hO i j ij E used hn bi bj odd degree order room
  by_contra! fails
  let n := Fintype.card V
  have nN : N ≤ n := (le_max_left ..).trans hn
  have high : max (h*q) cap + 1 ≤ n := (le_max_right ..).trans hn
  have count (w : ℕ) (bw : β*n ≤ (w:ℝ)) : n ≤ h*w := by
    have mulh : 1 ≤ (h:ℝ)*β := (div_le_iff₀ hβ).mp hh
    have rr : (n:ℝ) ≤ (h:ℝ)*w := calc
      (n:ℝ) = 1*n := (one_mul _).symm
      _ ≤ ((h:ℝ)*β)*n := mul_le_mul_of_nonneg_right mulh (Nat.cast_nonneg n)
      _ = (h:ℝ)*(β*n) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left bw (Nat.cast_nonneg _)
    exact_mod_cast rr
  have wbig (w : ℕ) (bw : β*n ≤ (w:ℝ)) : q < w := by
    by_contra! hsmall
    have := (count w bw).trans (Nat.mul_le_mul_left h hsmall)
    omega
  have qj := wbig _ bj
  have qi := wbig _ bi
  obtain ⟨X,more,bound⟩ := sep c hc hO i E d₀ le_rfl used nN bi odd degree order room fails
  have xsmall : X.ncard ≤ s := by exact_mod_cast bound.trans hs
  obtain ⟨size,R,rep,rc⟩ := tutte_component_representatives (G := G) (augmentedClass c O i) E X
  have ncomp := component_count_of_representatives rep
  rw [rc] at ncomp
  have raw : (augmentedClass c O i).card ≤ sz c i+1 := by
    have aug : (augmentedClass c O i).card = sz c i + evenClassIndicator (sz c i) := augmented_size c hO i
    unfold evenClassIndicator at aug
    omega
  change 2*(s+d₀+9) < _ at qj qi
  have small : (separatorVertices (augmentedClass c O i) X).card ≤ s := size.trans_le xsmall
  have ord := order_bound_of_second_class c hc hO ij (separatorVertices (augmentedClass c O i) X)
    E d₀ h used (by omega) (by omega) degree order room (count _ bj) (by omega)
  have sup : n ≤ cap := ord.trans (Nat.mul_le_mul_left _ (by omega))
  omega

end Conformability
