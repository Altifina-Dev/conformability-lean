import Conformability.CoreWalkTolerance

namespace Conformability

/-- Numerical bounds needed once the core, low vertices and large colors
are identified. The normalization n is retained through the matching step. -/
structure OddCoreTolerances (n D u h ℓ N₁ N₂ : ℕ) (β η ρ a : ℝ) : Prop where
  matchOrder : N₁ ≤ n
  coreOrder : N₂ ≤ n-u
  mixing : (1-ρ)*n ≤ (n-u : ℕ)
  loss : (((ℓ-1)*u+ℓ*h : ℕ) : ℝ) ≤ a*n
  seven : 7 ≤ β*n
  stars : 12*u+16+h ≤ D+1
  low : 8*D.sqrt ≤ D+1-h
  column : ∀ z : ℕ, (z : ℝ) < β*n → 8*z ≤ D+1-h
  rowMiss : ((1+D.sqrt+u : ℕ) : ℝ) ≤ η*(n-u : ℕ)
  colMiss : ∀ z : ℕ, (z : ℝ) < β*n → ((z+u : ℕ) : ℝ) ≤ η*(n-u : ℕ)

theorem odd_core_tolerances (ℓ N₁ N₂ K : ℕ) {β η ρ a : ℝ}
    (bpos : 0 < β) (epos : 0 < η) (rpos : 0 < ρ) (apos : 0 < a)
    (betaSmall : β ≤ 1/64) (betaTol : β ≤ η/8) :
    ∃ D₀ : ℕ, ∀ {D n u h : ℕ}, D₀ ≤ D → D ≤ n → n ≤ 2*D → u ≤ D.sqrt → h ≤ K →
      OddCoreTolerances n D u h ℓ N₁ N₂ β η ρ a := by
  let δ := min (1/64 : ℝ) (min ρ (min (a/(2*((ℓ:ℝ)+1))) (η/8)))
  have dpos : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨Q,hQ⟩ := square_root_and_constant_small δ dpos (K+N₁+N₂+20)
  obtain ⟨B,hB⟩ := exists_nat_ge (7/β)
  refine ⟨max Q B,?_⟩
  intro D n u h hD dn nd uu hh
  have sm := hQ D ((le_max_left ..).trans hD)
  have dn' : (D : ℝ) ≤ n := by exact_mod_cast dn
  have nd' : (n : ℝ) ≤ 2*D := by exact_mod_cast nd
  have u' : (u : ℝ) ≤ D.sqrt := by exact_mod_cast uu
  have h' : (h : ℝ) ≤ K := by exact_mod_cast hh
  have d64 : δ ≤ 1/64 := min_le_left ..
  have dr : δ ≤ ρ := (min_le_right ..).trans (min_le_left ..)
  have da : δ ≤ a/(2*((ℓ:ℝ)+1)) := (min_le_right ..).trans ((min_le_right ..).trans (min_le_left ..))
  have de : δ ≤ η/8 := (min_le_right ..).trans ((min_le_right ..).trans (min_le_right ..))
  push_cast at sm
  have tiny : 64*(D.sqrt+K+N₁+N₂+20) ≤ D := by
    exact_mod_cast (show 64*((D.sqrt : ℝ)+K+N₁+N₂+20) ≤ D by
      nlinarith [mul_le_mul_of_nonneg_right d64 (Nat.cast_nonneg D : (0:ℝ) ≤ D)])
  have un : u ≤ n := by omega
  have realN : ((n-u : ℕ) : ℝ) = n - (u : ℝ) := Nat.cast_sub un
  have uhalf : (u : ℝ) ≤ n/2 := by
    have hu : 2*u ≤ n := by omega
    exact (le_div_iff₀ (by norm_num : (0:ℝ) < 2)).mpr (by exact_mod_cast (by omega : u*2 ≤ n))
  have halfTol := mul_le_mul_of_nonneg_left uhalf epos.le
  have smallTol := (mul_le_mul_of_nonneg_right de (Nat.cast_nonneg D : (0:ℝ) ≤ D)).trans
    (mul_le_mul_of_nonneg_left dn' (by positivity))
  have uc : (u : ℝ) ≤ δ*n := by
    have hn := mul_le_mul_of_nonneg_left dn' dpos.le
    linarith
  refine ⟨by omega,by omega,?_,?_,?_,by omega,by omega,?_,?_,?_⟩
  · rw [realN]
    nlinarith [mul_le_mul_of_nonneg_right dr (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · have lc : (ℓ : ℝ)*((u : ℝ)+h) ≤ (ℓ+1)*(δ*n) := by
      have hh' : (u : ℝ)+h ≤ δ*n := by
        have hn := mul_le_mul_of_nonneg_left dn' dpos.le
        linarith
      nlinarith [mul_le_mul_of_nonneg_left hh' (Nat.cast_nonneg ℓ : (0:ℝ) ≤ ℓ),
        mul_nonneg dpos.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
    have ar := (le_div_iff₀ (by positivity : 0 < 2*((ℓ:ℝ)+1))).mp da
    have coeff : ((ℓ-1)*u + ℓ*h : ℕ) ≤ ℓ*(u+h) := by
      rw [Nat.mul_add]
      exact Nat.add_le_add_right (Nat.mul_le_mul_right u (Nat.sub_le ..)) _
    have realCoeff : (((ℓ-1)*u + ℓ*h : ℕ) : ℝ) ≤ (ℓ:ℝ)*((u:ℝ)+h) := by exact_mod_cast coeff
    nlinarith [mul_le_mul_of_nonneg_right ar (Nat.cast_nonneg n : (0:ℝ) ≤ n),
      mul_nonneg apos.le (Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  · have hn : (B : ℝ) ≤ n := by exact_mod_cast ((le_max_right Q B).trans (hD.trans dn))
    linarith [(div_le_iff₀ bpos).mp (hB.trans hn)]
  · intro z hz
    have hβ := mul_le_mul_of_nonneg_right betaSmall (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    have hD' : 64*h ≤ D := by omega
    have hpos : 8*z+h ≤ D := by
      exact_mod_cast (show 8*(z:ℝ)+h ≤ D by
        have h'' : 64*(h:ℝ) ≤ D := by exact_mod_cast hD'
        linarith)
    omega
  · rw [realN]; push_cast; linarith
  · intro z hz
    rw [realN]; push_cast
    have bz := mul_le_mul_of_nonneg_right betaTol (Nat.cast_nonneg n : (0:ℝ) ≤ n)
    linarith

end Conformability
