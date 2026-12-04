import Conformability.NearbyInducedWalks

/-! The quantitative walk density after perturbing the one core, §5.5 Step 1. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

private theorem common_shore_neighbors {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S W : Finset V) (x : S) :
    (G.induce (S : Set V)).degree x ≤
      ((univ.filter (fun y : S => y.val ∈ W)).filter ((G.induce (S : Set V)).Adj x)).card + (S \ W).card := by
  classical
  let H := G.induce (S : Set V)
  let A := univ.filter (fun y : S => y.val ∈ W)
  let B := H.neighborFinset x
  have total : (B ∩ A).card + (B \ A).card = B.card := by
    rw [add_comm,card_sdiff_add_card_inter]
  have outside : (B \ A).card ≤ (S \ W).card := by
    apply card_le_card_of_injOn (fun y => y.val)
    · intro y hy
      have no := (mem_sdiff.mp hy).2
      exact mem_sdiff.mpr ⟨y.property,fun w => no (mem_filter.mpr ⟨mem_univ _,w⟩)⟩
    · exact Subtype.val_injective.injOn
  have inside : B ∩ A = A.filter (H.Adj x) := by
    ext y
    simp [B,and_comm]
  have card : B.card = (G.induce (S : Set V)).degree x := H.card_neighborFinset_eq_degree x
  rw [inside,card] at total
  exact total.symm.le.trans (Nat.add_le_add_left outside _)

/-- Every nearby induced core with minimum degree at least Δ/2 has the
walk count used by the palette theorem, with the original manuscript constants. -/
theorem nearby_core_walk_density {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (W S : Finset V) (D ℓ : ℕ) (b α : ℝ)
    (len : 3 ≤ ℓ) (pos : 0 ≤ b) (small : α ≤ 1/6) (loss : α*(ℓ:ℝ)*2^ℓ ≤ b)
    (order : Fintype.card V ≤ 2*D) (change : ((S \ W ∪ (W \ S)).card:ℝ) ≤ α*D)
    (deg : ∀ x : S, D ≤ 2*(G.induce (S : Set V)).degree x)
    (walks : ∀ u v : W, b*(D:ℝ)^(ℓ-1) ≤ (((G.induce (W : Set V)).finsetWalkLength ℓ u v).card:ℝ))
    (u v : S) :
    (b/32)*(D:ℝ)^(ℓ+1) ≤ (((G.induce (S : Set V)).finsetWalkLength (ℓ+2) u v).card:ℝ) ∧
      (b/2^(ℓ+6))*(S.card:ℝ)^(ℓ+1) ≤ (((G.induce (S : Set V)).finsetWalkLength (ℓ+2) u v).card:ℝ) := by
  obtain ⟨k,rfl⟩ : ∃ k, ℓ=k+2 := ⟨ℓ-2,by omega⟩
  let T := S \ W ∪ (W \ S)
  have left : ((S \ W).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card (subset_union_left (s₁ := S \ W) (s₂ := W \ S))
  have right : ((W \ S).card:ℝ) ≤ T.card := by exact_mod_cast card_le_card (subset_union_right (s₁ := S \ W) (s₂ := W \ S))
  have changed : (T.card:ℝ) ≤ α*D := change
  have boundW : (W.card:ℝ) ≤ 2*D := by exact_mod_cast W.card_le_univ.trans order
  have boundS : (S.card:ℝ) ≤ 2*D := by exact_mod_cast S.card_le_univ.trans order
  have near (x : S) : (D:ℝ)/3 ≤ ((univ.filter (fun y : S => y.val ∈ W) |>.filter
      ((G.induce (S : Set V)).Adj x)).card:ℝ) := by
    have a : ((G.induce (S : Set V)).degree x:ℝ) ≤
        ((univ.filter (fun y : S => y.val ∈ W) |>.filter ((G.induce (S : Set V)).Adj x)).card:ℝ) + ((S \ W).card:ℝ) :=
      by exact_mod_cast common_shore_neighbors G S W x
    have d : (D:ℝ) ≤ 2*((G.induce (S : Set V)).degree x:ℝ) := by exact_mod_cast deg x
    linarith [mul_le_mul_of_nonneg_right small (show 0 ≤ (D:ℝ) by positivity)]
  have loss' : α*((k:ℝ)+2)*(2:ℝ)^k*4 ≤ b := by
    push_cast at loss
    convert loss using 1
    ring
  have alphaD : 0 ≤ α*D := le_trans (by positivity : 0 ≤ (T.card:ℝ)) changed
  have powers := pow_le_pow_left₀ (by positivity : 0 ≤ (W.card:ℝ)) boundW k
  have factors := mul_le_mul (right.trans changed) powers (by positivity) alphaD
  rw [mul_pow] at factors
  have scaled := mul_le_mul_of_nonneg_left factors (by positivity : 0 ≤ (k:ℝ)+1)
  have coeff := mul_le_mul_of_nonneg_right loss' (by positivity : 0 ≤ (D:ℝ)^(k+1))
  have more := mul_nonneg (mul_nonneg alphaD (by positivity : 0 ≤ (2:ℝ)^k)) (by positivity : 0 ≤ (D:ℝ)^k)
  have margin : b/2*(D:ℝ)^((k+2)-1) + (((k+2-1)*(W \ S).card*W.card^((k+2)-2):ℕ):ℝ) ≤ b*(D:ℝ)^((k+2)-1) := by
    simp only [Nat.add_sub_cancel,Nat.reduceSubDiff,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,pow_succ] at ⊢
    simp only [pow_succ] at coeff
    nlinarith
  have supply := nearby_core_walk_extension G W S len (by positivity : 0 ≤ (D:ℝ)/3)
    (by positivity : 0 ≤ b/2*(D:ℝ)^((k+2)-1)) walks margin near u v
  have first : b/32*(D:ℝ)^(k+2+1) ≤ (((G.induce (S : Set V)).finsetWalkLength (k+2+2) u v).card:ℝ) := by
    apply le_trans _ supply
    simp only [Nat.reduceSubDiff,pow_succ]
    nlinarith [mul_nonneg pos (show 0 ≤ (D:ℝ)^k*D*D*D by positivity)]
  refine ⟨first,le_trans ?_ first⟩
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  have sizes := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity : 0 ≤ (S.card:ℝ)) boundS (k+2+1)) pos
  rw [mul_pow] at sizes
  calc
    _ ≤ _ := sizes
    _ = _ := by ring

end Conformability
