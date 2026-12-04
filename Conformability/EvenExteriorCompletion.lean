import Conformability.EvenExteriorStars
import Conformability.SparseEdgeLists
import Conformability.GlueStarPalettes
import Mathlib.Data.Nat.Sqrt

/-! Completing the entire exterior across a fixed order gap, Lemma 5.3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V S U : Type*} [Fintype V] [Fintype S] [Fintype U]

/-- In the order-gap regime, vertex palettes missing few colors admit an edge
coloring. This is the endpoint-list specialization of Lemma 3.4. -/
theorem sparse_vertex_lists (G : SimpleGraph V) (γ : ℝ) (r L : ℕ) (P : V → Finset (Fin r))
    (gpos : 0 < γ) (gsmall : γ < 1) (large : 16/γ^2 ≤ r) (order : (Fintype.card V:ℝ) ≤ (1-γ)*r)
    (miss : ∀ x, r-(P x).card ≤ L) (thin : 2*(L:ℝ) ≤ γ*r/100) : Nonempty (ListEdgeColoring G P) := by
  classical
  have : NeZero r := ⟨by
    rintro rfl
    simp only [Nat.cast_zero] at large
    exact (not_le_of_gt (div_pos (by norm_num) (sq_pos_of_pos gpos))) large⟩
  let bad : Sym2 V → Finset (Fin r) := Sym2.lift ⟨fun x y => (P x)ᶜ ∪ (P y)ᶜ,fun x y => union_comm _ _⟩
  have bound (e : G.edgeSet) : ((bad e.val).card:ℝ) ≤ γ*r/100 := by
    obtain ⟨⟨x,y⟩,eq⟩ := Sym2.mk_surjective e.val
    rw [← eq]
    have a := card_union_le (P x)ᶜ (P y)ᶜ
    rw [card_compl,card_compl,Fintype.card_fin] at a
    have mx := miss x
    have my := miss y
    apply le_trans _ thin
    exact_mod_cast (show ((P x)ᶜ ∪ (P y)ᶜ).card ≤ 2*L by omega)
  obtain ⟨col,allowed⟩ := sparse_edge_list_coloring G γ r (fun e => bad e.val) gpos gsmall large order bound
  refine ⟨ListEdgeColoring.ofLineGraph col (fun x y h => ?_)⟩
  by_contra absent
  exact allowed ⟨s(x,y),h⟩ (mem_union_left _ (mem_compl.mpr absent))

theorem sqrt_sparse_threshold (γ : ℝ) (positive : 0 < γ) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, 12*D.sqrt+16 ≤ D+1 ∧ D.sqrt ≤ (D+1)/8 ∧
      16/γ^2 ≤ (D+1:ℕ) ∧ 2*((1+2*D.sqrt:ℕ):ℝ) ≤ γ*(D+1:ℕ)/100 := by
  obtain ⟨K,big⟩ := exists_nat_ge (1000/γ)
  refine ⟨(max 100 K)^2,fun D hD => ?_⟩
  let k := D.sqrt
  have ks : max 100 K ≤ k := Nat.le_sqrt'.mpr hD
  have k100 := (le_max_left 100 K).trans ks
  have lower : (1000:ℝ) ≤ (k:ℝ)*γ := (div_le_iff₀ positive).mp (big.trans (by exact_mod_cast (le_max_right 100 K).trans ks))
  have square : k^2 ≤ D := Nat.sqrt_le' _
  have rs : (k:ℝ)^2 ≤ D := by exact_mod_cast square
  have nn : (0:ℝ) ≤ k := by positivity
  have rk : (100:ℝ) ≤ k := by exact_mod_cast k100
  have hroom : 12*k+16 ≤ D+1 := by nlinarith [Nat.mul_le_mul_right k k100]
  refine ⟨hroom,by change k ≤ _; omega,?_,?_⟩
  · rw [div_le_iff₀ (sq_pos_of_pos positive)]
    push_cast
    have mul := mul_self_le_mul_self (by norm_num : (0:ℝ) ≤ 1000) lower
    nlinarith [mul_le_mul_of_nonneg_right rs (sq_nonneg γ)]
  · push_cast
    change 2*(1+2*(k:ℝ)) ≤ _
    nlinarith [mul_le_mul_of_nonneg_left lower nn,mul_le_mul_of_nonneg_left rs positive.le]

/-- At most `√D` points can carry more than `√D` units of a budget totaling at most `D`. -/
theorem heavy_square_root_count (b : V → ℕ) (D : ℕ) (budget : (∑ v, b v) ≤ D) :
    (univ.filter (fun v => D.sqrt < b v)).card ≤ D.sqrt := by
  classical
  let Z := univ.filter (fun v => D.sqrt < b v)
  have spent : Z.card*(D.sqrt+1) ≤ D := calc
    _ = ∑ _v ∈ Z, (D.sqrt+1) := by simp
    _ ≤ ∑ v ∈ Z, b v := sum_le_sum (fun v hv => (mem_filter.mp hv).2)
    _ ≤ ∑ v, b v := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
    _ ≤ _ := budget
  by_contra! h
  have bigger : (D.sqrt+1)*(D.sqrt+1) ≤ Z.card*(D.sqrt+1) := Nat.mul_le_mul_right _ h
  exact (not_le_of_gt (Nat.lt_succ_sqrt D)) (bigger.trans spent)

/-- For every fixed positive exterior order gap, every even-core boundary preparation
extends over all exterior edges for sufficiently large `D`. -/
theorem even_core_exterior_of_gap (γ : ℝ) (pos : 0 < γ) (small : γ < 1) :
    ∃ D₀ : ℕ, ∀ D ≥ D₀, ∀ (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj]
      (p : EvenCorePreparation G D), (∀ v, G.degree v ≤ D) → Fintype.card (CrossingAt G)+2 ≤ D →
      (Fintype.card U:ℝ) ≤ (1-γ)*D → Nonempty (ListEdgeColoring (exteriorGraph G) p.exteriorPalette) := by
  classical
  obtain ⟨D₀,threshold⟩ := sqrt_sparse_threshold γ pos
  refine ⟨D₀,fun D hd G _ p cap cut order => ?_⟩
  obtain ⟨room,mild,large,thin⟩ := threshold D hd
  let b (u : U) := (crossingAtOuter G u).card
  let Z := univ.filter (fun u => D.sqrt < b u)
  have few : Z.card ≤ D.sqrt := heavy_square_root_count b D (by
    change (∑ u, (crossingAtOuter G u).card) ≤ D
    rw [sum_crossingAtOuter_card]; omega)
  obtain ⟨stars⟩ := p.color_exterior_stars cap cut Z
    (fun u big => mem_filter.mpr ⟨mem_univ _,mild.trans_lt big⟩) (by omega)
  have orig (u : ↥Zᶜ) : D+1-(p.exteriorPalette u.val).card ≤ 1+D.sqrt := by
    have load : b u.val ≤ D.sqrt := Nat.le_of_not_gt (fun excess =>
      (mem_compl.mp u.property) (mem_filter.mpr ⟨mem_univ _,excess⟩))
    rw [p.exteriorPalette_card]
    change D+1-(D-b u.val) ≤ _
    omega
  have residual (u : ↥Zᶜ) : D+1-(stars.free u.val).card ≤ 1+2*D.sqrt := by
    have h := (residual_star_omissions stars).1 u
    rw [Fintype.card_fin] at h
    have := orig u
    omega
  have n : Fintype.card ↥Zᶜ ≤ Fintype.card U := by simpa only [Fintype.card_coe] using card_le_univ Zᶜ
  have nR : (Fintype.card ↥Zᶜ:ℝ) ≤ (1-γ)*(D+1:ℕ) := by
    push_cast
    have this : (Fintype.card ↥Zᶜ:ℝ) ≤ Fintype.card U := by exact_mod_cast n
    linarith
  obtain ⟨q⟩ := sparse_vertex_lists (afterStars (exteriorGraph G) Z) γ (D+1) (1+2*D.sqrt)
    (fun u => stars.free u.val) pos small large nR residual thin
  obtain ⟨f,_⟩ := stars.glue_stars q
  exact ⟨f⟩

end Conformability
