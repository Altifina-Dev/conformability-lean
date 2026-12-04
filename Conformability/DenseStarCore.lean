import Conformability.FinitePaletteCompletion
import Conformability.EvenExteriorCompletion
import Conformability.Walks

/-! Completing the inner palettes of an even core after its low-degree stars. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private same_filtered_card from Conformability.SparseEdgeLists

private theorem dense_after_stars_walks {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V)
    [DecidableRel H.Adj] {D k : ℕ} {γ : ℝ} (pos : 0 < γ) (small : γ < 1)
    (order : (Fintype.card V:ℝ) ≤ (2-γ)*D) (minimum : D ≤ H.minDegree+2*k)
    (room : 12*k+16 ≤ D+1) (tiny : 2*((1+2*k:ℕ):ℝ) ≤ γ*(D+1:ℕ)/100) (u v : V) :
    (γ/16)*(Fintype.card V:ℝ)^2 ≤ ((H.finsetWalkLength 3 u v).card:ℝ) := by
  have δ : (D:ℝ)/2 ≤ H.minDegree := by
    rw [div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    exact_mod_cast (show D ≤ H.minDegree*2 by omega)
  have m : (D:ℝ) ≤ H.minDegree+2*(k:ℝ) := by exact_mod_cast minimum
  have t : 2*(1+2*(k:ℝ)) ≤ γ*((D:ℝ)+1)/100 := by exact_mod_cast tiny
  have dn : (0:ℝ) ≤ D := by positivity
  have gap : γ*D/2 ≤ 2*(H.minDegree:ℝ)-Fintype.card V := by nlinarith
  have nonneg : 0 ≤ (2*(H.minDegree:ℝ)-Fintype.card V) := le_trans (by positivity) gap
  have natural : Fintype.card V ≤ 2*H.minDegree := by exact_mod_cast (sub_nonneg.mp nonneg)
  have count := three_walks_lower_bound H u v
  have countR : (H.minDegree:ℝ)*(2*(H.minDegree:ℝ)-Fintype.card V) ≤
      ((H.finsetWalkLength 3 u v).card:ℝ) := by
    have h : ((H.minDegree*(2*H.minDegree-Fintype.card V):ℕ):ℝ) ≤
        ((H.finsetWalkLength 3 u v).card:ℝ) := by exact_mod_cast count
    push_cast [Nat.cast_sub natural] at h
    exact h
  have nbd : (Fintype.card V:ℝ) ≤ 2*D := by nlinarith [mul_nonneg pos.le dn]
  have square := mul_self_le_mul_self (show (0:ℝ) ≤ Fintype.card V by positivity) nbd
  have scale := mul_le_mul δ gap (show (0:ℝ) ≤ γ*D/2 by positivity) (show (0:ℝ) ≤ H.minDegree by positivity)
  nlinarith [mul_le_mul_of_nonneg_left square pos.le]

set_option maxHeartbeats 800000 in
/-- In the order-gap case of Lemma 5.3, the only local check is at a vertex of
degree two. All larger-degree vertices see every color at a neighbor automatically. -/
theorem dense_even_palette_completion (γ : ℝ) (pos : 0 < γ) (small : γ < 1) :
    ∃ D₀ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (D : ℕ) (P : V → Finset (Fin (D+1))), D₀ ≤ D → D+1 ≤ Fintype.card V →
      (Fintype.card V:ℝ) ≤ (2-γ)*D → (∀ v, H.degree v ≤ D) → deficiency H D+2 ≤ D →
      (∀ v, (P v).card = H.degree v) → (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card) ∧
        (univ.filter (fun v => i ∉ P v)).card ≤ 2) →
      (∀ x, H.degree x = 2 → ∀ i ∈ P x, ∃ y, H.Adj x y ∧ i ∈ P y) →
      ∃ f : H.lineGraph.Coloring (Fin (D+1)), Overfull.Realizes H (fun x => (P x : Set _)) f := by
  classical
  obtain ⟨η,hη,N,finish⟩ := ordinary_palette_on_fintypes (γ/16) (by positivity) 3 (by decide) (by decide)
  obtain ⟨Dγ,hγ⟩ := sqrt_sparse_threshold γ pos
  obtain ⟨Dη,tol⟩ := sqrt_sparse_threshold η hη
  refine ⟨max (max Dγ Dη) (2*N),?_⟩
  intro V _ H _ D P big large order cap budget sizes cols two
  let k := D.sqrt
  let b (v : V) := D-H.degree v
  let U := univ.filter (fun v : V => k < b v)
  obtain ⟨room,mild,_,tiny⟩ := hγ D ((le_max_left _ _).trans ((le_max_left _ _).trans big))
  obtain ⟨_,_,_,tolerance⟩ := tol D ((le_max_right _ _).trans ((le_max_left _ _).trans big))
  have few : U.card ≤ k := heavy_square_root_count b D (by change deficiency H D ≤ D; omega)
  have req : StarPaletteHypotheses H P b U := by
    refine ⟨fun x => ?_,fun x => ?_,?_,fun c => ?_,fun x hx => ?_,?_,?_⟩
    · rw [sizes]; exact le_of_eq (by congr 1; exact Subsingleton.elim _ _)
    · rw [sizes,Fintype.card_fin]; change D+1-H.degree x ≤ 1+(D-H.degree x)
      have := cap x
      omega
    · rw [Fintype.card_fin]; change deficiency H D+3 ≤ _; omega
    · rw [Fintype.card_fin]
      have align : (@filter _ (fun v => c ∉ P v) _ univ).card ≤ 2 := (cols c).2
      calc
        _ = _ := congrArg Finset.card (filter_congr_decidable _ _ _)
        _ ≤ 2 := align
        _ ≤ _ := by omega
    · exact mem_filter.mpr ⟨mem_univ _,mild.trans_lt (by simpa only [Fintype.card_fin] using hx)⟩
    · rw [Fintype.card_fin]; change 12*k+16 ≤ D+1 at room; omega
    intro x _ _ i hi
    by_cases tight : H.degree x = 2
    · exact two x tight i hi
    have ind : b x ≤ deficiency H D := single_le_sum (f := b) (fun _ _ => Nat.zero_le _) (mem_univ _)
    have dx : 2 < H.degree x := by dsimp [b] at ind; omega
    by_contra! no
    have sub : H.neighborFinset x ⊆ univ.filter (fun v => i ∉ P v) := fun y hy =>
      mem_filter.mpr ⟨mem_univ _,no y ((H.mem_neighborFinset x y).mp hy)⟩
    have cnt := (card_le_card sub).trans (cols i).2
    rw [H.card_neighborFinset_eq_degree] at cnt
    omega
  obtain ⟨p⟩ := color_edges_touching_centers req
  have sz (v : V) : (P v).card = @SimpleGraph.degree V H v _ := sizes v
  have orig (x : ↥Uᶜ) : D+1-(P x.val).card ≤ 1+k := by
    have bx : b x.val ≤ k := Nat.le_of_not_gt (fun excess =>
      (mem_compl.mp x.property) (mem_filter.mpr ⟨mem_univ _,excess⟩))
    rw [sizes]; dsimp [b] at bx; omega
  obtain ⟨exactRows,evenCols⟩ := residual_star_palettes p (fun v => (sz v).trans (by congr 1; exact Subsingleton.elim _ _))
    (fun c => (congrArg Even (same_filtered_card _ _ _)).mpr (cols c).1)
  obtain ⟨rowBd,colBd⟩ := residual_star_omissions p
  let K := afterStars H U
  let n := Fintype.card ↥Uᶜ
  have card : n = Fintype.card V-U.card := by rw [show n = Fintype.card ↥Uᶜ from rfl,Fintype.card_coe,card_compl]
  have n0 : D+1 ≤ n+k := by omega
  have kroom : 12*k+16 ≤ D+1 := room
  have nPos : 0 < n := by omega
  have : Nonempty ↥Uᶜ := Fintype.card_pos_iff.mp nPos
  have ncap : n ≤ Fintype.card V := by omega
  have nR : (n:ℝ) ≤ (2-γ)*D := le_trans (by exact_mod_cast ncap) order
  have afterRow (x : ↥Uᶜ) : D+1-(p.free x.val).card ≤ 1+2*k := by
    have h := rowBd x
    rw [Fintype.card_fin] at h
    have := orig x
    omega
  have rowDegree (x : ↥Uᶜ) : (p.free x.val).card = K.degree x :=
    (exactRows x).trans (by first | rfl | congr 1; exact Subsingleton.elim _ _)
  have δ : D ≤ K.minDegree+2*k := by
    have bound := K.le_minDegree_of_forall_le_degree (D-2*k) (fun x => by
      have h := afterRow x
      rw [rowDegree] at h
      omega)
    omega
  have eta : ((1+2*k:ℕ):ℝ) ≤ η*n := by
    have nbound : D+1 ≤ 2*n := by omega
    have rn : ((D:ℝ)+1) ≤ 2*n := by exact_mod_cast nbound
    push_cast at tolerance ⊢
    change 2*(1+2*(k:ℝ)) ≤ η*((D:ℝ)+1)/100 at tolerance
    nlinarith [mul_le_mul_of_nonneg_left rn hη.le]
  have kpos : 1 ≤ k := by
    change 1 ≤ D.sqrt
    apply Nat.le_sqrt'.mpr
    omega
  obtain ⟨f,realizes⟩ := finish K (fun x => p.free x.val) (by simp) (by change N ≤ n; omega) rowDegree
    (fun x => by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast afterRow x) eta) (by
      intro i
      refine ⟨(congrArg Even (same_filtered_card _ _ _)).mpr (evenCols i),?_⟩
      have bound := (colBd i).trans (Nat.add_le_add_right (le_trans (same_filtered_card _ _ _).le (cols i).2) U.card)
      have localBd : (univ.filter (fun x : ↥Uᶜ => i ∉ p.free x.val)).card ≤ 2+U.card :=
        (same_filtered_card _ _ _).le.trans bound
      have num : (univ.filter (fun x : ↥Uᶜ => i ∉ p.free x.val)).card ≤ 1+2*k := by omega
      exact le_trans (by exact_mod_cast num) eta) (by
        intro x y
        simpa using dense_after_stars_walks K pos small nR δ kroom tiny x y)
  let q := ListEdgeColoring.ofLineGraph f (fun x y (xy : K.Adj x y) =>
    (realizes x _).mpr ⟨⟨s(x,y),xy⟩,Sym2.mem_mk_left _ _,rfl⟩)
  obtain ⟨full,_⟩ := p.glue_stars q
  exact full.realizes (fun v => (sz v).trans (by congr 1; exact Subsingleton.elim _ _))

end Conformability
