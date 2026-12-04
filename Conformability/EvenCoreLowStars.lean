import Conformability.EvenCoreCompletion

/-! Low-degree stars when the even core is given through robust walks, §5.5 Step 3. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private same_filtered_card from Conformability.SparseEdgeLists

noncomputable def lowCoreVertices {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj] (D : ℕ) :=
  univ.filter (fun v => D.sqrt < D-H.degree v)

/-- Color all stars above the square-root deficiency cutoff, without an inner
order gap. This leaves an exact and even bounded-omission palette on the actual
induced graph of the high-degree vertices. -/
theorem even_core_low_stars {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (D : ℕ) (P : V → Finset (Fin (D+1))) (cap : ∀ v, H.degree v ≤ D) (budget : deficiency H D+2 ≤ D)
    (sizes : ∀ v, (P v).card = H.degree v)
    (cols : ∀ i, Even ((univ.filter (fun v => i ∈ P v)).card) ∧ (univ.filter (fun v => i ∉ P v)).card ≤ 2)
    (two : ∀ x, H.degree x = 2 → ∀ i ∈ P x, ∃ y, H.Adj x y ∧ i ∈ P y)
    (room : 12*D.sqrt+16 ≤ D+1) :
    let U := lowCoreVertices H D
    U.card ≤ D.sqrt ∧ ∃ p : ListEdgeColoring (touchingCenters H U) P,
      (∀ x : ↥Uᶜ, (p.free x.val).card = (afterStars H U).degree x ∧
        D+1-(p.free x.val).card ≤ 1+2*D.sqrt) ∧
      ∀ i, Even ((univ.filter (fun x : ↥Uᶜ => i ∈ p.free x.val)).card) ∧
        (univ.filter (fun x : ↥Uᶜ => i ∉ p.free x.val)).card ≤ 2+D.sqrt := by
  classical
  let k := D.sqrt
  let b (v : V) := D-H.degree v
  let U := lowCoreVertices H D
  have few : U.card ≤ k := heavy_square_root_count b D (by change deficiency H D ≤ D; omega)
  have mild : D.sqrt ≤ (D+1)/8 := by omega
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
  obtain ⟨exactRows,evenCols⟩ := residual_star_palettes p (fun v =>
    (sizes v).trans (by congr 1; exact Subsingleton.elim _ _))
    (fun c => (congrArg Even (same_filtered_card _ _ _)).mpr (cols c).1)
  obtain ⟨rowBd,colBd⟩ := residual_star_omissions p
  refine ⟨few,p,fun x => ⟨(exactRows x).trans (by congr 1; exact Subsingleton.elim _ _),?_⟩,fun i => ⟨?_,?_⟩⟩
  · have bx : b x.val ≤ k := Nat.le_of_not_gt (fun excess =>
      (mem_compl.mp x.property) (mem_filter.mpr ⟨mem_univ _,excess⟩))
    have h := rowBd x
    rw [Fintype.card_fin,sizes] at h
    dsimp [b] at bx
    change D+1-(p.free x.val).card ≤ 1+2*k
    omega
  · exact (congrArg Even (same_filtered_card _ _ _)).mpr (evenCols i)
  · have bound := (colBd i).trans (Nat.add_le_add_right (le_trans (same_filtered_card _ _ _).le (cols i).2) U.card)
    exact (same_filtered_card _ _ _).le.trans (bound.trans (Nat.add_le_add_left few 2))

end Conformability
