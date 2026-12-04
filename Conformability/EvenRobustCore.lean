import Conformability.EvenCoreLowStars

/-! Completing small-deficiency even cores when their high-degree vertices supply walks. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical
open private same_filtered_card from Conformability.SparseEdgeLists
open private splitDegree from Conformability.OddCorePreparation

/-- In the robust case the inner order can approach twice the maximum degree.
Only the actual induced graph left by the colored stars needs the walk condition. -/
theorem even_palette_of_residual_walks (b : ℝ) (positive : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ D₀ : ℕ, ∀ {V : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
      (D : ℕ) (P : V → Finset (Fin (D+1))), D₀ ≤ D → D+1 ≤ Fintype.card V →
      (∀ v, H.degree v ≤ D) → deficiency H D+2 ≤ D →
      (∀ v, (P v).card = H.degree v) → (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card) ∧
        (univ.filter (fun v => i ∉ P v)).card ≤ 2) →
      (∀ x, H.degree x = 2 → ∀ i ∈ P x, ∃ y, H.Adj x y ∧ i ∈ P y) →
      (let U := lowCoreVertices H D
       ∀ x y : ↥Uᶜ, b*(Fintype.card ↥Uᶜ:ℝ)^(ℓ-1) ≤ (((afterStars H U).finsetWalkLength ℓ x y).card:ℝ)) →
      Nonempty (ListEdgeColoring H P) := by
  classical
  obtain ⟨η,hη,N,finish⟩ := ordinary_palette_on_fintypes b positive ℓ odd len
  obtain ⟨Dη,tol⟩ := sqrt_sparse_threshold η hη
  refine ⟨max Dη (2*N),?_⟩
  intro V _ H _ D P big large cap budget sizes cols two walks
  let k := D.sqrt
  let U := lowCoreVertices H D
  let K := afterStars H U
  let n := Fintype.card ↥Uᶜ
  obtain ⟨room,_,_,tolerance⟩ := tol D (by omega)
  obtain ⟨few,p,rows,columns⟩ := even_core_low_stars H D P cap budget sizes cols two room
  have light : U.card ≤ k := few
  have card : n = Fintype.card V-U.card := by rw [show n = Fintype.card ↥Uᶜ from rfl,Fintype.card_coe,card_compl]
  have kroom : 12*k+16 ≤ D+1 := room
  have nbound : D+1 ≤ 2*n := by omega
  have nbig : N ≤ n := by omega
  have eta : ((1+2*k:ℕ):ℝ) ≤ η*n := by
    have rn : ((D:ℝ)+1) ≤ 2*n := by exact_mod_cast nbound
    push_cast at tolerance ⊢
    change 2*(1+2*(k:ℝ)) ≤ η*((D:ℝ)+1)/100 at tolerance
    nlinarith [mul_le_mul_of_nonneg_left rn hη.le]
  have kpos : 1 ≤ k := by
    change 1 ≤ D.sqrt
    apply Nat.le_sqrt'.mpr
    omega
  obtain ⟨f,realizes⟩ := finish K (fun x => p.free x.val) (by simp) nbig
    (fun x => (rows x).1)
    (fun x => by rw [Fintype.card_fin]; exact le_trans (by exact_mod_cast (rows x).2) eta)
    (fun c => by
      refine ⟨(congrArg Even (same_filtered_card _ _ _)).mpr (columns c).1,?_⟩
      have h : (univ.filter (fun x : ↥Uᶜ => c ∉ p.free x.val)).card ≤ 2+k :=
        (same_filtered_card _ _ _).le.trans (columns c).2
      have h' : (univ.filter (fun x : ↥Uᶜ => c ∉ p.free x.val)).card ≤ 1+2*k := by omega
      exact le_trans (by exact_mod_cast h') eta) walks
  let q := ListEdgeColoring.ofLineGraph f (fun x y (xy : K.Adj x y) =>
    (realizes x _).mpr ⟨⟨s(x,y),xy⟩,Sym2.mem_mk_left _ _,rfl⟩)
  obtain ⟨full,_⟩ := p.glue_stars q
  exact ⟨full⟩

/-- One-core Step 3 for even order, with the walk condition on the surviving
high-degree vertices. Thresholds are uniform in the core and exterior types. -/
theorem even_core_total_of_residual_walks (b γ : ℝ) (pos : 0 < b) (pos' : 0 < γ) (small : γ < 1)
    (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ D₀ : ℕ, ∀ {S U : Type*} [Fintype S] [Fintype U], ∀ D ≥ D₀, ∀ (G : SimpleGraph (S ⊕ U)) [DecidableRel G.Adj],
      (∀ v, G.degree v ≤ D) → Fintype.card S + Fintype.card U + 1 ≤ 2*D →
      D+1 ≤ Fintype.card S → Even (Fintype.card S) → Conformable (shoreGraph G) D →
      Fintype.card S + deficiency (shoreGraph G) D ≤ 2*(D+1) →
      deficiency (shoreGraph G) D + 2 ≤ D → Fintype.card (CrossingAt G)+2 ≤ D →
      (Fintype.card S + deficiency (shoreGraph G) D = 2*(D+1) →
        D+1 ≤ 2*deficiency (shoreGraph G) D → ∀ u,
        (univ.filter (fun e : CoreBoundaryEdge G D => boundaryOuter e = some u)).card ≠
          Fintype.card (CoreBoundaryEdge G D)) →
      (Even D → ∀ a z : Fin (D+1), a ≠ z → ¬ Occurs (subdividedClique a z) (shoreGraph G)) →
      (Fintype.card U:ℝ) ≤ (1-γ)*D →
      (let L := lowCoreVertices (shoreGraph G) D
       ∀ x y : ↥Lᶜ, b*(Fintype.card ↥Lᶜ:ℝ)^(ℓ-1) ≤ (((afterStars (shoreGraph G) L).finsetWalkLength ℓ x y).card:ℝ)) →
      Nonempty (TotalColoring G (D+1)) := by
  classical
  obtain ⟨N,inner⟩ := even_palette_of_residual_walks b pos ℓ odd len
  obtain ⟨N',outer⟩ := uniform_even_core_exterior_of_gap γ pos' small
  refine ⟨max (max N N') 6,?_⟩
  intro S U _ _ D big G _ cap order large even conf room budget cut noStar excluded extGap walks
  obtain ⟨p,two⟩ := even_inner_preparation G D cap order large even (by omega) conf room budget cut noStar excluded
  obtain ⟨exactRows,cols⟩ := p.palette_counts cap even
  have jcap (s : S) : (shoreGraph G).degree s ≤ D := by
    have := splitDegree G s
    have := cap (.inl s)
    omega
  obtain ⟨f⟩ := inner (shoreGraph G) D p.palette (by omega) large jcap budget (fun s => (exactRows s).1) cols two walks
  obtain ⟨g⟩ := outer D (by omega) G p cap cut extGap
  exact p.complete f g

end Conformability
