import Conformability.CutPaletteCompletion
import Conformability.PreparedVertexLabels
import Conformability.AuxiliaryEdgeBudget

/-! A complete instance of Theorem 2.6 from a nearly complete crossing cut with no exceptional vertices. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical

private theorem color_multiplicity {W : Type*} [Fintype W] {r : ℕ} (c : W → Fin r)
    (s : Fin r → ℤ) (counts : ∀ i, ((univ.filter (fun v => c v=i)).card:ℤ)=s i)
    (spread : ∀ i j, |s i-s j| ≤ 2) (M : ℕ) (two : 2 ≤ M) (many : 0 < r)
    (mean : Fintype.card W ≤ r*(M-2)) (i : Fin r) :
    (univ.filter (fun v => c v=i)).card ≤ M := by
  let m (j : Fin r) := (univ.filter (fun v => c v=j)).card
  apply magnitude_bound m (Fintype.card W) M many _ _ mean two i
  · simpa [m] using sum_card_fiberwise_eq_card_filter univ univ c
  · intro j h
    have ij := (abs_le.mp (spread j h)).2
    rw [← counts j,← counts h] at ij
    dsimp only [m]
    omega

private theorem color_edge_cap {W : Type} [Fintype W] [DecidableEq W]
    (J : SimpleGraph W) [DecidableRel J.Adj] (F : Finset (Sym2 W)) {r : ℕ} {S T : Finset W}
    (c : Balanced (part J F) r S T) (E : ℕ) (pos : 0 < r) (cap : J.edgeFinset.card+3*r ≤ r*E) (i : Fin r) :
    (colorClass c.coloring i).card ≤ E := by
  have sub : (part J F).edgeFinset ⊆ J.edgeFinset := by
    intro e he
    exact J.mem_edgeFinset.mpr ((SimpleGraph.edgeSet_mono (part_le J F)) ((part J F).mem_edgeFinset.mp he))
  exact Nat.le_of_mul_le_mul_left ((c.classSize i).trans ((Nat.add_le_add_right (card_le_card sub) _).trans cap)) pos

/-- An end-to-end total-coloring theorem under §6's no-exception hypothesis. The
assumptions use only the original graph and numerical cut, degree, palette-family,
and size bounds. No allocation, matching, vertex coloring or partial coloring is supplied. -/
theorem total_without_centers :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
      (A : Finset (Fin n)) (D k c m t M E : ℕ),
      (∀ u, G.degree u ≤ D) → 1 ≤ c → A.card+1 = D+c → Aᶜ.card+c = D →
      edgeCutSize G A+m = A.card*Aᶜ.card → 2*k ≤ D+1 → k ≤ m+c →
      0 < t → (∀ u, D-(crossNeighbors G A u).card ≤ t) → t+1 < k →
      D+2-k < A.card → k < Aᶜ.card →
      2 ≤ M → 3 ≤ E → max A.card Aᶜ.card ≤ (k-1)*(M-2) →
      n*D-2*edgeCutSize G A ≤ (k-1)*(E-3) →
      t*M+2*E+2*t*M < min A.card Aᶜ.card →
      N ≤ max A.card Aᶜ.card → 5*max A.card Aᶜ.card ≤ 6*(D-t) →
      (t:ℝ)+1 ≤ η*(max A.card Aᶜ.card:ℕ) → ((2*E+M:ℕ):ℝ) ≤ η*(max A.card Aᶜ.card:ℕ) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η,hη,N,finish⟩ := complete_cut_palettes
  refine ⟨η,hη,N,?_⟩
  intro n G _ A D k c m t M E cap cpos partA partB missing half enough positive small palette
    sizeA sizeB two three mean edgeBudget room large dense rows cols
  obtain ⟨j,hj,⟨p⟩⟩ := prepare_without_centers G A D k c m t cap cpos partA partB missing
    half enough positive small palette sizeA sizeB
  let J := graph G A ∅ D
  let q := D+1-j
  have one : 0 < j := by omega
  have both : 0 < q := by dsimp [q]; omega
  have cap₁ : k-1 ≤ j := by omega
  have cap₂ : k-1 ≤ q := by dsimp [q]; omega
  have mean₁ := (le_max_right A.card Aᶜ.card).trans (mean.trans (Nat.mul_le_mul_right _ cap₁))
  have mean₂ := (le_max_left A.card Aᶜ.card).trans (mean.trans (Nat.mul_le_mul_right _ cap₂))
  have budget (r : ℕ) (hr : k-1 ≤ r) : J.edgeFinset.card+3*r ≤ r*E := by
    have count := internal_private_count G A D cap
    have identity := total_cross_deficit G A D cap
    rw [Fintype.card_fin] at identity
    have num : J.edgeFinset.card ≤ n*D-2*edgeCutSize G A := by
      change J.edgeFinset.card ≤ _ at count
      omega
    have h := (num.trans edgeBudget).trans (Nat.mul_le_mul_right (E-3) hr)
    have eq : r*(E-3)+3*r = r*E := by rw [Nat.mul_comm 3 r,← Nat.mul_add]; congr 1; omega
    omega
  have b₁ := budget j cap₁
  have b₂ := budget q cap₂
  obtain ⟨⟨left,cL,safeL⟩,⟨right,cR,safeR⟩⟩ := label_without_centers G A D j t M E cap small p one both two
    mean₁ mean₂ b₁ b₂ (room.trans_le (min_le_right _ _)) (room.trans_le (min_le_left _ _))
  let inc : Fin n ↪ Vertex G D := Function.Embedding.inl
  let L := A.map inc
  let R := Aᶜ.map inc
  have countL (i) : ((univ.filter (fun v => left v=i)).card:ℤ) = -demand p.first.coloring L R i :=
    by simpa [L,R,inc] using cL i
  have countR (i) : ((univ.filter (fun v => right v=i)).card:ℤ) = demand p.second.coloring L R i :=
    by simpa [L,R,inc] using cR i
  have spreadL (i j) : |(-demand p.first.coloring L R i)-(-demand p.first.coloring L R j)| ≤ 2 := by
    rw [neg_sub_neg,abs_sub_comm]
    simpa [L,R,inc] using p.first.spread i j
  have spreadR (i j) : |demand p.second.coloring L R i-demand p.second.coloring L R j| ≤ 2 := by
    simpa [L,R,inc] using p.second.spread i j
  have sizeSet (S : Finset (Fin n)) : Fintype.card (S : Set (Fin n)) = S.card := by
    calc
      _ = Fintype.card S := Fintype.card_congr (show (S : Set (Fin n)) ≃ S from Equiv.refl _)
      _ = _ := Fintype.card_coe S
  exact finish G A D j q t M E p.edges p.first.coloring p.second.coloring left right (by dsimp [q]; omega)
    cap small large dense rows cols safeL safeR countL countR (color_edge_cap J _ p.first E one b₁)
    (color_edge_cap J _ p.second E both b₂)
    (color_multiplicity left _ countL spreadL M two one (by rw [sizeSet]; exact mean₁))
    (color_multiplicity right _ countR spreadR M two both (by rw [sizeSet]; exact mean₂))

end Conformability.BipartiteAuxiliary
