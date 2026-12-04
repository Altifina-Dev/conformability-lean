import Conformability.LabeledCutCompletion

/-! The full §6 large-family construction on an original maximum cut. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical
open private color_multiplicity color_edge_cap from Conformability.NoCenterTotal

/-- All edge and vertex colors are constructed from inequalities on the original
maximum cut and its crossing deficits. The optional reserved pair and its color
are chosen using the even-regular-component hypothesis of Theorem 2.6. -/
theorem total_at_large_family_cut :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (A U : Finset V) (D k c m t l g heavy M E : ℕ),
      let a := (A \ U).card
      let b := (Aᶜ \ U).card
      let h := U.card
      (∀ v,G.degree v ≤ D) → (∀ S,edgeCutSize G S ≤ edgeCutSize G A) →
      1 ≤ c → A.card+1=D+c → Aᶜ.card+c=D → edgeCutSize G A+m=A.card*Aᶜ.card →
      2*k ≤ D+1 → h < l → l < k → k < D+1-l → 6*h+1 < k-c → k-c ≤ m →
      (∀ u ∈ U, ((G.neighborFinset u).filter (fun v => u ∈ A ↔ v ∈ A)).card ≤ k) →
      2*t ≤ D → (∀ u ∈ U,t < D-(crossNeighbors G A u).card) → (∀ u ∉ U,D-(crossNeighbors G A u).card ≤ t) →
      (D+1)*h ≤ l*(t+1) → 0 < t+h → t+2*h < l → D+2-l < min a b →
      max a b+4*(t+h) ≤ 2*(D+1-l) → 2 ≤ M → 3 ≤ E → max a b ≤ l*(M-2) →
      Fintype.card V*D-2*edgeCutSize G A+h*(D+1) ≤ l*(E-3) →
      Fintype.card V*D < (g+1)*(heavy+1)+2*edgeCutSize G A →
      D-t+heavy+2*E+h*M+M*g+1 ≤ min a b → h*M+(t+h)*M+2*E+2*t*M+1 < min a b →
      N ≤ max a b → 5*max a b ≤ 6*(D-t-h) → (t+h+1:ℕ) ≤ η*max a b →
      (2*E+(M+2):ℕ) ≤ η*max a b →
      (∀ C : G.ConnectedComponent, Even (Fintype.card C) →
        C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η,hη,N,finish⟩ := finish_prepared_shores
  refine ⟨η,hη,N,?_⟩
  intro V _ _ G _ A U D k c m t l g heavy M E a b h cap best pos part₁ part₂ missing half lower init upper
    margin enough ins ht high low frac positive small sides big mult epos mean budget few choices room large dense rows cols conform
  obtain ⟨j,p,lj,ju,pone,reserved,F,sub,quota,target⟩ := cut_allocation G A U D k c m t l cap best pos
    part₁ part₂ missing half lower init upper margin enough ins ht high frac (by change 1<a; omega)
    (by change 1<b; omega) conform
  have twoFamilies : l ≤ D+1-j := by omega
  obtain ⟨prep⟩ := prepare_physical G A U D j p t cap low positive (by change h+(t+h) ≤ j; omega)
    (by change h+(t+h) ≤ D+1-j; omega) (by change t+h<j; omega) (by change t+h<D+1-j; omega)
    (by change D+1-j+p<a; omega) (by change j+p<b; omega) F sub quota target
  obtain ⟨res⟩ := reserve_positions G A U D j p t l prep cap low (by omega) pone (by omega) big (fun hp => by
    obtain ⟨dir,ed,isolated,full,pair⟩ := reserved hp
    exact ⟨dir.elim (fun h => Or.inl h.2) (fun h => Or.inr h.2),ed,isolated,full,pair⟩)
  let J := graph G A U D
  have co := total_cross_deficit G A D cap
  have bd := edge_budget G A U D cap
  change J.edgeFinset.card ≤ _+h*(D+1) at bd
  have total : J.edgeFinset.card ≤ l*(E-3) := by omega
  have edgeBound (r : ℕ) (lr : l ≤ r) : J.edgeFinset.card+3*r ≤ r*E := by
    have z := total.trans (Nat.mul_le_mul_right (E-3) lr)
    have eq : r*E=r*(E-3)+3*r := by
      conv_lhs => rw [show E=E-3+3 by omega]
      ring
    omega
  have mean' : max a b ≤ min j (D+1-j)*(M-2) := mean.trans
    (Nat.mul_le_mul_right (M-2) (le_min lj twoFamilies))
  obtain ⟨labels⟩ := assign_prepared_shores G A U D j p t g heavy M E prep res cap best ht high low (by omega)
    (by omega) mult mean' (edgeBound j lj) (edgeBound _ twoFamilies) few
    (by change D-t+heavy+2*E+h*M+M*g+p ≤ min a b; omega)
    (by change h*M+(t+h)*M+2*E+2*t*M+p < min a b; omega)
  let S := Aᶜ \ (U ∪ res.positions)
  let T := A \ (U ∪ res.positions)
  have sizeS := shore_after_reserve Aᶜ U res.positions
  have sizeT := shore_after_reserve A U res.positions
  rw [res.rightSize] at sizeS
  rw [res.leftSize] at sizeT
  change S.card+p=b at sizeS
  change T.card+p=a at sizeT
  apply finish G A U D j p t M E prep res labels (by omega) cap low large dense rows
    (le_trans (by exact_mod_cast (show 2*E+(M+2*p) ≤ 2*E+(M+2) by omega)) cols)
    (color_edge_cap J _ prep.first E (by omega) (edgeBound j lj))
    (color_edge_cap J _ prep.second E (by omega) (edgeBound _ twoFamilies))
  · apply color_multiplicity labels.left _ labels.leftCount (fun i z => ?_) M mult (by omega)
    · rw [Fintype.card_coe]
      have m := mean.trans (Nat.mul_le_mul_right (M-2) lj)
      change S.card ≤ _
      omega
    · rw [neg_sub_neg,abs_sub_comm]
      exact prep.first.spread i z
  · apply color_multiplicity labels.right _ labels.rightCount prep.second.spread M mult (by omega)
    rw [Fintype.card_coe]
    have m := mean.trans (Nat.mul_le_mul_right (M-2) twoFamilies)
    change T.card ≤ _
    omega

end Conformability.BipartiteAuxiliary
