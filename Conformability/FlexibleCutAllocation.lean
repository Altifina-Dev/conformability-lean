import Conformability.UpperCutAllocation
import Conformability.LowerCutAllocation
import Conformability.LocalFlexibility
import Conformability.MeasuredAllocation

/-! The exact signed target on the physical auxiliary graph in the flexible case of §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem flexible_cut_allocation (A U : Finset V) (D k c m t : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (best : ∀ S, edgeCutSize G S ≤ edgeCutSize G A)
    (pos : 1 ≤ c) (part₁ : A.card+1 = D+c) (part₂ : Aᶜ.card+c = D)
    (missing : edgeCutSize G A+m=A.card*Aᶜ.card) (half : 2*k ≤ D+1)
    (largeFamilies : k+U.card ≤ D) (largeFirst : U.card+1 ≤ k)
    (margin : 6*U.card+1 < k-c) (enough : k-c ≤ m)
    (inside : ∀ x ∈ U, ((G.neighborFinset x).filter (fun v => x ∈ A ↔ v ∈ A)).card ≤ k)
    (ht : 2*t ≤ D) (high : ∀ u ∈ U, t < D-(crossNeighbors G A u).card)
    (frac₁ : (D+1)*U.card ≤ k*(t+1)) (frac₂ : (D+1)*U.card ≤ (D+1-k)*(t+1))
    (largeA : 1 < (A \ U).card) (largeB : 1 < (Aᶜ \ U).card)
    (flex : (∃ x ∈ U, ∃ y ∉ U, G.Adj x y) ∨ ∃ y ∉ U, G.degree y < D) :
    let J := graph G A U D
    let C := exceptional G U D
    ∃ F ⊆ J.edgeFinset, (∀ u ∈ C, (J.incidenceFinset u ∩ F).card=k) ∧
      (∑ e ∈ F, signedEdge (sign G A U D) e) =
        ((Aᶜ \ U).card:ℤ)+k*(((A \ U).card:ℤ)-(Aᶜ \ U).card) := by
  intro J C
  let sg := sign G A U D
  let w := signedEdge sg
  let target : ℤ := ((Aᶜ \ U).card:ℤ)+k*(((A \ U).card:ℤ)-(Aᶜ \ U).card)
  have qc : C.card=U.card := card_map _
  have K₁ : C.card < k := by omega
  have K₂ : k+C.card < D+1 := by omega
  obtain ⟨z,H,subH,fixH,degH,hH⟩ := exists_upper_cut_allocation G A U D k c m cap pos part₁ part₂
    missing half largeFamilies largeFirst margin enough inside
  let S := fixedFirst G A U D z
  have chosen : S ⊆ inner J C := filter_subset _ _
  obtain ⟨L,subL,fixL,degL,hL⟩ := exists_lower_cut_allocation G A U D t k cap best ht high (by omega)
    (by omega) frac₁ frac₂ largeA largeB S chosen
  let s := exceptionalStar J C S chosen sg (sign_bounds G A U D) (exceptional_sign G A U D)
    (D+1) k (exceptional_degree G A U D cap) K₁.le K₂.le (neutral_edges G A U D)
  let a := (∑ u : C,(s u).lower)-(bucket J C sg (-1)).card
  let b := (∑ u : C,(s u).upper)+(bucket J C sg 1).card
  have bracket := bounds_of_allocation J C S chosen sg (sign_bounds G A U D) (exceptional_sign G A U D)
    (D+1) k (exceptional_degree G A U D cap) K₁.le K₂.le (neutral_edges G A U D)
  have lo := (bracket L subL fixL degL).1
  have hi := (bracket H subH fixH degH).2
  change a-2*(bucket J C sg (-2)).card ≤ ∑ e ∈ L,w e at lo
  change (∑ e ∈ H,w e) ≤ b+2*(bucket J C sg 2).card at hi
  change target ≤ ∑ e ∈ H,w e at hH
  have low : (∑ e ∈ L,w e) ≤ target := by
    dsimp only [target]
    change (∑ e ∈ L,w e) < _ at hL
    omega
  have separated : a < b := by
    rcases flex with ⟨x,hx,y,hy,adj⟩|⟨y,hy,defy⟩
    · have flexible := flexible_center J C S chosen sg (sign_bounds G A U D) (exceptional_sign G A U D)
        (D+1) k (exceptional_degree G A U D cap) K₁ K₂ (neutral_edges G A U D)
        (witness := ⟨.inl x,mem_map.mpr ⟨x,hx,rfl⟩,.inl y,⟨adj,Or.inl hx⟩,by simp [sg,sign,hy]; split <;> decide⟩)
      change (∑ u : C,(s u).lower)<∑ u : C,(s u).upper at flexible
      dsimp only [a,b]
      omega
    · let leaf : Leaf G D := ⟨y,⟨0,by omega⟩⟩
      let e : Sym2 (Vertex G D) := s(Sum.inl y,Sum.inr (Sum.inr leaf))
      have actual : e ∈ ordinary J C := by
        refine mem_filter.mpr ⟨J.mem_edgeFinset.mpr (show leaf.1=y from rfl),?_⟩
        apply Finset.disjoint_left.mpr
        intro v hv hC
        rcases Sym2.mem_iff.mp (Sym2.mem_toFinset.mp hv) with rfl|rfl
        · exact hy (by simpa [C,exceptional] using hC)
        · simp [C,exceptional] at hC
      have order := sum_le_sum (s := (univ : Finset C)) (fun u _ => (s u).lower_le_upper)
      dsimp only [a,b]
      by_cases sh : y ∈ A
      · have positive : e ∈ bucket J C sg 1 := mem_filter.mpr ⟨actual,by simp [e,sg,signedEdge,sign,hy,sh]⟩
        have := card_pos.mpr ⟨e,positive⟩
        omega
      · have negative : e ∈ bucket J C sg (-1) := mem_filter.mpr ⟨actual,by simp [e,sg,signedEdge,sign,hy,sh]⟩
        have := card_pos.mpr ⟨e,negative⟩
        omega
  obtain ⟨F,sub,_,degrees,weight⟩ := allocate_signed_edges J C S chosen sg (sign_bounds G A U D)
    (exceptional_sign G A U D) (D+1) k (exceptional_degree G A U D cap) K₁.le K₂.le (neutral_edges G A U D)
    target ⟨lo.trans low,hH.trans hi,Or.inl separated⟩
  exact ⟨F,sub,degrees,weight⟩

end Conformability.BipartiteAuxiliary
