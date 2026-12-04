import Conformability.UpperBaseMargin
import Conformability.MeasuredAllocation

/-! The complete signed allocation in the case without exceptional vertices, including parity. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- With no exceptional vertices, the near-bipartite cut hypotheses suffice to construct
the required actual edge subset. Decreasing the first family by at most one makes the
ordinary signed target even in the rigid parity case. -/
theorem allocate_without_centers (A : Finset V) (D k c m : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (pos : 1 ≤ c) (part₁ : A.card+1 = D+c) (part₂ : Aᶜ.card+c = D)
    (missing : edgeCutSize G A+m = A.card*Aᶜ.card) (half : 2*k ≤ D+1)
    (room : k ≤ m+c) (palette : 1 ≤ k) :
    ∃ k' : ℕ, (k'=k ∨ k'=k-1) ∧
      ∃ F ⊆ (graph G A ∅ D).edgeFinset, (∑ e ∈ F, signedEdge (sign G A ∅ D) e) =
        (Aᶜ.card:ℤ)+k'*((A.card:ℤ)-Aᶜ.card) := by
  let J := graph G A ∅ D
  let w := sign G A ∅ D
  let a : ℤ := A.card
  let b : ℤ := Aᶜ.card
  let t (j : ℕ) : ℤ := b+j*(a-b)
  have da : a+1 = D+(c:ℤ) := by dsimp [a]; exact_mod_cast part₁
  have db : b+c = (D:ℤ) := by dsimp [b]; exact_mod_cast part₂
  have d : 0 ≤ a-b := by omega
  have odd : (a-b)%2 = 1 := by omega
  have bpos : 0 ≤ b := by dsimp [b]; positivity
  have lower (j : ℕ) : 0 ≤ t j := add_nonneg bpos (mul_nonneg (by positivity) d)
  have alt : t (k-1) = t k - (a-b) := by
    dsimp [t]
    rw [Int.natCast_sub palette, Nat.cast_one,sub_mul,one_mul]
    omega
  obtain ⟨j,hj,hpar,le⟩ : ∃ j : ℕ, (j=k ∨ j=k-1) ∧ (t j)%2=0 ∧ t j ≤ t k := by
    by_cases even : (t k)%2=0
    · exact ⟨k,Or.inl rfl,even,le_rfl⟩
    · exact ⟨k-1,Or.inr rfl,by rw [alt]; omega,by rw [alt]; omega⟩
  let C : Finset (Vertex G D) := ∅
  let S : Finset (Sym2 (Vertex G D)) := ∅
  have chosen : S ⊆ inner J C := empty_subset _
  have bound := sign_bounds G A ∅ D
  have cz : ∀ u ∈ C, w u = 0 := by simp [C]
  have deg : ∀ u ∈ C, J.degree u = D+1 := by simp [C]
  have cap₁ : C.card ≤ j := by simp [C]
  have cap₂ : j+C.card ≤ D+1 := by simp only [C,card_empty,add_zero]; omega
  have neut : ∀ u ∈ C, ∃ e ∈ free J C u, signedEdge w e = 0 := by simp [C]
  let st := exceptionalStar J C S chosen w bound cz (D+1) j deg cap₁ cap₂ neut
  let L : ℤ := (∑ u : C, (st u).lower) - (bucket J C w (-1)).card
  let H : ℤ := (∑ u : C, (st u).upper) + (bucket J C w 1).card
  have lzero : (∑ u : C, (st u).lower) = 0 := by apply sum_eq_zero; intro u _; exact (notMem_empty _ u.property).elim
  have hzero : (∑ u : C, (st u).upper) = 0 := by apply sum_eq_zero; intro u _; exact (notMem_empty _ u.property).elim
  let B := upperBase G A ∅ D
  have base := upperBase_margin G A ∅ D k c m cap pos part₁ part₂ missing half
  simp only [sdiff_empty] at base
  have top : t k ≤ ∑ e ∈ B, signedEdge w e := by
    change t k + ((m:ℤ)-((k:ℤ)-c)) ≤ ∑ e ∈ B, signedEdge w e at base
    omega
  have fixed : B ∩ inner J C = S := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    obtain ⟨⟨x,y⟩,rfl⟩ := Sym2.mk_surjective e
    exact notMem_empty x ((mem_filter.mp (mem_inter.mp he).2).2
      (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))))
  have degrees : ∀ u ∈ C, (J.incidenceFinset u ∩ B).card = j := by simp [C]
  have upper := (bounds_of_allocation J C S chosen w bound cz (D+1) j deg cap₁ cap₂ neut
    B (upperBase_subset G A ∅ D) fixed degrees).2
  change (∑ e ∈ B, signedEdge w e) ≤ H + 2*(bucket J C w 2).card at upper
  have lo : L ≤ 0 := by dsimp only [L]; omega
  have hi : 0 ≤ H := by dsimp only [H]; omega
  have par : L < H ∨ (t j-L)%2=0 := by omega
  have above := lower j
  obtain ⟨F,sub,_,_,weight⟩ := allocate_signed_edges J C S chosen w bound cz (D+1) j deg cap₁ cap₂ neut
    (t j) ⟨by change L-2*(bucket J C w (-2)).card ≤ t j; omega,le.trans (top.trans upper),par⟩
  exact ⟨j,hj,F,sub,weight⟩

end Conformability.BipartiteAuxiliary
