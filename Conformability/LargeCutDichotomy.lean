import Conformability.LargeFamilyCutTotal
import Conformability.InitialCutFamilies
import Conformability.LargeCutScale

/-! Full-order §6 reduction to a maximum cut with fewer than D/100 missing edges. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

/-- Every sufficiently dense cut at order 2D−1 gives a total coloring, or a
maximum cut of sizes D and D−1 missing fewer than D/100 crossing pairs. -/
theorem large_cut_or_small_missing :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (D : ℕ), N ≤ D →
      (∀ v,G.degree v ≤ D) → Fintype.card V+1=2*D →
      (∃ S : Finset V,(1-δ)*(D:ℝ)^2 ≤ edgeCutSize G S) →
      (∀ C : G.ConnectedComponent, Even (Fintype.card C) →
        C.toSimpleGraph.IsRegularOfDegree D → Conformable C.toSimpleGraph D) →
      Nonempty (TotalColoring G (D+1)) ∨ ∃ (A : Finset V) (m : ℕ),
        (∀ S,edgeCutSize G S ≤ edgeCutSize G A) ∧ A.card=D ∧ Aᶜ.card+1=D ∧
        edgeCutSize G A+m=A.card*Aᶜ.card ∧ 100*(m+1)<D := by
  obtain ⟨η,hη,N,finish⟩ := total_at_large_family_cut
  obtain ⟨δ,hδ,N₀,scale⟩ := large_cut_scale η hη
  refine ⟨δ,hδ,max N₀ (2*N),?_⟩
  intro V _ _ G _ D hd cap order given conform
  obtain ⟨z,zpos,big,rho,csmall,msmall⟩ := scale D ((le_max_left _ _).trans hd)
  obtain ⟨A,c,m,best,pos,first,second,missing,cBound,defBound⟩ := full_order_maximum_cut G D cap order δ given
  have cz : c ≤ z := by exact_mod_cast cBound.trans csmall
  have deficit : Fintype.card V*D-2*edgeCutSize G A ≤ z*z := by
    have v := defBound.trans msmall
    rw [sq (z:ℝ)] at v
    exact_mod_cast v
  let k := min ((D+1)/2) (m+1)
  obtain ⟨half,enough,inner,gap⟩ := initial_family_bounds G A D c m cap best pos first second missing (by omega)
  by_cases small : 100*(m+1)<D
  · have g := gap (by omega)
    exact Or.inr ⟨A,m,best,g.2.1,g.2.2.1,missing,small⟩
  left
  change 2*k ≤ D+1 at half
  change k-c ≤ m at enough
  have kbd : D ≤ 100*k := by dsimp [k]; omega
  let t := 10000000*z
  let l := D/256
  let U := univ.filter (fun v => t<D-(crossNeighbors G A v).card)
  let h := U.card
  let a := (A \ U).card
  let b := (Aᶜ \ U).card
  have hcost := exceptional_count G A D t cap
  change (t+1)*h+2*edgeCutSize G A ≤ _ at hcost
  have hc : (t+1)*h ≤ z*z := by omega
  have hz : h ≤ z := by
    by_contra! no
    have q := Nat.mul_le_mul (by dsimp [t]; omega : z+1 ≤ t+1) (by omega : z+1 ≤ h)
    nlinarith only [hc,q]
  have sa : A.card ≤ a+h := card_le_card_sdiff_add_card
  have sb : Aᶜ.card ≤ b+h := card_le_card_sdiff_add_card
  have al : a ≤ A.card := card_le_card sdiff_subset
  have bl : b ≤ Aᶜ.card := card_le_card sdiff_subset
  have low : D ≤ min a b+2*z := by omega
  have high : max a b ≤ D+z := by omega
  have large : N ≤ max a b := by omega
  have Dbound : D+1 ≤ 257*l := by dsimp [l]; omega
  have zD : z*z ≤ z*(D+1) := Nat.mul_le_mul_left z (by omega)
  have hD : h*(D+1) ≤ z*(D+1) := Nat.mul_le_mul_right (D+1) hz
  have rate := Nat.mul_le_mul_left z Dbound
  have zrate : z*(D+1) ≤ l*(257*z) := by simpa [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using rate
  have td : (D+1)*h ≤ l*(t+1) := by
    rw [Nat.mul_comm (D+1)]
    exact hD.trans (zrate.trans (Nat.mul_le_mul_left l (by dsimp [t]; omega)))
  have budget : Fintype.card V*D-2*edgeCutSize G A+h*(D+1) ≤ l*(1000*z-3) := by
    have zz := (deficit.trans zD).trans zrate
    have hh := hD.trans zrate
    have sum := Nat.add_le_add zz hh
    rw [← Nat.mul_add] at sum
    exact sum.trans (Nat.mul_le_mul_left l (by omega))
  have few : Fintype.card V*D < (1000*z+1)*(1000*z+1)+2*edgeCutSize G A := by
    have zsq : z*z < (1000*z+1)*(1000*z+1) := by nlinarith only [zpos,sq_nonneg (z:ℤ)]
    omega
  have tol (q : ℕ) (bound : 2*q ≤ 20000004*z) : (q:ℝ) ≤ η*max a b := by
    have lim : D ≤ 2*max a b := by omega
    have eq : (2:ℝ)*q ≤ 20000004*z := by exact_mod_cast bound
    have rhs := mul_le_mul_of_nonneg_left (show (D:ℝ) ≤ 2*(max a b:ℕ) by exact_mod_cast lim) hη.le
    linarith
  apply finish G A U D k c m t l (1000*z) (1000*z) 1024 (1000*z) cap best pos first second missing half
  · change h<l; dsimp [l]; omega
  · dsimp [l]; omega
  · dsimp [l]; omega
  · change 6*h+1<k-c; omega
  · exact enough
  · exact fun v _ => inner v
  · dsimp [t]; omega
  · exact fun v hv => (mem_filter.mp hv).2
  · exact fun v hv => le_of_not_gt (fun e => hv (mem_filter.mpr ⟨mem_univ _,e⟩))
  · exact td
  · change 0<t+h; dsimp [t]; omega
  · change t+2*h<l; dsimp [t,l]; omega
  · change D+2-l<min a b; dsimp [l]; omega
  · change max a b+4*(t+h) ≤ 2*(D+1-l); dsimp [t,l]; omega
  · decide
  · omega
  · change max a b ≤ l*(1024-2); dsimp [l]; omega
  · exact budget
  · exact few
  · change D-t+1000*z+2*(1000*z)+h*1024+1024*(1000*z)+1 ≤ min a b; dsimp [t]; omega
  · change h*1024+(t+h)*1024+2*(1000*z)+2*t*1024+1 < min a b; dsimp [t]; omega
  · exact large
  · change 5*max a b ≤ 6*(D-t-h); dsimp [t]; omega
  · apply tol; change 2*(t+h+1) ≤ _; dsimp [t]; omega
  · apply tol; omega
  · exact conform

end Conformability.BipartiteAuxiliary
