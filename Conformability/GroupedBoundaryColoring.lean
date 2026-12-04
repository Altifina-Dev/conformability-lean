import Conformability.GroupedShoreEnds
import Conformability.PhysicalGeneralBoundary

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private overlap_at_shores from Conformability.PhysicalGeneralBoundary

variable {E L R W T : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype W] [Fintype T]

omit [Fintype L] in
/-- Color the graph on the two shores while insisting that each original
matching uses at most one edge at a merged vertex. The sets of physical
edges seen by the high vertices are preserved by the identification. -/
theorem grouped_boundary_coloring (l : E → L) (r : E → R) (parent : L → W)
    (inject : Function.Injective (fun e => (l e,r e))) (H : SimpleGraph T)
    (ends : T ↪ (Finset L ⊕ Finset R)) (two : ∀ t, Sum.elim Finset.card Finset.card (ends t)=2)
    (protect : ∀ t s, ends t = .inl s → ∀ x ∈ s, ∀ v, parent v=parent x → v=x)
    (D k : ℕ) (O : Finset (Fin (D+1))) (tiny : 50*(k+1) ≤ D) (degree : ∀ t, H.degree t ≤ k)
    (base : D ≤ Fintype.card E+O.card) (edges : D/2 ≤ Fintype.card E)
    (budget : 100*Fintype.card E ≤ (D/2)*D) (even : O.card ≤ D)
    (lm : ∀ v, Fintype.card {b // l b=v} ≤ D/2) (rm : ∀ v, Fintype.card {b // r b=v} ≤ D/2)
    (grouped : ∀ v, Fintype.card {b // (parent ∘ l) b=v} ≤ D/2)
    (bound : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2) :
    ∃ (c : E → Fin (D+1)) (f : H.Coloring (Fin (D+1))), RequestMatching (parent ∘ l) r c ∧
      (∀ i, (requestClass c i).card%2=1 ↔ i∈O) ∧ (∀ i, (D/2)*(requestClass c i).card ≤ Fintype.card E+D/2) ∧
      ∀ t, f t ∉ (boundaryHits l r (ends t)).image c := by
  classical
  let d := D/2
  let e := Fintype.card E
  let tagged (t : T) := mapShoreEnds parent (ends t)
  have shape (t) := mapped_shore_ends l r parent (ends t) (protect t)
  by_cases reserve : O.card+2*(k+1) ≤ D+1
  · have spare : k+1 ≤ Oᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
    obtain ⟨B,hB,count⟩ := exists_subset_card_eq spare
    have dis : Disjoint O B := disjoint_left.mpr (fun x hx hb => (mem_compl.mp (hB hb)) hx)
    obtain ⟨c,_,proper,odd,small,safe,_⟩ := reserve_boundary_colors (U := Empty) (parent ∘ l) r d
      (by dsimp [d]; omega) O B dis (by simp [count]) grouped rm edges bound parity (by dsimp [d]; omega)
      (by rw [Fintype.card_fin,count]; dsimp [d]; omega) (.inl (by rw [Fintype.card_fin,count]; dsimp [d]; omega))
    obtain ⟨f,fb,_⟩ := list_coloring_with_cap H (fun _ => B) 1 (Fintype.card T)
      (fun t => (Nat.add_le_add_right (degree t) 1).trans count.symm.le) (by simp)
    refine ⟨c,f,proper,odd,small,fun t hit => ?_⟩
    obtain ⟨b,_,eq⟩ := mem_image.mp hit
    exact safe b (eq ▸ fb t)
  by_cases mid : 4*e ≤ 5*D
  · exact moderate_boundary_coloring (parent ∘ l) r D (by omega) H (fun t => boundaryHits l r (ends t)) k
      (overlap_at_shores l r inject ends two (D/2) (by omega) lm rm) degree (by change e+D/2+2*k+4 ≤ 2*(D+1); omega)
      O even edges (fun v => (Nat.mul_le_mul_left 2 (grouped v)).trans (by omega))
      (fun v => (Nat.mul_le_mul_left 2 (rm v)).trans (by omega)) bound parity base
  · let h := e/d+1
    have pos : 0 < d := by dsimp [d]; omega
    have prod := Nat.div_mul_le_self e d
    change 100*e ≤ d*D at budget
    have scale : 100*(e/d) ≤ D := Nat.le_of_mul_le_mul_right
      (show 100*(e/d)*d ≤ D*d by nlinarith [Nat.mul_le_mul_left 100 prod]) pos
    obtain ⟨c,f,proper,odd,small,no⟩ := dense_boundary_coloring (parent ∘ l) r D H tagged
      (fun t => (shape t).1.trans (two t)) k h degree O (by omega) (by change 5*(D/2) ≤ 2*e; omega)
      (Nat.lt_mul_div_succ e pos).le (by dsimp [h,d]; dsimp [d] at scale; omega)
      (by dsimp [h,d]; dsimp [d] at scale; omega) grouped rm bound parity
    exact ⟨c,f,proper,odd,small,fun t => (shape t).2 ▸ no t⟩

end Conformability
