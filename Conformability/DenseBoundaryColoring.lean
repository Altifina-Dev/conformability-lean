import Conformability.ColorFromSplitDescendants
import Conformability.DenseBoundaryScale
import Conformability.ModerateBoundaryColoring
import Conformability.PhysicalBoundaryLists

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private filter_size from Conformability.PhysicalBoundaryLists

variable {E L R T : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype T]

private theorem matching_meets_shore {W : Type*} (w : E → W) {C : Type*} (c : E → C)
    (matching : ∀ a b, c a=c b → w a=w b → a=b) (U : Finset W) (i : C) :
    ((univ.filter (fun e => w e ∈ U)).filter (fun e => c e = i)).card ≤ U.card := by
  classical
  apply card_le_card_of_injOn w
  · intro e he; exact (mem_filter.mp (mem_filter.mp he).1).2
  · intro e he f hf eq; exact matching e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq

/-- Almost every label is requested to be odd. In the dense range the
number of initial matchings can be chosen to leave sufficient colors at
both ends of each extra edge. No labels have to be reserved in advance. -/
theorem dense_boundary_coloring (l : E → L) (r : E → R) (D : ℕ) (H : SimpleGraph T)
    (ends : T → Finset L ⊕ Finset R) (two : ∀ t, Sum.elim Finset.card Finset.card (ends t)=2)
    (k h : ℕ) (degrees : ∀ t, H.degree t ≤ k) (O : Finset (Fin (D+1)))
    (large : 4 ≤ D) (dense : 5*(D/2) ≤ 2*Fintype.card E) (cap : Fintype.card E ≤ (D/2)*h)
    (small : h ≤ D/2) (supply : 5*(D/2)+3*h+6*(k+1) ≤ 3*O.card)
    (rows : ∀ a, Fintype.card {e // l e=a} ≤ D/2) (cols : ∀ b, Fintype.card {e // r e=b} ≤ D/2)
    (pmax : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2) :
    ∃ (f : E → Fin (D+1)) (g : H.Coloring (Fin (D+1))), RequestMatching l r f ∧
      (∀ j, (requestClass f j).card%2 = 1 ↔ j ∈ O) ∧ (∀ j, (D/2)*(requestClass f j).card ≤ Fintype.card E+D/2) ∧
      ∀ t, g t ∉ (boundaryHits l r (ends t)).image f := by
  classical
  obtain ⟨s,b,ds,bpos,lower,upper,room,_⟩ := dense_boundary_scale (D/2) (Fintype.card E) O.card h k
    (by omega) dense cap small supply
  obtain ⟨c,proper,equitable⟩ := equitable_request_coloring l r s (by omega) (fun a => (rows a).trans ds)
    (fun x => (cols x).trans ds)
  have size (i j) : (requestClass c i).card ≤ (requestClass c j).card+1 := by
    have cls (z : Fin s) : requestClass c z = univ.filter (fun e => c e=z) := by ext x; simp
    simpa [cls,Fintype.card_subtype] using equitable i j
  obtain ⟨both,even⟩ := equitable_even_classes s b c size lower upper
  have every (t i) : ((boundaryHits l r (ends t)).filter (fun e => c e=i)).card ≤ 2 := by
    cases eq : ends t with
    | inl a =>
      have sz : a.card=2 := by simpa [eq] using two t
      exact (filter_size _ _ _ _).le.trans
        ((matching_meets_shore l c (fun u v he eq => proper u v he (.inl eq)) a i).trans sz.le)
    | inr a =>
      have sz : a.card=2 := by simpa [eq] using two t
      exact (filter_size _ _ _ _).le.trans
        ((matching_meets_shore r c (fun u v he eq => proper u v he (.inr eq)) a i).trans sz.le)
  obtain ⟨f,g,hp,ho,sz,no⟩ := color_from_split_descendants l r c proper H
    (fun t => boundaryHits l r (ends t)) k degrees (fun t i => (filter_size _ _ _ _).le.trans (every t i)) O pmax parity
    (fun i => bpos.trans (both i).1) (b+1) (fun i => (both i).2) (by rwa [Fintype.card_fin,even])
  refine ⟨f,g,hp,ho,fun j => ?_,fun t => by simpa only [mem_image] using (no t).2⟩
  have ub := sz j
  have bound : (requestClass f j).card ≤ b+1 := by omega
  have old := (Nat.mul_le_mul_right b ds).trans lower
  exact (Nat.mul_le_mul_left (D/2) bound).trans (by rw [Nat.mul_add,Nat.mul_one]; omega)

end Conformability
