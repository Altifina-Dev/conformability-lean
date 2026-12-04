import Conformability.BoundaryOverlap

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E L R T : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype T]

/-- At the ends of an added same-shore edge, these boundary edges forbid
their colors. The tag records the shore containing the added edge. -/
noncomputable def boundaryHits (l : E → L) (r : E → R) :
    Finset L ⊕ Finset R → Finset E :=
  Sum.elim (fun a => univ.filter (fun e => l e ∈ a)) (fun b => univ.filter (fun e => r e ∈ b))

/-- The sparse case of the common auxiliary edge coloring. It simultaneously
colors actual boundary edges and the extra edges on the two shores. In
this range singleton and pair classes suffice on the boundary. -/
theorem color_sparse_auxiliary (l : E → L) (r : E → R) (inject : Function.Injective (fun e => (l e,r e)))
    (q d k : ℕ) (D : SimpleGraph T) (ends : T ↪ (Finset L ⊕ Finset R))
    (two : ∀ t, Sum.elim Finset.card Finset.card (ends t) = 2)
    (degree : ∀ x, D.degree x ≤ k) (O : Finset (Fin q))
    (sparse : Fintype.card E < q) (large : 4 ≤ d)
    (room : Fintype.card E+d+2*k+4 ≤ 2*q)
    (lm : ∀ a, Fintype.card {e // l e = a} ≤ d) (rm : ∀ b, Fintype.card {e // r e = b} ≤ d)
    (oddBound : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2)
    (rows : ∀ a, 2*Fintype.card {e // l e = a} ≤ Fintype.card E+O.card)
    (cols : ∀ a, 2*Fintype.card {e // r e = a} ≤ Fintype.card E+O.card) :
    ∃ (c : E → Fin q) (f : D.Coloring (Fin q)), RequestMatching l r c ∧
      (∀ i, (requestClass c i).card%2 = 1 ↔ i ∈ O) ∧ (∀ i, (requestClass c i).card ≤ 2) ∧
      ∀ t, f t ∉ (boundaryHits l r (ends t)).image c := by
  classical
  have qpos : 0 < q := by omega
  have : NeZero q := ⟨Nat.ne_of_gt qpos⟩
  obtain ⟨c,B,proper,odd,sizes,blank,counts⟩ := sparse_boundary_pairs l r O
    (by simpa only [Fintype.card_fin] using sparse.le) oddBound parity rows cols
  have unused : ∃ i, ∀ e, c e ≠ i := by
    rw [Fintype.card_fin] at counts
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < B.card by omega)
    exact ⟨i,fun e eq => by
      have h := mem_requestClass.mpr eq
      rw [(blank i).mp hi] at h; exact notMem_empty e h⟩
  let hit (x : T) := boundaryHits l r (ends x)
  have overlap (x y : T) (ne : x ≠ y) : (hit x ∩ hit y).card ≤ d := by
    have sx := two x
    have sy := two y
    have xy : ends x ≠ ends y := fun eq => ne (ends.injective eq)
    dsimp only [hit]
    cases hx : ends x with
    | inl a =>
      cases hy : ends y with
      | inl b =>
        rw [hx,hy] at xy
        exact boundary_overlap_same_side l a b (by simpa [hx] using sx) (by simpa [hy] using sy)
          (fun eq => xy (congrArg Sum.inl eq)) d lm
      | inr b => exact (boundary_overlap_opposite l r inject a b (by simpa [hx] using sx) (by simpa [hy] using sy)).trans large
    | inr a =>
      cases hy : ends y with
      | inl b =>
        rw [inter_comm]
        exact (boundary_overlap_opposite l r inject b a (by simpa [hy] using sy) (by simpa [hx] using sx)).trans large
      | inr b =>
        rw [hx,hy] at xy
        exact boundary_overlap_same_side r a b (by simpa [hx] using sx) (by simpa [hy] using sy)
          (fun eq => xy (congrArg Sum.inr eq)) d rm
  obtain ⟨f,free⟩ := color_near_sparse_boundary D c hit d k overlap degree
    (by simpa only [Fintype.card_fin] using room) unused
  have ok (t : T) : f t ∉ (boundaryHits l r (ends t)).image c := by
    have same (a b : DecidableEq (Fin q)) :
        @Finset.image E (Fin q) a c (hit t) = @Finset.image E (Fin q) b c (hit t) := by
      rw [Subsingleton.elim a b]
    rw [show (boundaryHits l r (ends t)).image c =
      @Finset.image E (Fin q) (fun u v => Classical.propDecidable (u=v)) c (hit t) from same _ _]
    exact free t
  refine ⟨c,f,proper,fun i => ?_,sizes,ok⟩
  rw [← odd]
  have := sizes i
  omega

end Conformability
