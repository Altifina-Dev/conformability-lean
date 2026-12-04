import Conformability.PrescribedRequestParity
import Conformability.OddCoreExterior

namespace Conformability

open Finset
open scoped Classical

/-- The nonexceptional range of the boundary-parity construction. Reserve
a set of even colors for the graph inside the two shores. The symmetric
labeling of all pairs of its vertices restricts to its actual edges, and
none of those labels occurs on a bipartite edge. -/
theorem reserve_boundary_colors {E L R U X : Type*}
    [Fintype E] [Fintype L] [Fintype R] [Fintype U] [Fintype X]
    (l : E → L) (r : E → R) (s : ℕ) (pos : 0 < s) (O B : Finset X)
    (disj : Disjoint O B) (inside : Fintype.card U < B.card)
    (rows : ∀ a, Fintype.card {e // l e = a} ≤ s) (cols : ∀ b, Fintype.card {e // r e = b} ≤ s)
    (edges : s ≤ Fintype.card E) (pmax : O.card ≤ Fintype.card E) (parity : O.card%2 = Fintype.card E%2)
    (base : 2*s ≤ Fintype.card E + O.card)
    (mergeRoom : 3*s ≤ 2*(Fintype.card X-B.card))
    (splitRoom : 2*s+O.card ≤ 2*(Fintype.card X-B.card) ∨ 2*s ≤ Fintype.card X-B.card) :
    ∃ (c : E → X) (label : U → U → X), RequestMatching l r c ∧
      (∀ j, (requestClass c j).card%2 = 1 ↔ j ∈ O) ∧
      (∀ j, s*(requestClass c j).card ≤ Fintype.card E+s) ∧
      (∀ e, c e ∉ B) ∧ (∀ u v, label u v ∈ B) ∧
      (∀ u v, label u v = label v u) ∧ ∀ u, Function.Injective (label u) := by
  classical
  let T := univ.filter (fun j : ↥Bᶜ => j.val ∈ O)
  have size : T.card = O.card := by
    have image : T.image Subtype.val = O := by
      ext i
      constructor
      · intro h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp h
        exact (mem_filter.mp hj).2
      · intro hi
        have h := Finset.disjoint_left.mp disj hi
        exact mem_image.mpr ⟨⟨i,mem_compl.mpr h⟩,mem_filter.mpr ⟨mem_univ _,hi⟩,rfl⟩
    exact (card_image_of_injective T Subtype.val_injective).symm.trans (congrArg Finset.card image)
  have remain : Fintype.card (↥Bᶜ) = Fintype.card X - B.card := by rw [Fintype.card_coe,card_compl]
  obtain ⟨f,hp,ho,bound⟩ := prescribed_request_parity l r s pos T rows cols edges
    (by simpa only [size] using pmax) (by simpa only [size] using parity)
    (by simpa only [size] using base) (by simpa only [remain] using mergeRoom)
    (by simpa only [size,remain] using splitRoom)
  let c (e : E) := (f e).val
  have unused (j : X) (hj : j ∈ B) : requestClass c j = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro e he
    have h : (f e).val = j := (mem_requestClass (c := c)).mp he
    exact mem_compl.mp (f e).property (h ▸ hj)
  have kept (j : ↥Bᶜ) : requestClass c j.val = requestClass f j := by
    ext e
    simpa only [mem_requestClass] using (Subtype.ext_iff.symm : (f e).val = j.val ↔ f e = j)
  obtain ⟨vertex⟩ : Nonempty (U ↪ X) := Function.Embedding.nonempty_of_card_le
    (inside.le.trans B.card_le_univ)
  obtain ⟨label,hB,symm,proper,_⟩ := exterior_edges_from_palette vertex B inside
  refine ⟨c,label,fun e e' eq => hp e e' (Subtype.ext eq),?_,?_,
    fun e => mem_compl.mp (f e).property,hB,symm,proper⟩
  · intro j
    by_cases hj : j ∈ B
    · have hO : j ∉ O := fun h => Finset.disjoint_left.mp disj h hj
      simp [unused j hj,hO]
    · let j' : ↥Bᶜ := ⟨j,mem_compl.mpr hj⟩
      rw [show j = j'.val from rfl,kept,ho]
      simp [T,j']
  · intro j
    by_cases hj : j ∈ B
    · simp [unused j hj]
    · let j' : ↥Bᶜ := ⟨j,mem_compl.mpr hj⟩
      exact (kept j' ▸ bound j' : s*(requestClass c j).card ≤ _)

end Conformability
