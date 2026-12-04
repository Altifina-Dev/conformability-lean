import Conformability.IncreaseOddMatchings

namespace Conformability

open Finset
open scoped Classical

variable {E C J L R : Type*} [Fintype E] [Fintype C] [Fintype J]

private theorem as_fiber {K : Type*} (d : E → K) (j : K) :
    Fintype.card {e // d e = j} = (requestClass d j).card := by
  classical
  rw [Fintype.card_subtype]
  apply congrArg Finset.card
  ext e; simp

omit [Fintype C] [Fintype J] in
/-- Class sizes from an auxiliary split may be realized with each edge
still bearing a descendant of its original matching. This follows by
identifying the two finite fibers over each original label. -/
theorem matching_refinement (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (g : E → J) (origin : J → C)
    (mass : ∀ i, (requestClass c i).card = (requestClass (origin ∘ g) i).card) :
    ∃ f : E → J, RequestMatching l r f ∧ (∀ e, origin (f e) = c e) ∧
      ∀ j, (requestClass f j).card = (requestClass g j).card := by
  classical
  let iso (i : C) : {e // c e = i} ≃ {e // (origin ∘ g) e = i} :=
    Fintype.equivOfCardEq ((as_fiber c i).trans ((mass i).trans (as_fiber _ i).symm))
  let p := Equiv.ofFiberEquiv iso
  let f := g ∘ p
  have back (e : E) : origin (f e) = c e := Equiv.ofFiberEquiv_map iso e
  refine ⟨f,fun e e' eq => proper e e' ((back e).symm.trans ((congrArg origin eq).trans (back e'))),back,?_⟩
  intro j
  apply card_bij (fun e _ => p e)
  · intro e he; exact mem_requestClass.mpr ((mem_requestClass (c := f)).mp he)
  · exact fun _ _ _ _ h => p.injective h
  · intro a ha; exact ⟨p.symm a,mem_requestClass.mpr (by simpa [f] using mem_requestClass.mp ha),p.apply_symm_apply a⟩

omit [Fintype C] in
/-- Count a fiber of a composite by its constituent color classes. -/
theorem request_composite_card (g : E → J) (origin : J → C) (i : C) :
    (requestClass (origin ∘ g) i).card = ∑ j ∈ requestClass origin i, (requestClass g j).card := by
  classical
  have h := sum_card_fiberwise_eq_card_filter (univ : Finset E) (requestClass origin i) g
  simpa [requestClass,Function.comp_def] using h.symm

/-- On the split label set, each original label contains one remainder
and precisely its own newly created singletons. -/
theorem split_with_origin (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (take : C → ℕ) (g : E → C ⊕ (Σ i, Fin (take i)))
    (remains : ∀ i, (requestClass g (.inl i)).card + take i = (requestClass c i).card)
    (single : ∀ j, (requestClass g (.inr j)).card = 1) :
    ∃ f : E → C ⊕ (Σ i, Fin (take i)), RequestMatching l r f ∧
      (∀ e, Sum.elim id Sigma.fst (f e) = c e) ∧
      ∀ j, (requestClass f j).card = (requestClass g j).card := by
  classical
  let o : C ⊕ (Σ i, Fin (take i)) → C := Sum.elim id Sigma.fst
  apply matching_refinement l r c proper g o
  intro i
  rw [request_composite_card]
  let mk (z : Fin (take i)) : (Σ j, Fin (take j)) := ⟨i,z⟩
  have inj : Function.Injective mk := fun x y eq => eq_of_heq (Sigma.mk.inj_iff.mp eq).2
  let a : Fin (take i) ↪ (Σ j, Fin (take j)) := ⟨mk,inj⟩
  have cls : requestClass o i = ({i} : Finset C).disjSum (univ.map a) := by
    ext v
    rcases v with v|⟨j,y⟩
    · simp [o]
    · simp only [mem_requestClass,o,Sum.elim_inr,inr_mem_disjSum,mem_map,mem_univ,true_and]
      constructor
      · intro h; subst j; exact ⟨y,rfl⟩
      · rintro ⟨z,h⟩; exact (congrArg Sigma.fst h).symm
  rw [cls,sum_disjSum]
  simpa [single]
    using (remains i).symm

end Conformability
