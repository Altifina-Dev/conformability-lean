import Conformability.BoundaryGroupMatching

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V I : Type*} {G : SimpleGraph V} {Z : Finset V}
    {allow : V → I → Prop} {q : ℕ}

/-- A matching in the augmented graph identifies the group of each inner
vertex and assigns a different group to every prescribed singleton label. -/
theorem boundary_group_slots (j : Fin q × Bool ≃ V ⊕ I)
    (pairs : ∀ i, (boundaryGroupGraph G Z allow).Adj (j (i,false)) (j (i,true))) :
    ∃ (group : V → Fin q) (single : I ↪ Fin q),
      (∀ i, ∃! v, group v = single i) ∧
      (∀ v i, group v = single i → v ∉ Z ∧ allow v i) ∧
      (∀ k ∉ Set.range single, ∃ v w, v ≠ w ∧ group v = k ∧ group w = k ∧
        ∀ x, group x = k → x = v ∨ x = w) ∧
      ∀ v w, v ≠ w → group v = group w → ¬G.Adj v w ∧ ¬(v ∈ Z ∧ w ∈ Z) := by
  classical
  let g (x : V ⊕ I) := (j.symm x).1
  let flip (x : V ⊕ I) := j (g x,!(j.symm x).2)
  have own (x : V ⊕ I) : j (g x,(j.symm x).2) = x := j.apply_symm_apply x
  have adj (x : V ⊕ I) : (boundaryGroupGraph G Z allow).Adj x (flip x) := by
    conv_lhs => rw [← own x]
    dsimp only [flip]
    cases (j.symm x).2
    · exact pairs _
    · exact (pairs _).symm
  have same (x : V ⊕ I) : g (flip x) = g x := by simp [g,flip]
  have two {x y : V ⊕ I} (h : g x = g y) : y = x ∨ y = flip x := by
    by_cases e : (j.symm y).2 = (j.symm x).2
    · exact .inl (j.symm.injective (Prod.ext h.symm e))
    · apply Or.inr
      rw [← own y]
      have opp : (j.symm y).2 = !(j.symm x).2 := by
        cases hx : (j.symm x).2 <;> cases hy : (j.symm y).2 <;> simp_all
      exact congrArg j (Prod.ext h.symm opp)
  have inject (i t : I) (h : g (.inr i) = g (.inr t)) : i = t := by
    rcases two h with eq | eq
    · exact (Sum.inr.inj eq).symm
    · have a := adj (.inr i)
      rw [← eq] at a
      exact False.elim a
  let single : I ↪ Fin q := ⟨fun i => g (.inr i),fun _ _ => inject _ _⟩
  let group (v : V) := g (.inl v)
  have one (i : I) : ∃ v : V, flip (.inr i) = .inl v := by
    cases h : flip (.inr i) with
    | inl v => exact ⟨v,rfl⟩
    | inr t => have a := adj (.inr i); rw [h] at a; exact False.elim a
  have sole (i : I) (v : V) (eq : group v = single i) : Sum.inl v = flip (.inr i) :=
    (two eq.symm).resolve_left (by simp)
  refine ⟨group,single,?_,?_,?_,?_⟩
  · intro i
    obtain ⟨v,hv⟩ := one i
    exact ⟨v,by change g (.inl v) = g (.inr i); rw [← hv,same],
      fun y hy => Sum.inl.inj ((sole i y hy).trans hv)⟩
  · intro v i eq
    have a := adj (.inr i)
    rw [← sole i v eq] at a
    exact a
  · intro k hk
    have inner (b : Bool) : ∃ v : V, j (k,b) = .inl v := by
      cases h : j (k,b) with
      | inl v => exact ⟨v,rfl⟩
      | inr t =>
        apply False.elim
        exact hk ⟨t,by change (j.symm (.inr t)).1 = k; rw [← h,j.symm_apply_apply]⟩
    obtain ⟨v,hv⟩ := inner false
    obtain ⟨w,hw⟩ := inner true
    have pos (b : Bool) (x : V) (h : j (k,b) = .inl x) : group x = k := by
      change (j.symm (.inl x)).1 = k; rw [← h,j.symm_apply_apply]
    have ne : v ≠ w := fun eq => Bool.false_ne_true
      (congrArg Prod.snd (j.injective (hv.trans ((congrArg Sum.inl eq).trans hw.symm))))
    refine ⟨v,w,ne,pos _ _ hv,pos _ _ hw,?_⟩
    intro x hx
    have h := own (.inl x)
    change g (.inl x) = k at hx
    rw [hx] at h
    cases hb : (j.symm (.inl x)).2
    · rw [hb] at h; exact .inl (Sum.inl.inj (h.symm.trans hv))
    · rw [hb] at h; exact .inr (Sum.inl.inj (h.symm.trans hw))
  · intro v w ne h
    have diff : (Sum.inl w : V ⊕ I) ≠ .inl v := fun eq => ne (Sum.inl.inj eq).symm
    have x := (two h).resolve_left diff
    have a := adj (.inl v)
    rw [← x] at a
    exact ⟨(G.compl_adj v w).mp a.1 |>.2,a.2⟩

end Conformability
