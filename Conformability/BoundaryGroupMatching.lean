import Conformability.Pairs
import Mathlib.Combinatorics.SimpleGraph.Operations

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {V I : Type*} [Fintype V] [Fintype I]

/-- Add one vertex for each singleton label. An inner pair must be an
independent pair and cannot contain two high vertices. A singleton
must be low and permit its prescribed label. -/
def boundaryGroupGraph (G : SimpleGraph V) (Z : Finset V) (allow : V → I → Prop) :
    SimpleGraph (V ⊕ I) where
  Adj
    | .inl v, .inl w => Gᶜ.Adj v w ∧ ¬(v ∈ Z ∧ w ∈ Z)
    | .inl v, .inr i => v ∉ Z ∧ allow v i
    | .inr i, .inl v => v ∉ Z ∧ allow v i
    | .inr _, .inr _ => False
  symm := ⟨by
    rintro (v|i) (w|j) h
    · exact ⟨h.1.symm,fun hwv => h.2 ⟨hwv.2,hwv.1⟩⟩
    · exact h
    · exact h
    · exact h⟩
  loopless := ⟨by rintro (v|i) h; exact h.1.ne rfl; exact h⟩

private theorem group_degree {H : SimpleGraph (V ⊕ I)} (x : V ⊕ I) :
    H.degree x = (univ.filter (fun v => H.Adj x (.inl v))).card +
      (univ.filter (fun i => H.Adj x (.inr i))).card := by
  classical
  rw [← card_neighborFinset_eq_degree]
  let e := (univ.filter fun v => H.Adj x (.inl v)).disjSum (univ.filter fun i => H.Adj x (.inr i))
  have eq : H.neighborFinset x = e := by
    ext a
    cases a <;> simp [e,mem_neighborFinset]
  rw [eq,card_disjSum]

/-- The matching in Corollary 3.10(1). The allowed singleton labels may
be prescribed independently at each vertex. The output pairs cover the
entire augmented vertex set and respect the original graph. -/
theorem boundary_group_matching (G : SimpleGraph V) (Z : Finset V) (allow : V → I → Prop)
    (q m : ℕ) (sizeV : Fintype.card V = q+m) (sizeI : Fintype.card I+m = q)
    (deg : V → ℕ) (neighbors : ∀ v, m+deg v ≤ Gᶜ.degree v)
    (high : ∀ v ∈ Z, q+Z.card ≤ m+deg v)
    (blocked : ∀ v ∉ Z, (univ.filter (fun i => ¬allow v i)).card ≤ deg v)
    (scarce : ∀ i, (univ.filter (fun v => ¬allow v i)).card + Z.card ≤ m) :
    ∃ j : Fin q × Bool ≃ V ⊕ I, ∀ i,
      (boundaryGroupGraph G Z allow).Adj (j (i,false)) (j (i,true)) := by
  classical
  let H := boundaryGroupGraph G Z allow
  have enough (x : V ⊕ I) : q ≤ H.degree x := by
    rw [group_degree]
    rcases x with v | i
    · have near := neighbors v
      by_cases hz : v ∈ Z
      · have kept : Gᶜ.neighborFinset v \ Z ⊆ univ.filter (fun w : V => H.Adj (.inl v) (.inl w)) := by
          intro w hw
          obtain ⟨a,b⟩ := mem_sdiff.mp hw
          exact mem_filter.mpr ⟨mem_univ _,(Gᶜ.mem_neighborFinset _ _).mp a,fun h => b h.2⟩
        have h₁ := card_le_card kept
        have h₂ := card_inter_add_card_sdiff (Gᶜ.neighborFinset v) Z
        have h₃ := card_le_card (inter_subset_right (s₁ := Gᶜ.neighborFinset v) (s₂ := Z))
        rw [card_neighborFinset_eq_degree] at h₂
        have h₄ := high v hz
        omega
      · have eq : univ.filter (fun w : V => H.Adj (.inl v) (.inl w)) = Gᶜ.neighborFinset v := by
          ext w; simp [H,boundaryGroupGraph,mem_neighborFinset,hz]
        have eqI : univ.filter (fun i : I => H.Adj (.inl v) (.inr i)) =
            (univ.filter fun i => ¬allow v i)ᶜ := by
          ext i; simp [H,boundaryGroupGraph,hz]
        rw [eq,eqI,card_compl,card_neighborFinset_eq_degree]
        have := blocked v hz
        omega
    · let ban := univ.filter (fun v => ¬allow v i)
      have eq : univ.filter (fun v : V => H.Adj (.inr i) (.inl v)) = (ban ∪ Z)ᶜ := by
        ext v; simp [H,boundaryGroupGraph,ban,and_comm]
      rw [eq,card_compl]
      have h := card_union_le ban Z
      have hh := scarce i
      change ban.card+Z.card ≤ m at hh
      omega
  have n : Fintype.card (V ⊕ I) = 2*q := by rw [Fintype.card_sum]; omega
  obtain ⟨j,hj⟩ := hasMatchingOfSize_of_degree (G := H) q enough n.ge
  have onto := (Fintype.bijective_iff_injective_and_card j).mpr
    ⟨j.injective,by simp [n,Nat.mul_comm]⟩
  exact ⟨Equiv.ofBijective j onto,hj⟩

end Conformability
