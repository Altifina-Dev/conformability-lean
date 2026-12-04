import Conformability.Statements

namespace Conformability

open SimpleGraph Finset

/-- Greedy vertex coloring from one more color than the degree bound. -/
theorem vertex_colorable_of_degree_bound {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {D : ℕ} (hD : ∀ v, G.degree v ≤ D) : G.Colorable (D+1) := by
  classical
  have color_on (S : Finset V) : ∃ c : V → Fin (D+1),
      ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
    induction S using Finset.induction_on with
    | empty => exact ⟨fun _ => 0, by simp⟩
    | @insert v S _ ih =>
      obtain ⟨c, hc⟩ := ih
      let used := (G.neighborFinset v).image c
      have size : used.card < Fintype.card (Fin (D+1)) := by
        have h := Finset.card_image_le (s := G.neighborFinset v) (f := c)
        rw [G.card_neighborFinset_eq_degree] at h
        simpa [used] using lt_of_le_of_lt (h.trans (hD v)) (Nat.lt_succ_self D)
      obtain ⟨z, hz⟩ : ∃ z, z ∉ used := by
        by_contra! h
        have eq : used = univ := eq_univ_of_forall h
        simp [eq] at size
      refine ⟨Function.update c v z, ?_⟩
      intro x hx y hy adj
      have near {w} (hw : G.Adj v w) : z ≠ c w := fun eq =>
        hz (eq.symm ▸ Finset.mem_image_of_mem c ((G.mem_neighborFinset _ _).mpr hw))
      rcases mem_insert.mp hx with rfl | hx
      · simpa [Function.update_of_ne (Ne.symm (G.ne_of_adj adj))] using near adj
      rcases mem_insert.mp hy with rfl | hy
      · simpa [Function.update_of_ne (G.ne_of_adj adj)] using (near adj.symm).symm
      by_cases hxv : x = v
      · subst x
        simpa [Function.update_of_ne (Ne.symm (G.ne_of_adj adj))] using near adj
      by_cases hyv : y = v
      · subst y
        simpa [Function.update_of_ne hxv] using (near adj.symm).symm
      simpa [Function.update_of_ne hxv, Function.update_of_ne hyv] using hc x hx y hy adj
  obtain ⟨c, h⟩ := color_on univ
  exact ⟨Coloring.mk c (fun adj => h _ (mem_univ _) _ (mem_univ _) adj)⟩

/-- Add vertices with no incident edges. -/
def withIsolates {V : Type*} (G : SimpleGraph V) (W : Type*) : SimpleGraph (V ⊕ W) where
  Adj
    | .inl u, .inl v => G.Adj u v
    | _, _ => False
  symm := ⟨by rintro (u|u) (v|v) <;> dsimp <;> first | exact fun h => h.symm | exact id⟩
  loopless := ⟨by rintro (v|v) <;> dsimp <;> simp⟩

private theorem occurs_withIsolates {V W X : Type*} {G : SimpleGraph V} {H : SimpleGraph X}
    (h : Occurs H (withIsolates G W)) : Occurs H G ∨ ∃ u, ∀ v, ¬ H.Adj u v := by
  classical
  obtain ⟨f, hf⟩ := h
  by_cases hold : ∀ x, ∃ v, f x = Sum.inl v
  · choose g hg using hold
    left
    refine ⟨⟨g, fun x y eq => f.injective (by rw [hg x, hg y, eq])⟩, ?_⟩
    intro x y hxy
    have h' := hf hxy
    change G.Adj (g x) (g y)
    simpa [hg x, hg y, withIsolates] using h'
  · push Not at hold
    obtain ⟨u, hu⟩ := hold
    right
    refine ⟨u, fun v h => ?_⟩
    have edge := hf h
    cases eq : f u with
    | inl a => exact hu a eq
    | inr b => simp [eq, withIsolates] at edge

/-- Lemma 2.3(1), with any number of isolated vertices. -/
theorem admissible_withIsolates {V : Type*} {G : SimpleGraph V} {D : ℕ}
    (h : Admissible G D) (W : Type*) : Admissible (withIsolates G W) D := by
  classical
  constructor
  · intro m H _ hcopy deg
    rcases occurs_withIsolates hcopy with old | ⟨u, hu⟩
    · exact h.1 m H old deg
    have bound (v) : H.degree v ≤ D := deg ▸ H.degree_le_maxDegree v
    obtain ⟨c⟩ := vertex_colorable_of_degree_bound H bound
    have none : H.neighborFinset u = ∅ := by ext v; simp [hu]
    have zero : H.degree u = 0 := by rw [← H.card_neighborFinset_eq_degree u, none]; rfl
    have high : D ≤ deficiency H D := by
      have one := Finset.single_le_sum (f := fun v => D - H.degree v)
        (fun v _ => Nat.zero_le _) (Finset.mem_univ u)
      simpa [zero, deficiency] using one
    exact ⟨c, oppositeParityCount_le_deficiency_of_high H bound high (fun v => c v)⟩
  · intro even a b hab copy
    rcases occurs_withIsolates copy with old | ⟨u, hu⟩
    · exact h.2 even a b hab old
    cases u with
    | none => exact hu (some a) (Or.inl rfl)
    | some x =>
      by_cases hx : x = a ∨ x = b
      · exact hu none hx
      · apply hu (some a)
        exact ⟨fun eq => hx (Or.inl eq), by tauto⟩

end Conformability
