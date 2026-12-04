import Conformability.WeightedBoundaryGroups
import Conformability.MatchingRefinements
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort

namespace Conformability.BoundaryGroups

open Finset
open scoped Classical

variable {V E : Type*} [Fintype V] [Fintype E]

omit [Fintype V] in
private theorem list_fiber_bound (u : E → V) (d : V → ℕ)
    (degree : ∀ v, (requestClass u v).card ≤ d v) (g : List V) :
    (univ.filter (fun e => u e ∈ g)).card ≤ load d g := by
  classical
  induction g with
  | nil => simp [load]
  | cons v g ih =>
    have eq : univ.filter (fun e => u e ∈ v::g) = requestClass u v ∪ univ.filter (fun e => u e ∈ g) := by
      ext e; simp
    rw [eq]
    exact (card_union_le ..).trans (Nat.add_le_add (degree v) ih)

omit [Fintype V] in
/-- Identify only vertices from the same weighted group. Every untouched
vertex retains its individual label and the degree at a group is at most
the capacity. A matching on the identified shore hits at most one
weighted vertex from each group. -/
theorem merge_weighted_vertices (u : E → V) (d : V → ℕ) (s : ℕ) (xs : List V)
    (p : Packing d s xs) (nodup : xs.Nodup) (degree : ∀ v, (requestClass u v).card ≤ d v)
    (bound : ∀ v, d v ≤ s) :
    ∃ a : V → V ⊕ ↥(p.groups.toFinset),
      (∀ v ∉ xs, a v = .inl v) ∧ (∀ v x, a v = .inl x → v=x) ∧
      (∀ g (hg : g ∈ p.groups) v, v ∈ g → a v = .inr ⟨g,List.mem_toFinset.mpr hg⟩) ∧
      (∀ j, Fintype.card {e // a (u e)=j} ≤ s) ∧
      ∀ (T : Finset E), Set.InjOn (a ∘ u) (T : Set E) →
        ∀ g ∈ p.groups, (g.filter (fun v => decide (v ∈ T.image u))).length ≤ 1 := by
  classical
  have cover (v : V) (hv : v∈xs) : ∃ g : ↥p.groups.toFinset, v ∈ g.val := by
    have hh := p.flatten_groups.symm ▸ hv
    obtain ⟨g,hg,hv⟩ := List.mem_flatten.mp hh
    exact ⟨⟨g,List.mem_toFinset.mpr hg⟩,hv⟩
  let a (v : V) : V ⊕ ↥p.groups.toFinset := if h : v∈xs then .inr (cover v h).choose else .inl v
  have flat : p.groups.flatten.Nodup := by rw [p.flatten_groups]; exact nodup
  obtain ⟨unique,apart⟩ := List.nodup_flatten.mp flat
  have inside (g) (hg : g ∈ p.groups) (v) (hv : v∈g) : a v = .inr ⟨g,List.mem_toFinset.mpr hg⟩ := by
    have all : v ∈ xs := p.flatten_groups ▸ List.mem_flatten.mpr ⟨g,hg,hv⟩
    let j := (cover v all).choose
    have inc : v ∈ j.val := (cover v all).choose_spec
    have same : j.val = g := by
      by_contra ne
      have disj := apart.forall (List.mem_toFinset.mp j.property) hg ne
      exact disj inc hv
    exact (dite_eq_left all).trans (congrArg Sum.inr (Subtype.ext same))
  have unm (v x) (eq : a v = .inl x) : v=x := by
    by_cases h : v∈xs
    · simp [a,h] at eq
    · simpa [a,h] using eq
  refine ⟨a,fun v hv => dite_eq_right hv,unm,inside,?_,?_⟩
  · intro j
    rw [Fintype.card_subtype]
    rcases j with v|g
    · apply (card_le_card ?_).trans ((degree v).trans (bound v))
      intro e he
      exact mem_requestClass.mpr (unm _ _ (mem_filter.mp he).2)
    · apply (card_le_card ?_).trans ((list_fiber_bound u d degree g.val).trans
        (p.group_fits g.val (List.mem_toFinset.mp g.property)))
      intro e he
      have eq := (mem_filter.mp he).2
      have inxs : u e ∈ xs := by
        by_contra h
        simp [a,h] at eq
      have cg := (cover _ inxs).choose_spec
      have same : (cover _ inxs).choose = g := Sum.inr.inj (by simpa only [a,dite_eq_left inxs] using eq)
      exact mem_filter.mpr ⟨mem_univ _,same ▸ cg⟩
  · intro T inject g hg
    let G := g.filter (fun v => decide (v ∈ T.image u))
    have no : G.Nodup := (unique g hg).filter _
    rw [← List.toFinset_card_of_nodup no]
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨inX,hitX⟩ := List.mem_filter.mp (List.mem_toFinset.mp hx)
    obtain ⟨inY,hitY⟩ := List.mem_filter.mp (List.mem_toFinset.mp hy)
    obtain ⟨e,he,rfl⟩ := mem_image.mp (of_decide_eq_true hitX)
    obtain ⟨f,hf,rfl⟩ := mem_image.mp (of_decide_eq_true hitY)
    exact congrArg u (inject he hf ((inside _ hg _ inX).trans (inside _ hg _ inY).symm))

end Conformability.BoundaryGroups
