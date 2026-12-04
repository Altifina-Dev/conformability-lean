import Conformability.TreeOfPathLabels

namespace Conformability.PathChain

open SimpleGraph Finset
open scoped Classical

variable {n : ℕ} {M : Type*} [Fintype M] (parent : M ↪ Fin (n+1))

/-- Each unmarked color has at most its two chain neighbors and one attached
marked color. Each marked color has only its parent. -/
theorem colorTree_degree_le_three (v : Fin (n+1) ⊕ M) :
    (colorTree parent).degree v ≤ 3 := by
  classical
  let G := colorTree parent
  change G.degree v ≤ 3
  rw [← card_neighborFinset_eq_degree]
  cases v with
  | inl a =>
    let f (z : G.neighborFinset (.inl a)) : Bool ⊕ Unit :=
      match z.val with
      | .inl b => .inl (decide (b.val < a.val))
      | .inr _ => .inr ()
    have inj : Function.Injective f := by
      rintro ⟨x, hx⟩ ⟨y, hy⟩ h
      have ex := (G.mem_neighborFinset _ _).mp hx
      have ey := (G.mem_neighborFinset _ _).mp hy
      apply Subtype.ext
      cases x with
      | inl b =>
        cases y with
        | inl c =>
          apply congrArg Sum.inl
          apply Fin.ext
          have same : b.val < a.val ↔ c.val < a.val := by simpa [f] using h
          change a.val+1=b.val ∨ b.val+1=a.val at ex
          change a.val+1=c.val ∨ c.val+1=a.val at ey
          omega
        | inr m => simp [f] at h
      | inr m =>
        cases y with
        | inl b => simp [f] at h
        | inr m' =>
          change parent m = a at ex
          change parent m' = a at ey
          exact congrArg Sum.inr (parent.injective (ex.trans ey.symm))
    simpa only [Fintype.card_coe, Fintype.card_sum, Fintype.card_bool, Fintype.card_unit] using
      Fintype.card_le_of_injective f inj
  | inr m =>
    have single : G.neighborFinset (.inr m) ⊆ {Sum.inl (parent m)} := by
      intro w hw
      have h := (G.mem_neighborFinset _ _).mp hw
      cases w with
      | inl a =>
        change parent m = a at h
        exact mem_singleton.mpr (congrArg Sum.inl h.symm)
      | inr m' => exact False.elim h
    exact (card_le_card single).trans (by simp)

end Conformability.PathChain
