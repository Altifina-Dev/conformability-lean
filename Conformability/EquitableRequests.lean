import Conformability.Hall
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum

namespace Conformability

open scoped Classical
open private unique_request_in_full_fiber from Conformability.Hall

private theorem card_sum_fibers {A B I : Type*} [Fintype A] [Fintype B] [DecidableEq I]
    (p : A ⊕ B → I) (i : I) :
    Fintype.card {u // p u = i} =
      Fintype.card {a // p (.inl a) = i} + Fintype.card {b // p (.inr b) = i} := by
  simpa using Fintype.card_congr (Equiv.subtypeSum (p := fun u => p u = i))

private theorem color_any_shores {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    [DecidableEq L] [DecidableEq R]
    (l : E → L) (r : E → R) (s : ℕ)
    (dl : ∀ a, Fintype.card {e // l e = a} ≤ s)
    (dr : ∀ b, Fintype.card {e // r e = b} ≤ s) :
    ∃ c : E → Fin s, ∀ e f, c e = c f → (l e = l f ∨ r e = r f) → e = f := by
  classical
  let l' (e : E) : L ⊕ R := .inl (l e)
  let r' (e : E) : L ⊕ R := .inr (r e)
  have hl (x : L ⊕ R) : Fintype.card {e // l' e = x} ≤ s := by
    cases x with
    | inl a => simpa [l'] using dl a
    | inr b => simp [l']
  have hr (x : L ⊕ R) : Fintype.card {e // r' e = x} ≤ s := by
    cases x with
    | inl a => simp [r']
    | inr b => simpa [r'] using dr b
  obtain ⟨c, hc⟩ := Overfull.Requests.bipartite_request_coloring l' r' s rfl hl hr
  exact ⟨c, fun e f h eq => hc e f h (eq.imp (congrArg Sum.inl) (congrArg Sum.inr))⟩

/-- An equitable edge coloring of an indexed bipartite multigraph. Fill the
unused slots on the left with extra edges. On the right these edges occupy
full groups of size s and one possibly incomplete group. Each full group
uses every color once, so deleting the extra edges leaves color classes
whose sizes differ by at most one. -/
theorem equitable_request_coloring {E L R : Type*} [Fintype E] [Fintype L] [Fintype R]
    (l : E → L) (r : E → R) (s : ℕ) (hs : 0 < s)
    (dl : ∀ a, Fintype.card {e // l e = a} ≤ s)
    (dr : ∀ b, Fintype.card {e // r e = b} ≤ s) :
    ∃ c : E → Fin s,
      (∀ e f, c e = c f → (l e = l f ∨ r e = r f) → e = f) ∧
      ∀ i j, Fintype.card {e // c e = i} ≤ Fintype.card {e // c e = j} + 1 := by
  classical
  let slots (a : L) := s - Fintype.card {e // l e = a}
  let D := Σ a : L, Fin (slots a)
  let k := Fintype.card D / s
  let t := Fintype.card D % s
  let Q := (Fin k × Fin s) ⊕ Fin t
  have dims : Fintype.card Q = Fintype.card D := by
    simpa [Q, k, t, Nat.mul_comm, Nat.add_comm] using Nat.mod_add_div (Fintype.card D) s
  let ren : Q ≃ D := Fintype.equivOfCardEq dims
  let a' : E ⊕ Q → L := Sum.elim l (fun d => (ren d).1)
  let bin : Q → Option (Fin k) := Sum.elim (fun d => some d.1) (fun _ => none)
  let b' : E ⊕ Q → R ⊕ Option (Fin k) :=
    Sum.elim (fun e => .inl (r e)) (fun d => .inr (bin d))
  have da (a : L) : Fintype.card {u // a' u = a} = s := by
    have eq := Fintype.card_congr ((Equiv.subtypeEquiv ren
      (p := fun d => (ren d).1 = a) (q := fun d => d.1 = a) (fun _ => Iff.rfl)).trans
        (Equiv.sigmaSubtype (β := fun x => Fin (slots x)) a))
    have h := (congrArg (Fintype.card {e // l e = a} + ·) eq).trans
      (by simpa only [Fintype.card_fin] using Nat.add_sub_of_le (dl a))
    exact (card_sum_fibers a' a).trans h
  have full (x : Fin k) : Fintype.card {u // b' u = .inr (some x)} = s := by
    rw [card_sum_fibers b']
    simp [b']
    rw [card_sum_fibers bin]
    simp [bin]
    simpa using Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (β := Fin s) (p := fun v : Fin k => v = x))
  have db (b : R ⊕ Option (Fin k)) : Fintype.card {u // b' u = b} ≤ s := by
    cases b with
    | inl b =>
      rw [card_sum_fibers b']
      simpa [b'] using dr b
    | inr b =>
      cases b with
      | some x => exact (full x).le
      | none =>
        rw [card_sum_fibers b']
        simp [b']
        rw [card_sum_fibers bin]
        simpa [bin, t] using (Nat.mod_lt (Fintype.card D) hs).le
  obtain ⟨c, hc⟩ := color_any_shores a' b' s (fun a => (da a).le) db
  let old (e : E) := c (.inl e)
  let extra (d : Q) := c (.inr d)
  refine ⟨old, fun e f h eq => Sum.inl.inj (hc _ _ h
    (eq.imp id (congrArg Sum.inl))), ?_⟩
  have total (i : Fin s) : Fintype.card {u // c u = i} = Fintype.card L := by
    let dest (u : {u // c u = i}) := a' u.val
    apply Fintype.card_of_bijective (f := dest)
    constructor
    · exact fun u v h => Subtype.ext (hc _ _ (u.2.trans v.2.symm) (.inl h))
    · intro a
      obtain ⟨u, hu, _⟩ := unique_request_in_full_fiber a' c
        (fun e f h eq => hc _ _ h (.inl eq)) a (da a) i
      exact ⟨⟨u, hu.2⟩, hu.1⟩
  have lower (i : Fin s) : k ≤ Fintype.card {d // extra d = i} := by
    have hit (x : Fin k) : ∃ d : Q, extra d = i ∧ bin d = some x := by
      obtain ⟨u, hu, _⟩ := unique_request_in_full_fiber b' c
        (fun e f h eq => hc _ _ h (.inr eq)) (.inr (some x)) (full x) i
      cases u with
      | inl e => simp [b'] at hu
      | inr d => exact ⟨d, hu.2, Sum.inr.inj hu.1⟩
    choose d col dest using hit
    let pick (x : Fin k) : {v // extra v = i} := ⟨d x, col x⟩
    have inj : Function.Injective pick := by
      intro x y h
      exact Option.some.inj ((dest x).symm.trans
        ((congrArg bin (congrArg Subtype.val h)).trans (dest y)))
    simpa using Fintype.card_le_of_injective pick inj
  have upper (i : Fin s) : Fintype.card {d // extra d = i} ≤ k + 1 := by
    let dest (d : {d // extra d = i}) := bin d.val
    have inj : Function.Injective dest := by
      intro d e h
      apply Subtype.ext
      exact Sum.inr.inj (hc _ _ (d.2.trans e.2.symm) (.inr (congrArg Sum.inr h)))
    simpa using Fintype.card_le_of_injective dest inj
  intro i j
  have sumc (h : Fin s) :
      Fintype.card {e // old e = h} + Fintype.card {d // extra d = h} = Fintype.card L :=
    (card_sum_fibers c h).symm.trans (total h)
  have := sumc i
  have := sumc j
  have := lower i
  have := upper j
  omega

end Conformability
