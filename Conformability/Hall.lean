import Overfull.BipartiteRequests
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace Conformability

open Finset

/-- The Hall criterion following Lemma 3.2. The allowed partners of each
left vertex form a row. The injection gives distinct allowed partners to
all left vertices, including when the right shore is larger. -/
theorem hall_of_bounded_omissions {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y]
    (row : X → Finset Y) (ℓ b : ℕ) (size : Fintype.card X ≤ Fintype.card Y)
    (rowMiss : ∀ x, Fintype.card Y - (row x).card ≤ ℓ)
    (colMiss : ∀ y, (univ.filter (fun x => y ∉ row x)).card ≤ b)
    (room : ℓ + b < Fintype.card Y) :
    ∃ f : X ↪ Y, ∀ x, f x ∈ row x := by
  classical
  have hall (T : Finset X) : T.card ≤ (T.biUnion row).card := by
    by_cases empty : T = ∅
    · simp [empty]
    obtain ⟨x, hx⟩ := nonempty_iff_ne_empty.mpr empty
    by_cases small : T.card ≤ Fintype.card Y - ℓ
    · have hrow := rowMiss x
      have subset : row x ⊆ T.biUnion row := fun y hy => mem_biUnion.mpr ⟨x, hx, hy⟩
      have h := card_le_card subset
      omega
    · have cover : T.biUnion row = univ := by
        apply eq_univ_of_forall
        intro y
        by_contra absent
        have subset : T ⊆ univ.filter (fun x => y ∉ row x) := by
          intro z hz
          exact mem_filter.mpr ⟨mem_univ _, fun hy => absent (mem_biUnion.mpr ⟨z, hz, hy⟩)⟩
        have h := (card_le_card subset).trans (colMiss y)
        omega
      rw [cover, card_univ]
      exact (card_le_univ T).trans size
  obtain ⟨f, injective, allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨⟨f, injective⟩, allowed⟩

private theorem product_bound_of_positive (a b : ℕ) (ha : 0 < a) (hb : 0 < b) :
    a + b - 1 ≤ a * b := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      simp only [Nat.succ_mul, Nat.mul_succ]
      omega

/-- Single-star criterion following the Hall criterion. Each leaf excludes
at most one vertex color and `extra x` other colors. When the number of
leaves is the palette size, each color must be available at a leaf. -/
theorem hall_for_star_of_total_exclusions {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq Y] (row : X → Finset Y) (extra : X → ℕ)
    (size : Fintype.card X ≤ Fintype.card Y)
    (omissions : ∀ x, Fintype.card Y - (row x).card ≤ 1 + extra x)
    (total : ∑ x, extra x < Fintype.card Y - 1)
    (allColors : Fintype.card X = Fintype.card Y → ∀ y, ∃ x, y ∈ row x) :
    ∃ f : X ↪ Y, ∀ x, f x ∈ row x := by
  classical
  have hall (T : Finset X) : T.card ≤ (T.biUnion row).card := by
    have ht := card_le_univ T
    by_cases full : T.card = Fintype.card Y
    · have eqSize : Fintype.card X = Fintype.card Y := by omega
      have allT : T = univ := eq_of_subset_of_card_le (subset_univ T) (by
        rw [card_univ, full, eqSize])
      have cover : T.biUnion row = univ := by
        apply eq_univ_of_forall
        intro y
        obtain ⟨x, hx⟩ := allColors eqSize y
        exact mem_biUnion.mpr ⟨x, allT ▸ mem_univ x, hx⟩
      rw [cover, card_univ, full]
    · by_contra! failed
      have single (x : X) (hx : x ∈ T) : Fintype.card Y - T.card ≤ extra x := by
        have subset : row x ⊆ T.biUnion row := fun y hy => mem_biUnion.mpr ⟨x, hx, hy⟩
        have h := card_le_card subset
        have hmiss := omissions x
        omega
      have required : T.card * (Fintype.card Y - T.card) ≤ ∑ x, extra x := calc
        _ = ∑ _x ∈ T, (Fintype.card Y - T.card) := by simp
        _ ≤ ∑ x ∈ T, extra x := sum_le_sum single
        _ ≤ ∑ x, extra x := sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      have low := product_bound_of_positive T.card (Fintype.card Y - T.card) (by omega) (by omega)
      omega
  obtain ⟨f, injective, allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  exact ⟨⟨f, injective⟩, allowed⟩

private theorem unique_request_in_full_fiber {E X : Type*} [Fintype E] [DecidableEq X]
    {k : ℕ} (p : E → X) (slot : E → Fin k)
    (proper : ∀ e f, slot e = slot f → p e = p f → e = f)
    (x : X) (full : Fintype.card {e // p e = x} = k) (t : Fin k) :
    ∃! e, p e = x ∧ slot e = t := by
  let assign (e : {e // p e = x}) := slot e.val
  have inj : Function.Injective assign := fun a b h =>
    Subtype.ext (proper a.val b.val h (a.property.trans b.property.symm))
  have bij : Function.Bijective assign :=
    (Fintype.bijective_iff_injective_and_card assign).mpr ⟨inj, by simpa using full⟩
  obtain ⟨a, ha⟩ := bij.surjective t
  exact ⟨a.val, ⟨a.property, ha⟩, fun e he =>
    proper _ _ (he.2.trans ha.symm) (he.1.trans a.property.symm)⟩

/-- The request graph at the end of the small-missing-edge case of the
bipartite-core proof. Every row makes exactly `k` requests and each
color receives at most `k`. There is one more color than rows. In each
round every row receives a requested color and all these colors differ.
The additional vertex color avoids every edge in its round and comes
from a column of degree strictly below `k`. Request objects may repeat
the same pair of endpoints. -/
theorem complete_requests_with_spare_color {E A C : Type*} [Fintype E]
    [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]
    (left : E → A) (right : E → C) (k : ℕ)
    (size : Fintype.card C = Fintype.card A + 1)
    (rows : ∀ a, Fintype.card {e // left e = a} = k)
    (columns : ∀ c, Fintype.card {e // right e = c} ≤ k) :
    ∃ (slot : E → Fin k) (vertexColor : Fin k → C),
      (∀ e f, slot e = slot f → (left e = left f ∨ right e = right f) → e = f) ∧
      (∀ a t, ∃! e, left e = a ∧ slot e = t) ∧
      (∀ e, right e ≠ vertexColor (slot e)) ∧
      (∀ t, Fintype.card {e // right e = vertexColor t} < k) := by
  classical
  let lift (e : E) : Option A := some (left e)
  have sameSize : Fintype.card (Option A) = Fintype.card C := by simp [size]
  have leftBound (x : Option A) : Fintype.card {e // lift e = x} ≤ k := by
    cases x with
    | none => simp [lift]
    | some a => simpa [lift] using (rows a).le
  obtain ⟨slot, assigned⟩ :=
    Overfull.Requests.bipartite_request_coloring lift right k sameSize leftBound columns
  have proper (e f : E) (h : slot e = slot f) (same : left e = left f ∨ right e = right f) :
      e = f := by
    apply assigned e f h
    exact same.imp (congrArg (some : A → Option A)) id
  have atRow (a : A) (t : Fin k) : ∃! e, left e = a ∧ slot e = t :=
    unique_request_in_full_fiber left slot (fun e f h eq => proper e f h (.inl eq)) a (rows a) t
  choose pick hpick using fun a t => (atRow a t).exists
  have spare (t : Fin k) : ∃ c : C, ∀ e, slot e = t → right e ≠ c := by
    let used := (univ : Finset A).image (fun a => right (pick a t))
    have small : used.card < (univ : Finset C).card := by
      have h : used.card ≤ Fintype.card A := (card_image_le).trans_eq card_univ
      rw [card_univ, size]
      omega
    obtain ⟨c, _, free⟩ := exists_mem_notMem_of_card_lt_card small
    refine ⟨c, ?_⟩
    intro e ht he
    have eq := (atRow (left e) t).unique ⟨rfl, ht⟩ (hpick (left e) t)
    exact free (mem_image.mpr ⟨left e, mem_univ _, (congrArg right eq).symm.trans he⟩)
  choose vertexColor avoids using spare
  refine ⟨slot, vertexColor, proper, atRow, fun e => avoids _ e rfl, ?_⟩
  intro t
  have h := columns (vertexColor t)
  by_contra! hlarge
  obtain ⟨e, he, _⟩ := unique_request_in_full_fiber right slot
    (fun e f heq same => proper e f heq (.inr same)) (vertexColor t) (Nat.le_antisymm h hlarge) t
  exact avoids t e he.2 he.1

end Conformability
