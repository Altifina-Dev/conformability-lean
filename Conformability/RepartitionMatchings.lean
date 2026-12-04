import Conformability.EquitableRequests

namespace Conformability

open Finset
open scoped Classical

/-- Edges of a color form a matching. Request objects distinguish parallel edges. -/
def RequestMatching {E L R C : Type*} (l : E → L) (r : E → R) (c : E → C) : Prop :=
  ∀ e f, c e = c f → (l e = l f ∨ r e = r f) → e = f

noncomputable def requestClass {E C : Type*} [Fintype E] (c : E → C) (i : C) : Finset E :=
  univ.filter (fun e => c e = i)

@[simp] theorem mem_requestClass {E C : Type*} [Fintype E] {c : E → C} {i : C} {e : E} :
    e ∈ requestClass c i ↔ c e = i := by simp [requestClass]

/-- Reassign distinct chosen edges to new labels. The edges left in an old
class and the chosen edges formerly in it partition the original class.
This applies both to splitting a matching and to forming a fresh pair from
different matchings. -/
theorem repartition_chosen_edges {E M C J L R : Type*} [Fintype E] [Fintype M]
    (l : E → L) (r : E → R) (c : E → C) (proper : RequestMatching l r c)
    (pick : M ↪ E) (dest : M → J) (compatible : RequestMatching (l ∘ pick) (r ∘ pick) dest) :
    ∃ c' : E → C ⊕ J, RequestMatching l r c' ∧
      (∀ m, c' (pick m) = .inr (dest m)) ∧
      (∀ i, (requestClass c' (.inl i)).card + (requestClass (c ∘ pick) i).card =
        (requestClass c i).card) ∧
      ∀ j, (requestClass c' (.inr j)).card = (requestClass dest j).card := by
  classical
  let inv := Function.partialInv pick
  let c' (e : E) : C ⊕ J := (inv e).elim (.inl (c e)) (fun m => .inr (dest m))
  have chosen (m : M) : c' (pick m) = .inr (dest m) := by
    simp [c', inv, Function.partialInv_left pick.injective]
  have pre {e : E} {m : M} (h : inv e = some m) : pick m = e :=
    (pick.injective.isPartialInv m e).mp h
  have fresh (e : E) (j : J) : c' e = .inr j ↔ ∃ m, dest m = j ∧ pick m = e := by
    constructor
    · cases h : inv e with
      | none => simp [c', h]
      | some m => intro he; exact ⟨m, by simpa [c', h] using he, pre h⟩
    · rintro ⟨m, rfl, rfl⟩
      exact chosen m
  have old {e : E} {i : C} (h : c' e = .inl i) : c e = i := by
    cases hi : inv e with
    | none => simpa [c', hi] using h
    | some m => simp [c', hi] at h
  refine ⟨c', ?_, chosen, ?_, ?_⟩
  · intro e f same ends
    cases h : c' e with
    | inl i => exact proper e f ((old h).trans (old (same.symm.trans h)).symm) ends
    | inr j =>
      obtain ⟨m, hm, rfl⟩ := (fresh e j).mp h
      obtain ⟨n, hn, rfl⟩ := (fresh f j).mp (same.symm.trans h)
      exact congrArg pick (compatible m n (hm.trans hn.symm) ends)
  · intro i
    let P := (requestClass (c ∘ pick) i).image pick
    have split : requestClass c i = requestClass c' (.inl i) ∪ P := by
      ext e
      simp only [mem_requestClass, mem_union, P, mem_image, Function.comp_apply]
      constructor
      · intro he
        cases h : inv e with
        | none => exact .inl (by simp [c', h, he])
        | some m => exact .inr ⟨m, (congrArg c (pre h)).trans he, pre h⟩
      · rintro (he | ⟨m, hm, rfl⟩)
        · exact old he
        · exact hm
    have disj : Disjoint (requestClass c' (.inl i)) P := by
      apply disjoint_left.mpr
      intro e he hm
      obtain ⟨m, _, rfl⟩ := mem_image.mp hm
      have hh := mem_requestClass.mp he
      simp [chosen] at hh
    rw [split, card_union_of_disjoint disj, card_image_of_injective _ pick.injective]
  · intro j
    have eq : requestClass c' (.inr j) = (requestClass dest j).image pick := by
      ext e
      simp [fresh, mem_image]
    rw [eq, card_image_of_injective _ pick.injective]

end Conformability
