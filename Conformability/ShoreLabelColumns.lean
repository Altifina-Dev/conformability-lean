import Conformability.ErasedRequests

/-! Subtracting the actual ordinary-shore vertex classes balances every color column. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull
open scoped Classical

variable {V W : Type*} [DecidableEq V] [Fintype W] [DecidableEq W]

def onlyOn {r : ℕ} (S : Finset V) (c : S → Fin r) (v : V) : Option (Fin r) :=
  if h : v ∈ S then some (c ⟨v,h⟩) else none

private theorem count_chosen {r : ℕ} (S : Finset V) (c : S → Fin r) (i : Fin r) :
    (S.filter (fun v => onlyOn S c v = some i)).card = (univ.filter (fun v => c v = i)).card := by
  let e := Function.Embedding.subtype (fun v => v ∈ S)
  have eq : S.filter (fun v => onlyOn S c v = some i) = (univ.filter (fun v => c v = i)).map e := by
    ext x
    constructor
    · intro h
      obtain ⟨hx,chosen⟩ := mem_filter.mp h
      exact mem_map.mpr ⟨⟨x,hx⟩,mem_filter.mpr ⟨mem_univ _,by simpa [onlyOn,hx] using chosen⟩,rfl⟩
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp h
      exact mem_filter.mpr ⟨v.property,by simpa [e,onlyOn,v.property] using (mem_filter.mp hv).2⟩
  rw [eq,card_map]

private theorem count_other {r : ℕ} (S T : Finset V) (dis : Disjoint S T) (c : S → Fin r) (i : Fin r) :
    (T.filter (fun v => onlyOn S c v = some i)).card = 0 := by
  rw [card_eq_zero,filter_eq_empty_iff]
  intro v hv
  have out : v ∉ S := fun h => Finset.disjoint_left.mp dis h hv
  simp [onlyOn,out]

/-- When all vertices using this family are on one shore, the signed multiplicity
prescribed for the family implies balanced columns on the actual two shores. -/
theorem balanced_one_shore (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ}
    (f : J.lineGraph.Coloring (Fin r)) (inc : V ↪ W) (S T : Finset V) (dis : Disjoint S T)
    (c : S → Fin r) (safe : ∀ v : S, c v ∈ missingColors J f (inc v))
    (counts : ∀ i, ((univ.filter (fun v => c v = i)).card:ℤ) = demand f (S.map inc) (T.map inc) i) :
    ∀ i, CoreShape.requests (afterVertex J f inc (onlyOn S c)) S i =
      CoreShape.requests (afterVertex J f inc (onlyOn S c)) T i := by
  apply equal_after_vertex
  · intro v i h
    by_cases inS : v ∈ S
    · have eq : c ⟨v,inS⟩ = i := by simpa [onlyOn,inS] using h
      exact eq ▸ safe ⟨v,inS⟩
    · simp [onlyOn,inS] at h
  · intro i
    rw [count_chosen,count_other S T dis,Nat.cast_zero,sub_zero]
    exact counts i

/-- Reversing the shores reverses the signed demand of each color. -/
theorem demand_swap (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ}
    (f : J.lineGraph.Coloring (Fin r)) (S T : Finset W) (i : Fin r) :
    demand f T S i = -demand f S T i := by
  unfold demand
  omega

end Conformability.SignedRequests
