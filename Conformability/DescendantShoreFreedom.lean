import Conformability.MatchingRefinements
import Conformability.ColorSparseAuxiliary

namespace Conformability

open Finset
open scoped Classical

variable {E C J L R : Type*} [Fintype E] [Fintype C] [Fintype J]

omit [Fintype C] [Fintype J] in
/-- At the two ends of a same-shore edge there are at most two edges of
any original matching. This remains true when these edges are counted by
the distinct descendant labels they forbid. -/
theorem descendant_hits {W : Type*} (w : E → W) (c : E → C) (f : E → J) (o : J → C)
    (matching : ∀ e e', c e = c e' → w e = w e' → e=e') (back : ∀ e, o (f e) = c e)
    (s : Finset W) (i : C) :
    (((univ.filter (fun e => w e ∈ s)).image f).filter (fun j => o j = i)).card ≤ s.card := by
  classical
  let T := (univ.filter (fun e : E => w e ∈ s ∧ c e = i))
  have sub : ((univ.filter (fun e => w e ∈ s)).image f).filter (fun j => o j = i) ⊆ T.image f := by
    intro j hj
    obtain ⟨hit,old⟩ := mem_filter.mp hj
    obtain ⟨e,he,rfl⟩ := mem_image.mp hit
    exact mem_image.mpr ⟨e,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp he).2,(back e).symm.trans old⟩,rfl⟩
  apply (card_le_card sub).trans (card_image_le.trans _)
  apply card_le_card_of_injOn w
  · intro e he; exact (mem_filter.mp he).2.1
  · intro e he e' he' eq; exact matching e e' ((mem_filter.mp he).2.2.trans (mem_filter.mp he').2.2.symm) eq

omit [Fintype E] in
/-- Each ancestor contributes at most two forbidden descendants. Only an
ancestor with exactly two descendants can exceed half its class size by
two halves. The sum bounds the number of labels available at the ends. -/
theorem descendant_free_count (o : J → C) (hit : Finset J) (exceptional : Finset C)
    (few : ∀ i, (hit.filter (fun j => o j = i)).card ≤ 2)
    (exception : ∀ i, (requestClass o i).card = 2 → i ∈ exceptional) :
    Fintype.card J ≤ Fintype.card C + exceptional.card + 2*hitᶜ.card := by
  classical
  let h (i : C) := (hit.filter (fun j => o j = i)).card
  let n (i : C) := (requestClass o i).card
  let x (i : C) : ℕ := if i ∈ exceptional then 1 else 0
  have term (i : C) : 2*h i ≤ n i+1+x i := by
    have le : h i ≤ n i := card_le_card (fun j hj => mem_requestClass.mpr (mem_filter.mp hj).2)
    have two : h i ≤ 2 := few i
    by_cases hn : n i = 2
    · have he := exception i hn
      simp only [x,he,ite_true]; omega
    · omega
  have sumH : (∑ i, h i) = hit.card := by
    simpa [h] using sum_card_fiberwise_eq_card_filter hit (univ : Finset C) o
  have sumN : (∑ i, n i) = Fintype.card J := by
    simpa [n,requestClass] using sum_card_fiberwise_eq_card_filter (univ : Finset J) (univ : Finset C) o
  have sumX : (∑ i, x i) = exceptional.card := by simp [x]
  have total := sum_le_sum (s := (univ : Finset C)) (fun i _ => term i)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,sumH,sumN,sumX] at total
  simp at total
  have size := card_add_card_compl hit
  omega

end Conformability
