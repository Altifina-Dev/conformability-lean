import Conformability.SignedRequests

/-! Balanced palette columns after subtracting the assigned ordinary vertex colors in §6. -/

namespace Conformability.SignedRequests

open Finset SimpleGraph Overfull Overfull.PaletteBounds
open scoped Classical

variable {V W : Type*} [DecidableEq V] [DecidableEq W] [Fintype W]

/-- Remaining requests from one edge-color family after deleting its ordinary vertex colors. -/
noncomputable def afterVertex (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ}
    (f : J.lineGraph.Coloring (Fin r)) (inc : V ↪ W) (vertex : V → Option (Fin r)) (v : V) :
    Finset (Fin r) := (missingColors J f (inc v)).filter fun i => vertex v ≠ some i

/-- Subtracting exactly the signed demand makes the two request counts equal for
every color. A reserved pair contributes one subtraction on each shore. -/
theorem equal_after_vertex (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ}
    (f : J.lineGraph.Coloring (Fin r)) (inc : V ↪ W) (vertex : V → Option (Fin r))
    (allowed : ∀ v i, vertex v = some i → i ∈ missingColors J f (inc v)) (A B : Finset V)
    (counts : ∀ i, ((A.filter (fun v => vertex v = some i)).card:ℤ) -
      (B.filter (fun v => vertex v = some i)).card = demand f (A.map inc) (B.map inc) i) :
    ∀ i, CoreShape.requests (afterVertex J f inc vertex) A i =
      CoreShape.requests (afterVertex J f inc vertex) B i := by
  intro i
  have shore (S : Finset V) :
      CoreShape.requests (afterVertex J f inc vertex) S i +
      (S.filter (fun v => vertex v = some i)).card + (endpoints f i ∩ S.map inc).card = S.card := by
    let P := S.filter fun v => i ∈ missingColors J f (inc v)
    let T := S.filter fun v => vertex v = some i
    have sub : T ⊆ P := fun v h => mem_filter.mpr ⟨(mem_filter.mp h).1,allowed v i (mem_filter.mp h).2⟩
    have post : S.filter (fun v => i ∈ afterVertex J f inc vertex v) = P \ T := by
      ext v
      simp only [afterVertex,P,T,mem_filter,mem_sdiff]
      tauto
    have cov : (S.filter (fun v => inc v ∈ endpoints f i)).map inc = endpoints f i ∩ S.map inc := by
      ext w
      constructor
      · intro h
        obtain ⟨v,hv,rfl⟩ := mem_map.mp h
        exact mem_inter.mpr ⟨(mem_filter.mp hv).2,mem_map.mpr ⟨v,(mem_filter.mp hv).1,rfl⟩⟩
      · intro h
        obtain ⟨v,hv,eq⟩ := mem_map.mp (mem_inter.mp h).2
        exact mem_map.mpr ⟨v,mem_filter.mpr ⟨hv,by rw [eq]; exact (mem_inter.mp h).1⟩,eq⟩
    have size := requested_add_covered f inc S i
    have cc := congrArg Finset.card cov
    rw [card_map] at cc
    change P.card + (S.filter (fun v => inc v ∈ endpoints f i)).card = S.card at size
    change (S.filter (fun v => i ∈ afterVertex J f inc vertex v)).card + T.card + _ = _
    rw [post,card_sdiff_add_card_eq_card sub,← cc]
    exact size
  have a := shore A
  have b := shore B
  have diff := counts i
  simp only [demand,card_map] at diff
  omega

/-- Each column omits at most two vertices per edge in that color class plus
the vertices receiving that color themselves. -/
theorem after_vertex_exclusion (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ}
    (f : J.lineGraph.Coloring (Fin r)) (inc : V ↪ W) (vertex : V → Option (Fin r))
    (S : Finset V) (i : Fin r) :
    S.card - CoreShape.requests (afterVertex J f inc vertex) S i ≤
      2*(colorClass f i).card + (S.filter (fun v => vertex v = some i)).card := by
  let missed := S.filter fun v => i ∉ afterVertex J f inc vertex v
  have pair : missed ⊆ (S.filter fun v => inc v ∈ endpoints f i) ∪
      (S.filter fun v => vertex v = some i) := by
    intro v hv
    obtain ⟨inS,out⟩ := mem_filter.mp hv
    by_cases eq : vertex v = some i
    · exact mem_union_right _ (mem_filter.mpr ⟨inS,eq⟩)
    · apply mem_union_left
      apply mem_filter.mpr
      exact ⟨inS,(mem_endpoints _ _ _).mpr (fun h => out (mem_filter.mpr ⟨h,eq⟩))⟩
  have split := card_filter_add_card_filter_not (s := S) (fun v => i ∈ afterVertex J f inc vertex v)
  have size := (card_le_card pair).trans (card_union_le _ _)
  have edges := covered_le_twice_class f inc S i
  change (S.filter fun v => inc v ∈ endpoints f i).card ≤ _ at edges
  change CoreShape.requests (afterVertex J f inc vertex) S i + missed.card = S.card at split
  omega

omit [DecidableEq V] [DecidableEq W] in
/-- Deleting the vertex label from its family removes exactly one requested color if
the vertex receives a label in that family. -/
theorem after_vertex_card (J : SimpleGraph W) [DecidableRel J.Adj] {r : ℕ}
    (f : J.lineGraph.Coloring (Fin r)) (inc : V ↪ W) (vertex : V → Option (Fin r))
    (v : V) (allowed : ∀ i, vertex v = some i → i ∈ missingColors J f (inc v)) :
    (afterVertex J f inc vertex v).card + (if (vertex v).isSome then 1 else 0) +
      J.degree (inc v) = r := by
  have deg : J.degree (inc v) ≤ r := by
    simpa only [card_incidenceSet_eq_degree,Fintype.card_fin] using
      Fintype.card_le_of_injective _ (incidentColor_injective J f (inc v))
  have miss := card_missingColors J f (inc v)
  cases eq : vertex v with
  | none => simp [afterVertex,eq,miss]; omega
  | some i =>
    have h : (afterVertex J f inc vertex v) = (missingColors J f (inc v)).erase i := by
      ext j
      simp [afterVertex,eq,and_comm,eq_comm]
    have count := card_erase_add_one (allowed i eq)
    rw [h]
    simp only [Option.isSome_some,↓reduceIte]
    omega

end Conformability.SignedRequests
