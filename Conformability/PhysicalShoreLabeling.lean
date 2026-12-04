import Conformability.ShoreExceptionBudget
import Conformability.PhysicalShoreDegrees
import Conformability.PreparedVertexLabels

/-! Assigning the actual ordinary vertices of a shore around exceptional vertex colors. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical

variable {V L : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every surviving position receives a prescribed label. The color is missing
from its own incident auxiliary edges, its ordinary color class is independent,
and no neighbor of an exceptional center gets the center's color. -/
theorem color_physical_shore (A U S : Finset V) (D r t g heavy k E : ℕ)
    (F : Finset (Sym2 (Vertex G D))) (f : (part (graph G A U D) F).lineGraph.Coloring (Fin r))
    (owners : U ↪ L) (tag : Fin r ↪ L) (m : Fin r → ℕ)
    (cap : ∀ v, G.degree v ≤ D) (best : ∀ T, edgeCutSize G T ≤ edgeCutSize G A)
    (side : S ⊆ A ∨ S ⊆ Aᶜ) (outside : Disjoint S U) (half : 2*t ≤ D)
    (high : ∀ u ∈ U, t < D-(crossNeighbors G A u).card)
    (low : ∀ v ∈ S, D-(crossNeighbors G A v).card ≤ t)
    (total : ∑ i,m i=S.card) (mult : ∀ i, m i ≤ k) (edges : ∀ i, (colorClass f i).card ≤ E)
    (budget : Fintype.card V*D < (g+1)*(heavy+1)+2*edgeCutSize G A)
    (choices : D-t+heavy+2*E+U.card*k+k*g ≤ S.card)
    (room : U.card*k+(t+U.card)*k+2*E+2*t*k < S.card) :
    ∃ c : (onShore G S).Coloring (Fin r), (∀ i, (univ.filter (fun v => c v=i)).card=m i) ∧
      (∀ v, c v ∈ missingColors _ f (Sum.inl v.val)) ∧
      ∀ (u : U) (v : S), G.Adj u.val v.val → tag (c v) ≠ owners u := by
  let inc := shoreInclusion G D S
  let X := univ.filter (fun i : Fin r => ∃ u : U, owners u=tag i)
  let pick (i : X) := ((mem_filter.mp i.property).2 : ∃ u : U, owners u=tag i.val).choose
  have eqPick (i : X) : owners (pick i)=tag i.val := ((mem_filter.mp i.property).2 :
    ∃ u : U, owners u=tag i.val).choose_spec
  have bound : X.card ≤ U.card := by
    have inj : Function.Injective pick := by
      intro i j eq
      exact Subtype.ext (tag.injective ((eqPick i).symm.trans ((congrArg owners eq).trans (eqPick j))))
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective pick inj
  let N (i : Fin r) : Finset S := if hi : i ∈ X then
    univ.filter (fun v => G.Adj (pick ⟨i,hi⟩).val v.val) else ∅
  let B (v : S) := (missingColors (part (graph G A U D) F) f (Sum.inl v.val))ᶜ
  have deg (v : S) : (onShore G S).degree v ≤ t := (shore_degree_deficit G A S D cap side v).trans (low v.val v.property)
  have row (v : S) : (B v).card ≤ t+U.card := by
    have out : v.val ∉ U := fun h => Finset.disjoint_left.mp outside v.property h
    have e := (part (graph G A U D) F).degree_le_of_le (v := Sum.inl v.val) (part_le (graph G A U D) F)
    have h := ordinary_degree_le G A U D cap out
    have d := low v.val v.property
    have inside : (part (graph G A U D) F).degree (Sum.inl v.val) ≤ r := by
      simpa only [card_incidenceSet_eq_degree,Fintype.card_fin] using
        Fintype.card_le_of_injective _ (incidentColor_injective (part (graph G A U D) F) f (Sum.inl v.val))
    dsimp only [B]
    rw [card_compl,Fintype.card_fin,card_missingColors]
    omega
  have col (i : Fin r) : (univ.filter (fun v => i ∈ B v)).card ≤ 2*E := by
    have eq : univ.filter (fun v => i ∈ B v) = univ.filter (fun v => inc v ∈ endpoints f i) := by
      ext v
      simp [B,mem_endpoints,inc,shoreInclusion]
    rw [eq]
    exact (covered_le_twice_class f inc univ i).trans (Nat.mul_le_mul_left 2 (edges i))
  have neigh (i : Fin r) (hi : i ∈ X) : (N i).card ≤ D-t := by
    simp only [N,hi,↓reduceDIte]
    exact shore_center_neighbors G A S D t cap best half side _ (high _ (pick ⟨i,hi⟩).property)
  have number := Nat.mul_le_mul_right k bound
  obtain ⟨c,count,safe,special⟩ := ExceptionalLabels.color_away_from_centers (onShore G S)
    X N m B k (t+U.card) (2*E) t g heavy (D-t) (by simpa using total) mult row col deg
    (shore_heavy_bound G A S D g heavy cap side budget) neigh (by simp only [Fintype.card_coe]; omega)
    (by simp only [Fintype.card_coe]; omega)
  refine ⟨c,count,fun v => by simpa [B] using safe v,?_⟩
  intro u v adj eq
  have hx : c v ∈ X := mem_filter.mpr ⟨mem_univ _,u,eq.symm⟩
  have same : pick ⟨c v,hx⟩=u := owners.injective ((eqPick _).trans eq)
  have mem : v ∈ N (c v) := by
    simp only [N,hx,↓reduceDIte,same,mem_filter,mem_univ,true_and]
    exact adj
  exact special _ hx v rfl mem

end Conformability.BipartiteAuxiliary
