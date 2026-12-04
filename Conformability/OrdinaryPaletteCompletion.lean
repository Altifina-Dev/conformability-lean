import Conformability.ExceptionalCutFinish
import Conformability.AllocatedCompatibility
import Conformability.BipartitePaletteTransport

/-! Completing the residual bipartite graph with exceptional vertices and an optional reserved pair. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical

def firstLabel {I J : Type*} : I ⊕ J → Option I := Sum.elim some (fun _ => none)
def secondLabel {I J : Type*} : I ⊕ J → Option J := Sum.elim (fun _ => none) some

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev ordinaryInclusion (U : Finset V) (D : ℕ) : Ordinary U ↪ Vertex G D :=
  (Function.Embedding.subtype (fun v => v ∉ U)).trans Function.Embedding.inl

/-- All remaining edges can be colored after the ordinary vertices receive
proper labels with the signed multiplicities. Both ordinary shores may use a
common color on a reserved pair. All exceptional edges and vertices keep their
prescribed colors. -/
theorem complete_ordinary_palettes :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj] (A U : Finset V) (D k l t M E : ℕ)
      (F : Finset (Sym2 (Vertex G D)))
      (f : (part (graph G A U D) F).lineGraph.Coloring (Fin k))
      (g : (part (graph G A U D) ((graph G A U D).edgeFinset \ F)).lineGraph.Coloring (Fin l))
      (vc : G.Coloring (Fin k ⊕ Fin l)),
      let inc := ordinaryInclusion G U D
      let S := shore A U
      let T := shore Aᶜ U
      let left := fun v : Ordinary U => firstLabel (vc v.val)
      let right := fun v : Ordinary U => secondLabel (vc v.val)
      let s := max S.card T.card
      k+l = D+1 → (∀ v, G.degree v ≤ D) → (∀ v ∉ U, D-(crossNeighbors G A v).card ≤ t) →
      N ≤ s → 5*s ≤ 6*(D-t-U.card) → (t+U.card+1:ℕ) ≤ η*s → (2*E+M:ℕ) ≤ η*s →
      (∀ u : U, vc u.val=centerLabels G A U D (join_edge_colors _ F f g) u) →
      (∀ v i, left v=some i → i ∈ missingColors _ f (inc v)) →
      (∀ v i, right v=some i → i ∈ missingColors _ g (inc v)) →
      (∀ i, ((S.filter (fun v => left v=some i)).card:ℤ)-(T.filter (fun v => left v=some i)).card =
        demand f (S.map inc) (T.map inc) i) →
      (∀ i, ((S.filter (fun v => right v=some i)).card:ℤ)-(T.filter (fun v => right v=some i)).card =
        demand g (S.map inc) (T.map inc) i) →
      (∀ i, (colorClass f i).card ≤ E) → (∀ i, (colorClass g i).card ≤ E) →
      (∀ i, (univ.filter (fun v => left v=some i)).card ≤ M) →
      (∀ i, (univ.filter (fun v => right v=some i)).card ≤ M) →
      Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨η,hη,N,finish⟩ := bipartite_palette_on_finite_types (1/2) (by norm_num) 3 (by decide) (by decide)
  refine ⟨η,hη,N,?_⟩
  intro V _ _ G _ A U D k l t M E F f g vc inc S T left right s size cap small large dense
    rowLimit colLimit exceptional safeL safeR countL countR edgeL edgeR vertexL vertexR
  let J := graph G A U D
  let K := core G A U
  let P (v : Ordinary U) := (afterVertex _ f inc left v).disjSum (afterVertex _ g inc right v)
  let joined := join_edge_colors J F f g
  have pair (v : Ordinary U) : (P v).card+J.degree (inc v)+1=k+l := by
    have a := after_vertex_card _ f inc left v (safeL v)
    have b := after_vertex_card _ g inc right v (safeR v)
    have z := complementary_degrees (graph G A U D) F (inc v)
    rw [show (P v).card=(afterVertex _ f inc left v).card+(afterVertex _ g inc right v).card from card_disjSum ..]
    have one : (if (left v).isSome then 1 else 0)+(if (right v).isSome then 1 else 0)=1 := by
      cases eq : vc v.val <;> simp [left,right,firstLabel,secondLabel,eq]
    dsimp only [J] at *
    omega
  have row (v : Ordinary U) : (P v).card=K.degree v := by
    rw [core_degree]
    have := pair v
    have total := ordinary_degree_add_remaining G A U D cap v.val v.property
    change J.degree (inc v)+(remaining G A U).degree v.val=D at total
    omega
  have used (v : Ordinary U) : Fintype.card (Fin k ⊕ Fin l)-(P v).card ≤ t+U.card+1 := by
    have p := pair v
    have d := ordinary_degree_le G A U D cap v.property
    change J.degree (inc v) ≤ D-(crossNeighbors G A v.val).card+U.card at d
    have := small v.val v.property
    rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]
    omega
  have cols (i : Fin k ⊕ Fin l) : (S.filter (fun v => i ∈ P v)).card=(T.filter (fun v => i ∈ P v)).card := by
    rcases i with c|c
    · simpa [P,CoreShape.requests] using equal_after_vertex _ f inc left safeL S T countL c
    · simpa [P,CoreShape.requests] using equal_after_vertex _ g inc right safeR S T countR c
  have omitted (X : Finset (Ordinary U)) (i : Fin k ⊕ Fin l) : X.card-(X.filter (fun v => i ∈ P v)).card ≤ 2*E+M := by
    rcases i with c|c
    · have h := after_vertex_exclusion _ f inc left X c
      have z := (card_le_card (filter_subset_filter (fun v => left v=some c) (subset_univ X))).trans (vertexL c)
      simpa only [P,Finset.inl_mem_disjSum,CoreShape.requests] using h.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (edgeL c)) z)
    · have h := after_vertex_exclusion _ g inc right X c
      have z := (card_le_card (filter_subset_filter (fun v => right v=some c) (subset_univ X))).trans (vertexR c)
      simpa only [P,Finset.inr_mem_disjSum,CoreShape.requests] using h.trans (Nat.add_le_add (Nat.mul_le_mul_left 2 (edgeR c)) z)
  have bip := core_bipartite G A U
  have cover : S ∪ T=univ := by
    ext v
    simp only [mem_union,S,T,mem_shore,mem_compl,mem_univ,iff_true]
    exact Classical.em _
  have walks (u : Ordinary U) (hu : u ∈ S) (v : Ordinary U) (hv : v ∈ T) :
      (1/2:ℝ)*(max S.card T.card:ℕ)^(3-1:ℕ) ≤ ((K.finsetWalkLength 3 u v).card:ℝ) := by
    have d : 5*max (A \ U).card (Aᶜ \ U).card ≤ 6*(D-t-U.card) := by simpa [s,S,T] using dense
    simpa [S,T] using core_half_walks G A U D t cap small d (mem_shore.mp hu) (mem_compl.mp (mem_shore.mp hv))
  obtain ⟨r,real⟩ := finish K S T P (by exact_mod_cast bip.1) cover (fun _ _ h => bip.2 h)
    (by simpa using (show 0 < k+l by omega)) large row (fun v => le_trans (by exact_mod_cast used v) rowLimit)
    (fun i => ⟨cols i,le_trans (by exact_mod_cast omitted S i) colLimit,le_trans (by exact_mod_cast omitted T i) colLimit⟩)
    walks
  have raw (v : Ordinary U) (i : Fin k ⊕ Fin l) (hi : i ∈ P v) :
      i ∈ (missingColors _ f (inc v)).disjSum (missingColors _ g (inc v)) ∧ vc v.val ≠ i := by
    rcases i with c|c <;> cases eq : vc v.val <;> simp [P,afterVertex,left,right,firstLabel,secondLabel,eq] at hi ⊢ <;> tauto
  apply finish_exceptional_cut G A U D (by simpa using size) vc joined exceptional _ r
  · intro v e x
    have h := raw v (r e) ((real v (r e)).mpr ⟨e,x,rfl⟩)
    exact ⟨h.2,fun b hb => joined_avoids J F f g b (inc v) hb _ h.1⟩
  · intro v out e ev
    let x : Ordinary U := ⟨v,out⟩
    have label : vc v ∈ (missingColors _ f (inc x)).disjSum (missingColors _ g (inc x)) := by
      cases eq : vc v with
      | inl c => simpa only [Finset.inl_mem_disjSum] using safeL x c (by simp [x,left,firstLabel,eq])
      | inr c => simpa only [Finset.inr_mem_disjSum] using safeR x c (by simp [x,right,secondLabel,eq])
    exact (joined_avoids J F f g e (inc x) ev _ label).symm

end Conformability.BipartiteAuxiliary
