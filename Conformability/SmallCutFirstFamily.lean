import Conformability.SmallCutGeometry
import Conformability.UpperBaseMargin
import Conformability.ColorAllocatedEdges
import Conformability.LabelDemandShore

/-! Coloring the internal and private omission edges for §6 Step 2. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges SignedRequests Overfull Overfull.PaletteBounds
open scoped Classical
open private sum_endpoints from Conformability.SignedRequests

variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem zero_center_degree (A : Finset V) (D : ℕ) (cap : ∀ u,G.degree u ≤ D) (v : V) :
    (graph G A ∅ D).degree (.inl v)=D-(crossNeighbors G A v).card := by
  have eq : (remaining G A ∅).neighborFinset v=crossNeighbors G A v := by
    ext x
    simp only [mem_neighborFinset,crossNeighbors,mem_filter]
    change (G.Adj v x ∧ v ∉ (∅ : Finset V) ∧ x ∉ (∅ : Finset V) ∧ ¬(v ∈ A ↔ x ∈ A)) ↔ _
    simp
  have e := (remaining G A ∅).card_neighborFinset_eq_degree v
  rw [eq] at e
  have d := ordinary_degree_add_remaining G A ∅ D cap v (notMem_empty _)
  omega

private theorem new_vertex_degree (A : Finset V) (D : ℕ) (w : Unit ⊕ Leaf G D) :
    (graph G A ∅ D).degree (.inr w) ≤ 1 := by
  let J := graph G A ∅ D
  rcases w with z|p
  · have eq : J.neighborFinset (.inr (.inl z))=∅ := by
      ext v
      simp only [mem_neighborFinset,notMem_empty,iff_false]
      rcases v with v|v
      · exact notMem_empty v
      · exact id
    rw [← card_neighborFinset_eq_degree,eq,card_empty]
    omega
  · have eq : J.neighborFinset (.inr (.inr p))={Sum.inl p.1} := by
      ext v
      rw [mem_neighborFinset,mem_singleton]
      rcases v with x|w
      · change p.1=x ↔ Sum.inl x=Sum.inl p.1
        simp [eq_comm]
      · change False ↔ Sum.inr w=Sum.inl p.1
        simp
    rw [← card_neighborFinset_eq_degree,eq,card_singleton]

/-- In the small branch the auxiliary graph with no exceptional vertices is
itself edge-colorable with m+1 colors. This includes all private omissions. -/
theorem small_cut_edge_colorable (A : Finset V) (D m : ℕ) (cap : ∀ u,G.degree u ≤ D)
    (aSize : A.card=D) (bSize : Aᶜ.card+1=D) (missing : edgeCutSize G A+m=A.card*Aᶜ.card) :
    (graph G A ∅ D).lineGraph.Colorable (m+1) := by
  let J := graph G A ∅ D
  let H := missingGraph G A
  have count := missing_edge_count G A
  change H.edgeFinset.card+_=_ at count
  have d (v : V) : J.degree (.inl v) ≤ H.degree v+1 := by
    have eq := zero_center_degree G A D cap v
    change J.degree (.inl v)=D-(crossNeighbors G A v).card at eq
    have h := missing_degree G A v
    change H.degree v+_=_ at h
    split at h <;> omega
  have bound (v : Vertex G D) : J.degree v ≤ m+1 := by
    rcases v with v|w
    · have h := card_le_card (H.incidenceFinset_subset v)
      rw [card_incidenceFinset_eq_degree] at h
      have := d v
      omega
    · exact (new_vertex_degree G A D w).trans (by omega)
  apply edge_color_of_degree_sums J (m+1) bound
  rintro (v|w) (x|y) adj
  · have eq : v∈A ↔ x∈A := by simpa [keep] using adj.2
    have h := same_shore_missing_degrees G A m missing v x adj.1.ne eq
    change H.degree v+H.degree x ≤ m at h
    have := d v
    have := d x
    omega
  · have := bound (.inl v)
    have p := new_vertex_degree G A D y
    change J.degree (.inr y) ≤ 1 at p
    omega
  · have := bound (.inl x)
    have p := new_vertex_degree G A D w
    change J.degree (.inr w) ≤ 1 at p
    omega
  · cases w <;> cases y <;> exact False.elim adj

/-- The first family can be chosen so that every color covers at least two
original vertices of A, and at most floor(D/2)+3 when m is positive. -/
theorem small_first_family (A : Finset V) (D m : ℕ) (cap : ∀ u,G.degree u ≤ D)
    (aSize : A.card=D) (bSize : Aᶜ.card+1=D) (missing : edgeCutSize G A+m=A.card*Aᶜ.card)
    (small : 100*(m+1)<D) :
    let L : Finset (Vertex G D) := A.map Function.Embedding.inl
    ∃ f : (graph G A ∅ D).lineGraph.Coloring (Fin (m+1)), ∀ i,
      2 ≤ (endpoints f i ∩ L).card ∧ (0<m → (endpoints f i ∩ L).card ≤ D/2+3) := by
  intro L
  obtain ⟨f⟩ := small_cut_edge_colorable G A D m cap aSize bSize missing
  obtain ⟨g,balance,_⟩ := lemma_6_1 _ _ f (Nat.succ_pos _) L ∅ (by simp)
  let s (i : Fin (m+1)) := (endpoints g i ∩ L).card
  have sp (i j) : s i ≤ s j+2 := by
    have h := (abs_le.mp (balance i j)).2
    simp only [inter_empty,card_empty,Nat.cast_zero,sub_zero] at h
    change (s i:ℤ)-s j ≤ 2 at h
    omega
  have total : ∑ i,s i=D+m := by
    rw [show (∑ i,s i)=∑ v ∈ L,(graph G A ∅ D).degree v from sum_endpoints g L]
    dsimp only [L]
    rw [sum_map]
    change (∑ v ∈ A,(graph G A ∅ D).degree (.inl v)) = D+m
    simp_rw [zero_center_degree G A D cap]
    have h := shore_deficit_sum G A D cap
    have q := congrArg (fun t => A.card*t) bSize
    rw [Nat.mul_add,Nat.mul_one] at q
    omega
  refine ⟨g,fun i => ⟨?_,?_⟩⟩
  · change 2 ≤ s i
    by_contra! h
    have lim := sum_le_sum (s := (univ : Finset (Fin (m+1)))) (g := fun _ => 3)
      (fun j _ => (sp j i).trans (by omega))
    simp only [total,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_id] at lim
    omega
  · intro hm
    apply magnitude_bound s (D+m) (D/2+3) (Nat.succ_pos _) total sp _ (by omega)
    have lim := Nat.mul_le_mul_right (D/2) (show 2≤m+1 by omega)
    rw [show D/2+3-2=D/2+1 by omega,Nat.mul_add,Nat.mul_one]
    omega

end Conformability.BipartiteAuxiliary
