import Conformability.Exchange
import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.Hall.Finite

/-! Initial omissions and the Tutte barrier in Theorem 3.8. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {D : ℕ}

/-- Every supported saturated coloring admits legal omissions. This part of
Theorem 3.8 precedes the choice of any large-color matching. -/
theorem exists_legal_omissions {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : SaturatedSupported Y c) (hY : ∀ y ∈ Y, G.degree y < D) :
    ∃ O : V → Finset (Fin (D+1)), LegalOmissions c O := by
  let even (i : Fin (D+1)) := colorClassSize (fun v => c v) i % 2 = 0
  let I := {i : Fin (D+1) // even i}
  let P := (v : V) × Fin (D - G.degree v)
  let row (i : I) := univ.filter (fun p : P => c p.1 ≠ i.val)
  have size : Fintype.card I = Fintype.card P := by
    change Fintype.card {i // even i} = Fintype.card ((v : V) × Fin (D-G.degree v))
    rw [Fintype.card_subtype, Fintype.card_sigma, card_filter]
    simp only [Fintype.card_fin]
    change _ = deficiency G D
    rw [← hc.1]
    apply sum_congr rfl
    intro i _
    change (if even i then 1 else 0) = evenClassIndicator (colorClassSize (fun v => c v) i)
    unfold even evenClassIndicator
    split_ifs <;> omega
  have hall (T : Finset I) : T.card ≤ (T.biUnion row).card := by
    by_cases small : T.card ≤ 1
    · by_cases emp : T = ∅
      · simp [emp]
      have hpos := card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
      obtain ⟨i,hi⟩ := card_eq_one.mp (by omega : T.card = 1)
      obtain ⟨y,hy,hc'⟩ := hc.2 i.val i.property
      let p : P := ⟨y,⟨0,by have := hY y hy; omega⟩⟩
      have hp : p ∈ row i := mem_filter.mpr ⟨mem_univ _,hc'⟩
      have hpos := card_pos.mpr (show (row i).Nonempty from ⟨p,hp⟩)
      simpa [hi] using hpos
    · obtain ⟨i,hi,j,hj,hij⟩ := one_lt_card.mp (by omega : 1 < T.card)
      have full : T.biUnion row = univ := by
        apply eq_univ_of_forall
        intro p
        by_cases h : c p.1 = i.val
        · exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨mem_univ _,
            fun eq => hij (Subtype.ext (h.symm.trans eq))⟩⟩
        · exact mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,h⟩⟩
      rw [full,card_univ,← size]
      exact card_le_univ _
  obtain ⟨f,inj,allowed⟩ := (all_card_le_biUnion_card_iff_existsInjective' row).mp hall
  have onto := (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,size⟩ |>.2
  let e : I ≃ P := Equiv.ofBijective f ⟨inj,onto⟩
  let label (p : P) := (e.symm p).val
  let O (v : V) := univ.image (fun t : Fin (D-G.degree v) => label ⟨v,t⟩)
  have right (p : P) : c p.1 ≠ label p := by
    have h := (mem_filter.mp (allowed (e.symm p))).2
    change c (e (e.symm p)).1 ≠ label p at h
    simpa using h
  have place (i : I) (v : V) : i.val ∈ O v ↔ (e i).1 = v := by
    constructor
    · intro h
      obtain ⟨t,_,he⟩ := mem_image.mp h
      have h' : e.symm ⟨v,t⟩ = i := Subtype.ext he
      have heq : e i = ⟨v,t⟩ := by rw [← h',e.apply_symm_apply]
      exact congrArg Sigma.fst heq
    · intro he
      rcases hp : e i with ⟨v',t⟩
      change (e i).1 = v at he
      rw [hp] at he
      change v' = v at he
      subst v'
      refine mem_image.mpr ⟨t,mem_univ _,?_⟩
      change (e.symm ⟨v,t⟩).val = _
      rw [← hp,e.symm_apply_apply]
  refine ⟨O,⟨?_,?_,?_⟩⟩
  · intro v
    have hi : Function.Injective (fun t : Fin (D-G.degree v) => label ⟨v,t⟩) := by
      intro t t' h
      have eq := e.symm.injective (Subtype.ext h)
      exact Sigma.mk.inj_iff.mp eq |>.2 |> eq_of_heq
    simp [O,card_image_of_injective _ hi]
  · intro i
    by_cases h : even i
    · let j : I := ⟨i,h⟩
      have col : univ.filter (fun v => i ∈ O v) = {(e j).1} := by
        ext v
        simp only [mem_filter,mem_univ,true_and,mem_singleton]
        exact (place j v).trans eq_comm
      rw [col,card_singleton]
      change 1 = evenClassIndicator (colorClassSize (fun v => c v) i)
      simp [evenClassIndicator,show colorClassSize (fun v => c v) i % 2 = 0 from h]
    · have col : univ.filter (fun v => i ∈ O v) = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro v hv
        obtain ⟨t,_,he⟩ := mem_image.mp ((mem_filter.mp hv).2)
        exact h (he ▸ (e.symm ⟨v,t⟩).property)
      rw [col,card_empty]
      change 0 = evenClassIndicator (colorClassSize (fun v => c v) i)
      change colorClassSize (fun v => c v) i % 2 ≠ 0 at h
      unfold evenClassIndicator
      omega
  · intro v hv
    obtain ⟨t,_,he⟩ := mem_image.mp hv
    exact right ⟨v,t⟩ he.symm

/-- The graph on vertices still requesting color i, after previously used
edges have been removed. -/
def requestGraph (G : SimpleGraph V) (W : Finset V) (used : Set (Sym2 V)) :=
  (G.deleteEdges used).induce {v | v ∉ W}

private theorem components_le_order {U : Type*} [Finite U] (R : SimpleGraph U) :
    R.oddComponents.ncard ≤ Nat.card U := by
  have sub := Set.ncard_le_ncard (Set.subset_univ R.oddComponents)
  rw [Set.ncard_univ] at sub
  exact sub.trans (Nat.card_le_card_of_surjective R.connectedComponentMk (fun c => c.exists_rep))

/-- The exact numerical Tutte witness used by Theorem 3.8. On an even
remaining order failure supplies two excess odd components, and bounds the
order of the barrier by the number of unexcluded vertices. -/
theorem requestGraph_tutte_barrier (G : SimpleGraph V) (W : Finset V) (used : Set (Sym2 V))
    (even : Even (Fintype.card V - W.card))
    (fails : ∀ M : (requestGraph G W used).Subgraph, ¬ M.IsPerfectMatching) :
    ∃ X : Set {v : V // v ∉ W},
      X.ncard + 2 ≤ ((⊤ : (requestGraph G W used).Subgraph).deleteVerts X).coe.oddComponents.ncard ∧
      2 * X.ncard + 2 ≤ Fintype.card V - W.card := by
  let R := requestGraph G W used
  have vertices : Nat.card {v : V // v ∉ W} = Fintype.card V - W.card := by
    rw [Nat.card_eq_fintype_card,Fintype.card_subtype_compl,Fintype.card_coe]
  have ev : Even (Nat.card {v : V // v ∉ W}) := vertices ▸ even
  obtain ⟨X,hX⟩ := R.exists_isTutteViolator fails ev
  let K := ((⊤ : R.Subgraph).deleteVerts X)
  have orderK : Nat.card K.verts = Xᶜ.ncard := by
    rw [Nat.card_coe_set_eq]
    apply congrArg Set.ncard
    ext v
    simp [K]
  have sum := Set.ncard_add_ncard_compl X
  have parity := K.coe.odd_ncard_oddComponents
  rw [orderK] at parity
  have same := Set.odd_ncard_compl_iff ev X
  have excess : X.ncard + 2 ≤ K.coe.oddComponents.ncard := by
    change X.ncard < K.coe.oddComponents.ncard at hX
    rw [Nat.odd_iff, Nat.odd_iff] at parity same
    omega
  have le := components_le_order K.coe
  rw [orderK] at le
  have remaining : X.ncard + Xᶜ.ncard = Fintype.card V - W.card := sum.trans vertices
  exact ⟨X,excess,by omega⟩

/-- A family whose (i)-th ambient subgraph matches exactly the vertices
requesting that color, with disjoint edge sets for all chosen colors. -/
def DisjointRequestMatchings {L : Type*} (G : SimpleGraph V) (W : L → Finset V)
    (S : Finset L) (M : L → G.Subgraph) : Prop :=
  (∀ i ∈ S, (M i).IsMatching ∧ (M i).verts = {v | v ∉ W i}) ∧
  ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Disjoint (M i).edgeSet (M j).edgeSet

/-- Edges already occupied by the chosen colors. -/
def matchedEdges {L : Type*} (S : Finset L) (M : L → G.Subgraph) : Set (Sym2 V) :=
  {e | ∃ i ∈ S, e ∈ (M i).edgeSet}

omit [Fintype V] [DecidableRel G.Adj] in
private theorem lift_request_matching {W : Finset V} {used : Set (Sym2 V)}
    {N : (requestGraph G W used).Subgraph} (perfect : N.IsPerfectMatching) :
    ∃ M : G.Subgraph, M.IsMatching ∧ M.verts = {v | v ∉ W} ∧ Disjoint M.edgeSet used := by
  let f : requestGraph G W used →g G :=
    ⟨Subtype.val, fun h => (SimpleGraph.deleteEdges_adj.mp h).1⟩
  refine ⟨N.map f,perfect.1.map f Subtype.val_injective,?_,?_⟩
  · ext v
    exact ⟨fun ⟨x,_,e⟩ => e ▸ x.property,fun h => ⟨⟨v,h⟩,perfect.2 _,rfl⟩⟩
  · apply Set.disjoint_left.mpr
    intro e he
    induction e using Sym2.inductionOn with
    | _ v w =>
      obtain ⟨a,b,hab,rfl,rfl⟩ := (show (N.map f).Adj v w from he)
      exact (SimpleGraph.deleteEdges_adj.mp (N.adj_sub hab)).2

/-- Maximize the partial family over subsets of the selected colors. If it
does not cover the whole palette, any missing color has a Tutte witness in
the graph obtained after deleting exactly the earlier matching edges. -/
theorem disjoint_request_matchings_or_barrier {L : Type*} (G : SimpleGraph V)
    (W : L → Finset V) (I : Finset L)
    (ev : ∀ i ∈ I, Even (Fintype.card V - (W i).card)) :
    (∃ M, DisjointRequestMatchings G W I M) ∨
    ∃ S ⊆ I, ∃ M, DisjointRequestMatchings G W S M ∧ ∃ i ∈ I, i ∉ S ∧
      ∃ X : Set {v : V // v ∉ W i},
        X.ncard + 2 ≤ ((⊤ : (requestGraph G (W i) (matchedEdges S M)).Subgraph).deleteVerts X).coe.oddComponents.ncard ∧
        2 * X.ncard + 2 ≤ Fintype.card V - (W i).card := by
  classical
  let F := I.powerset.filter (fun S => ∃ M, DisjointRequestMatchings G W S M)
  have nonempty : F.Nonempty := by
    refine ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),fun i => (⊥ : G.Subgraph),?_⟩⟩
    simp [DisjointRequestMatchings]
  obtain ⟨S,hS,maximum⟩ := exists_max_image F card nonempty
  obtain ⟨hSI,M,hM⟩ := mem_filter.mp hS
  have sub : S ⊆ I := mem_powerset.mp hSI
  by_cases all : I ⊆ S
  · exact Or.inl ⟨M,Subset.antisymm all sub ▸ hM⟩
  obtain ⟨i,hi,missing⟩ := Finset.not_subset.mp all
  refine Or.inr ⟨S,sub,M,hM,i,hi,missing,requestGraph_tutte_barrier G _ _ (ev i hi) ?_⟩
  intro N hN
  obtain ⟨P,hP,vertices,free⟩ := lift_request_matching hN
  let M' (j : L) := if j = i then P else M j
  have enlarged : insert i S ∈ F := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hi sub),M',?_,?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | old
      · simpa [M'] using And.intro hP vertices
      · simpa [M',show j ≠ i from fun e => missing (e ▸ old)] using hM.1 j old
    · have unused (j : L) (hj : j ∈ S) : Disjoint P.edgeSet (M j).edgeSet :=
        Set.disjoint_left.mpr fun e he hj' => Set.disjoint_left.mp free he ⟨j,hj,hj'⟩
      intro j hj k hk ne
      rcases mem_insert.mp hj with rfl | oldj
      · have hk' := (mem_insert.mp hk).resolve_left ne.symm
        simpa [M',ne.symm] using unused k hk'
      rcases mem_insert.mp hk with rfl | oldk
      · simpa [M',ne] using (unused j oldj).symm
      simpa [M',show j ≠ i from fun e => missing (e ▸ oldj),
        show k ≠ i from fun e => missing (e ▸ oldk)] using hM.2 j oldj k oldk ne
  have impossible := maximum _ enlarged
  rw [card_insert_of_notMem missing] at impossible
  omega

open private augmented_size from Conformability.Exchange

/-- Under the manuscript's saturation hypotheses, the augmented classes have
odd sizes and use exactly one position per vertex and one per deficiency.
The last inequality bounds the number of large colors by this total. -/
theorem augmented_class_budget {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : SaturatedSupported Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (q : ℕ) (I : Finset (Fin (D+1))) (big : ∀ i ∈ I, q ≤ (augmentedClass c O i).card) :
    (∀ i, Odd (augmentedClass c O i).card) ∧
    (∑ i, (augmentedClass c O i).card) = Fintype.card V + deficiency G D ∧
    I.card * q ≤ Fintype.card V + deficiency G D := by
  classical
  have sizes (i : Fin (D+1)) : (augmentedClass c O i).card =
      colorClassSize (fun v => c v) i + evenClassIndicator (colorClassSize (fun v => c v) i) :=
    augmented_size c hO i
  have total : (∑ i, (augmentedClass c O i).card) = Fintype.card V + deficiency G D := by
    simp_rw [sizes]
    rw [sum_add_distrib,sum_colorClassSize]
    exact congrArg (Fintype.card V + ·) hc.1
  refine ⟨fun i => ?_, total, ?_⟩
  · rw [sizes,Nat.odd_iff]
    unfold evenClassIndicator
    omega
  · rw [← total]
    calc
      I.card * q = ∑ _ ∈ I, q := by simp
      _ ≤ ∑ i ∈ I, (augmentedClass c O i).card := sum_le_sum big
      _ ≤ _ := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _

/-- Apply the partial-family alternative to the actual legal omissions.
The deficiency and upper degree regime give the numerical bounds on the
failing color and its separator immediately following Tutte's theorem. -/
theorem augmented_matchings_or_barrier {Y : Finset V} (c : G.Coloring (Fin (D+1)))
    (hc : ExtremalSaturated Y c) {O : V → Finset (Fin (D+1))} (hO : LegalOmissions c O)
    (odd : Odd (Fintype.card V)) (order : Fintype.card V + 1 ≤ 2 * D)
    (room : D+1 + deficiency G D ≤ Fintype.card V) (I : Finset (Fin (D+1))) :
    (∃ M, DisjointRequestMatchings G (augmentedClass c O) I M) ∨
    ∃ S ⊆ I, ∃ M, DisjointRequestMatchings G (augmentedClass c O) S M ∧ ∃ i ∈ I, i ∉ S ∧
      ∃ X : Set {v : V // v ∉ augmentedClass c O i},
        X.ncard + 2 ≤ ((⊤ : (requestGraph G (augmentedClass c O i)
          (matchedEdges S M)).Subgraph).deleteVerts X).coe.oddComponents.ncard ∧
        2 * X.ncard + 2 ≤ Fintype.card V - (augmentedClass c O i).card ∧
        2 * X.ncard + (augmentedClass c O i).card ≤ 2 * D ∧
        deficiency G D + (augmentedClass c O i).card ≤ D+1 := by
  have ods := (augmented_class_budget c hc.1 hO 0 I (fun _ _ => Nat.zero_le _)).1
  have ev (i : Fin (D+1)) (_ : i ∈ I) : Even (Fintype.card V - (augmentedClass c O i).card) := by
    have := ods i
    rw [Nat.odd_iff] at this odd
    rw [Nat.even_iff]
    have := (augmentedClass c O i).card_le_univ
    omega
  rcases disjoint_request_matchings_or_barrier G (augmentedClass c O) I ev with h | h
  · exact Or.inl h
  obtain ⟨S,sub,M,family,i,hi,missing,X,excess,bound⟩ := h
  refine Or.inr ⟨S,sub,M,family,i,hi,missing,X,excess,bound,?_,?_⟩
  · have := (augmentedClass c O i).card_le_univ
    omega
  · have sz := (extremal_class_sizes Y c hc room i).2
    have aug : (augmentedClass c O i).card = colorClassSize (fun v => c v) i +
        evenClassIndicator (colorClassSize (fun v => c v) i) := augmented_size c hO i
    unfold evenClassIndicator at sz aug
    omega

omit [DecidableRel G.Adj] in
/-- At each vertex the previously used matching edges exclude at most one
neighbor per chosen color. -/
theorem matched_neighbors_le {L : Type*} {W : L → Finset V} {S : Finset L}
    {M : L → G.Subgraph} (hM : DisjointRequestMatchings G W S M) (u : V) :
    (univ.filter (fun v => s(u,v) ∈ matchedEdges S M)).card ≤ S.card := by
  classical
  let N (i : L) := univ.filter (fun v => (M i).Adj u v)
  have size (i : L) (hi : i ∈ S) : (N i).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    have ux := (mem_filter.mp hx).2
    have uy := (mem_filter.mp hy).2
    obtain ⟨_,_,unique⟩ := (hM.1 i hi).1 ((M i).edge_vert ux)
    exact (unique x ux).trans (unique y uy).symm
  have eq : univ.filter (fun v => s(u,v) ∈ matchedEdges S M) = S.biUnion N := by
    ext v
    simp [matchedEdges,N,Subgraph.mem_edgeSet]
  rw [eq]
  calc
    _ ≤ ∑ i ∈ S, (N i).card := card_biUnion_le
    _ ≤ ∑ _ ∈ S, 1 := sum_le_sum size
    _ = _ := by simp

/-- Original vertices of a connected component after the separator and the
previously chosen matching edges are deleted. -/
noncomputable def residualComponentVertices (Z : Finset V) (E : Set (Sym2 V))
    (C : (requestGraph G Z E).ConnectedComponent) : Finset V :=
  C.supp.toFinset.image Subtype.val

/-- A component of order j pays at least j (D + 1 - |Z| - |S| - j) in
deficiency, where Z is the deleted vertex set and S indexes the matching
edges already removed. This includes singleton components. -/
theorem residual_component_deficiency_cost {L : Type*} {W : L → Finset V} {S : Finset L}
    {M : L → G.Subgraph} (hM : DisjointRequestMatchings G W S M) (Z : Finset V)
    (C : (requestGraph G Z (matchedEdges S M)).ConnectedComponent) :
    let A := residualComponentVertices Z (matchedEdges S M) C
    A.card * (D + 1 - (Z.card + S.card + A.card)) ≤ ∑ u ∈ A, (D - G.degree u) := by
  classical
  dsimp only
  let E := matchedEdges S M
  let A := residualComponentVertices Z E C
  have per (u : V) (hu : u ∈ A) :
      D + 1 - (Z.card + S.card + A.card) ≤ D - G.degree u := by
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    have xc : x ∈ C.supp := Set.mem_toFinset.mp hx
    let B := univ.filter (fun v => s(x.val,v) ∈ E)
    have bound : G.neighborFinset x.val ⊆ (A.erase x.val ∪ Z) ∪ B := by
      intro v hv
      have ha := (G.mem_neighborFinset _ _).mp hv
      by_cases vz : v ∈ Z
      · exact mem_union_left _ (mem_union_right _ vz)
      by_cases used : s(x.val,v) ∈ E
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,used⟩)
      have adj : (requestGraph G Z E).Adj x ⟨v,vz⟩ :=
        SimpleGraph.deleteEdges_adj.mpr ⟨ha,used⟩
      have vc := C.mem_supp_of_adj_mem_supp xc adj
      exact mem_union_left _ (mem_union_left _ (mem_erase.mpr
        ⟨ha.ne.symm,mem_image.mpr ⟨⟨v,vz⟩,Set.mem_toFinset.mpr vc,rfl⟩⟩))
    have deg := card_le_card bound
    rw [card_neighborFinset_eq_degree] at deg
    have u1 := card_union_le (A.erase x.val ∪ Z) B
    have u2 := card_union_le (A.erase x.val) Z
    have ub : B.card ≤ S.card := matched_neighbors_le hM x.val
    have hxa : x.val ∈ A := mem_image.mpr ⟨x,hx,rfl⟩
    have erased := card_erase_add_one hxa
    omega
  calc
    _ = ∑ _ ∈ A, (D + 1 - (Z.card + S.card + A.card)) := by simp [A,E]
    _ ≤ ∑ u ∈ A, (D - G.degree u) := sum_le_sum per

theorem residual_component_deficiency {L : Type*} {W : L → Finset V} {S : Finset L}
    {M : L → G.Subgraph} (hM : DisjointRequestMatchings G W S M) (Z : Finset V)
    (C : (requestGraph G Z (matchedEdges S M)).ConnectedComponent) :
    let A := residualComponentVertices Z (matchedEdges S M) C
    A.card * (D + 1 - (Z.card + S.card + A.card)) ≤ deficiency G D :=
  (residual_component_deficiency_cost hM Z C).trans
    (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)

/-- Once twice the lower degree parameter minus two exceeds the total
deficiency, a residual component has either one vertex or at least that
parameter many vertices. -/
theorem residual_component_singleton_or_large {L : Type*} {W : L → Finset V} {S : Finset L}
    {M : L → G.Subgraph} (hM : DisjointRequestMatchings G W S M) (Z : Finset V)
    (C : (requestGraph G Z (matchedEdges S M)).ConnectedComponent)
    (gap : deficiency G D < 2 * (D - (Z.card + S.card) - 1)) :
    let A := residualComponentVertices Z (matchedEdges S M) C
    A.card = 1 ∨ D - (Z.card + S.card) ≤ A.card := by
  classical
  let A := residualComponentVertices Z (matchedEdges S M) C
  have pos : 0 < A.card := by
    obtain ⟨v,hv⟩ := C.nonempty_supp
    exact card_pos.mpr ⟨v.val,mem_image.mpr ⟨v,Set.mem_toFinset.mpr hv,rfl⟩⟩
  have bound := residual_component_deficiency (D := D) hM Z C
  change A.card * (D + 1 - (Z.card + S.card + A.card)) ≤ deficiency G D at bound
  change A.card = 1 ∨ D - (Z.card + S.card) ≤ A.card
  by_contra! h
  let j := A.card
  let k := D - (Z.card + S.card)
  have hj : 2 ≤ j := by dsimp [j]; omega
  have hjk : j + 1 ≤ k := by dsimp [j,k]; omega
  have hsub : D + 1 - (Z.card + S.card + A.card) + j = k + 1 := by dsimp [j,k]; omega
  let a := j - 2
  let b := k - j - 1
  have ja : j = a + 2 := by dsimp [a]; omega
  have jb : D + 1 - (Z.card + S.card + A.card) = b + 2 := by dsimp [b]; omega
  have ka : k-1 = a+b+2 := by dsimp [a,b]; omega
  change j * _ ≤ _ at bound
  change deficiency G D < 2 * (k-1) at gap
  rw [ja,jb] at bound
  rw [ka] at gap
  nlinarith [Nat.zero_le (a*b)]

/-- Two distinct residual singleton components together use at least twice
the lower degree parameter. -/
theorem residual_singleton_unique {L : Type*} {W : L → Finset V} {S : Finset L}
    {M : L → G.Subgraph} (hM : DisjointRequestMatchings G W S M) (Z : Finset V)
    (gap : deficiency G D < 2 * (D - (Z.card + S.card)))
    (C C' : (requestGraph G Z (matchedEdges S M)).ConnectedComponent)
    (hC : (residualComponentVertices Z (matchedEdges S M) C).card = 1)
    (hC' : (residualComponentVertices Z (matchedEdges S M) C').card = 1) : C = C' := by
  classical
  by_contra ne
  let A := residualComponentVertices Z (matchedEdges S M) C
  let B := residualComponentVertices Z (matchedEdges S M) C'
  have disj : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro u hu hu'
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hu
    obtain ⟨y,hy,hyx⟩ := mem_image.mp hu'
    have ident : y = x := Subtype.ext hyx
    subst y
    exact ne (((C.mem_supp_iff x).mp (Set.mem_toFinset.mp hx)).symm.trans
      ((C'.mem_supp_iff x).mp (Set.mem_toFinset.mp hy)))
  have ca := residual_component_deficiency_cost (D := D) hM Z C
  have cb := residual_component_deficiency_cost (D := D) hM Z C'
  dsimp only at ca cb
  rw [hC,one_mul] at ca
  rw [hC',one_mul] at cb
  have budget : (∑ u ∈ A, (D - G.degree u)) + (∑ u ∈ B, (D - G.degree u)) ≤
      deficiency G D := by
    rw [← sum_union disj]
    exact sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  change _ ≤ ∑ u ∈ A, _ at ca
  change _ ≤ ∑ u ∈ B, _ at cb
  omega

end Conformability
