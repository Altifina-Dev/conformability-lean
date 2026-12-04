import Conformability.Parity
import Mathlib.Combinatorics.SimpleGraph.Operations
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Zify

/-! The small-cut obstruction argument in Step 2 of Section 2.3. -/

open Finset SimpleGraph

namespace Conformability

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Every crossing edge is counted once, at its endpoint in `U`. -/
def edgeCutSize (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : ℕ :=
  ∑ z ∈ U, (G.neighborFinset z \ U).card

theorem edgeCutSize_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    edgeCutSize G Sᶜ = edgeCutSize G S := by
  have hrow (T : Finset V) (x : V) :
      (G.neighborFinset x \ T).card = ∑ z ∈ Tᶜ, (if G.Adj x z then 1 else 0) := by
    rw [← card_filter]
    congr 1
    ext z
    simp [and_comm]
  simp only [edgeCutSize, hrow, compl_compl]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro z _
  by_cases h : G.Adj x z
  · simp [h, h.symm]
  · simp [h, show ¬ G.Adj z x from fun a => h a.symm]

/-- Inducing on a shore adds one unit of deficiency per crossing edge. -/
theorem deficiency_induce_eq_cut_add (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {D : ℕ} (hD : ∀ z, G.degree z ≤ D) :
    deficiency (G.induce (S : Set V)) D = edgeCutSize G S + ∑ z ∈ S, (D - G.degree z) := by
  have hrow (x : S) : D - (G.induce (S : Set V)).degree x =
      (G.neighborFinset x \ S).card + (D - G.degree x) := by
    have hmap : ((G.induce (S : Set V)).neighborFinset x).map
        (.subtype fun z => z ∈ (S : Set V)) = G.neighborFinset x.val ∩ S := by
      ext z
      simp
    have hd := congrArg Finset.card hmap
    simp only [card_map, SimpleGraph.card_neighborFinset_eq_degree] at hd
    have hsum := card_inter_add_card_sdiff (G.neighborFinset x.val) S
    rw [G.card_neighborFinset_eq_degree] at hsum
    have := hD x.val
    omega
  unfold deficiency edgeCutSize
  simp_rw [hrow]
  rw [sum_add_distrib]
  congr 1
  · exact (sum_subtype (p := fun z => z ∈ (S : Set V)) (F := inferInstanceAs (Fintype (S : Set V)))
      S (fun _ => Iff.rfl) (fun z => (G.neighborFinset z \ S).card)).symm
  · exact (sum_subtype (p := fun z => z ∈ (S : Set V)) (F := inferInstanceAs (Fintype (S : Set V)))
      S (fun _ => Iff.rfl) (fun z => D - G.degree z)).symm

/-- Two distinct deficient vertices in a shore leave room for two extra units
in its induced deficiency beyond all crossing edges. -/
theorem cut_add_two_le_induced_deficiency (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    {D : ℕ} (hD : ∀ z, G.degree z ≤ D) {u v : V} (hu : u ∈ S) (hv : v ∈ S) (huv : u ≠ v)
    (hdu : G.degree u < D) (hdv : G.degree v < D) :
    edgeCutSize G Sᶜ + 2 ≤ deficiency (G.induce (S : Set V)) D := by
  rw [edgeCutSize_compl, deficiency_induce_eq_cut_add G S hD]
  apply Nat.add_le_add_left
  have hsub : {u, v} ⊆ S := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have hsum := sum_le_sum_of_subset_of_nonneg (f := fun z => D - G.degree z) hsub
    (fun _ _ _ => Nat.zero_le _)
  simp [huv] at hsum
  omega

omit [DecidableEq V] in
/-- Passing to a denser graph on the same vertex set lowers the deficiency. -/
theorem deficiency_antitone (J K : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel K.Adj]
    (hle : J ≤ K) (D : ℕ) : deficiency K D ≤ deficiency J D :=
  sum_le_sum fun z _ => Nat.sub_le_sub_left (J.degree_le_of_le (v := z) hle) D

/-- Adding a missing edge lowers the actual deficiency by exactly two when
the augmented graph still satisfies the degree bound. -/
theorem deficiency_add_edge (J : SimpleGraph V) [DecidableRel J.Adj] {u v : V}
    (huv : u ≠ v) (hn : ¬ J.Adj u v) {D : ℕ} (hcap : ∀ w, (J ⊔ edge u v).degree w ≤ D) :
    deficiency (J ⊔ edge u v) D + 2 = deficiency J D := by
  have hbase := deficiency_add_sum_degrees J
    (fun z => (J.degree_le_of_le (v := z) (le_sup_left : J ≤ J ⊔ edge u v)).trans (hcap z))
  have hnew := deficiency_add_sum_degrees (J ⊔ edge u v) hcap
  rw [J.sum_degrees_eq_twice_card_edges] at hbase
  rw [(J ⊔ edge u v).sum_degrees_eq_twice_card_edges] at hnew
  have hcount := J.card_edgeFinset_sup_edge hn huv
  simp only [SimpleGraph.edgeFinset_card, ← Nat.card_eq_fintype_card] at hbase hnew hcount
  omega

/-- On the obstruction's vertex set, a noninduced obstruction of deficiency at
most `D-3` after the addition forces deficiency at most `D-1` before it. -/
theorem deficiency_before_blocked_edge (J H : SimpleGraph V) [DecidableRel J.Adj] [DecidableRel H.Adj]
    {u v : V} (huv : u ≠ v) (hn : ¬ J.Adj u v) {D : ℕ}
    (hcap : ∀ w, (J ⊔ edge u v).degree w ≤ D) (hsub : H ≤ J ⊔ edge u v)
    (hdef : deficiency H D + 3 ≤ D) : deficiency J D < D := by
  have h := deficiency_add_edge J huv hn hcap
  have hle := deficiency_antitone H (J ⊔ edge u v) hsub D
  omega

/-- The degree sum on a shore is at most twice the size of its possible internal
edge set plus the actual cut. -/
private theorem shore_degree_sum_le (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W) :
    ∑ w ∈ T, H.degree w ≤ T.card * (T.card - 1) + edgeCutSize H T := by
  have localBound (w : W) (hw : w ∈ T) :
      H.degree w ≤ T.card - 1 + (H.neighborFinset w \ T).card := by
    have hsub : H.neighborFinset w ∩ T ⊆ T.erase w := by
      intro z hz
      obtain ⟨hadj, hzT⟩ := mem_inter.mp hz
      exact mem_erase.mpr ⟨((H.mem_neighborFinset w z).mp hadj).ne.symm, hzT⟩
    have hcard := card_le_card hsub
    rw [card_erase_of_mem hw] at hcard
    have heq := card_inter_add_card_sdiff (H.neighborFinset w) T
    rw [H.card_neighborFinset_eq_degree] at heq
    omega
  calc
    _ ≤ _ := sum_le_sum localBound
    _ = _ := by simp [sum_add_distrib, edgeCutSize]

/-- A subgraph of deficiency less than `D` meets a small shore of cut size at
most `D-2` in at most one vertex, applied here to the subgraph's own shore. -/
theorem small_cut_shore_card_le_one (H : SimpleGraph W) [DecidableRel H.Adj] (T : Finset W)
    {D : ℕ} (hD : ∀ w, H.degree w ≤ D) (hdef : deficiency H D < D)
    (hsize : T.card + 2 ≤ D) (hcut : edgeCutSize H T + 2 ≤ D) : T.card ≤ 1 := by
  by_contra! htwo
  have htotal : ∑ w ∈ T, (D - H.degree w) ≤ deficiency H D :=
    sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => Nat.zero_le _)
  have hsum : ∑ w ∈ T, (D - H.degree w) + ∑ w ∈ T, H.degree w = T.card * D := by
    rw [← sum_add_distrib]
    simp [Nat.sub_add_cancel (hD _)]
  have hdeg := shore_degree_sum_le H T
  have hm := Nat.zero_le ((T.card - 2) * (D - 1 - T.card))
  zify [show 2 ≤ T.card by omega, show 1 ≤ D by omega,
    show T.card ≤ D - 1 by omega, show 1 ≤ T.card by omega] at hm hdeg hsum htotal hdef hcut ⊢
  nlinarith

/-- A copy has no more crossing edges than its host, even for a noninduced copy. -/
theorem edgeCutSize_copy_le (H : SimpleGraph W) [DecidableRel H.Adj]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : W ↪ V)
    (hedge : ∀ ⦃w z⦄, H.Adj w z → G.Adj (f w) (f z)) (U : Finset V) :
    edgeCutSize H (univ.filter fun w => f w ∈ U) ≤ edgeCutSize G U := by
  let T := univ.filter fun w => f w ∈ U
  have hmap : T.map f ⊆ U := by
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := mem_map.mp hz
    exact (mem_filter.mp hw).2
  have hrow (w : W) : (H.neighborFinset w \ T).card ≤ (G.neighborFinset (f w) \ U).card := by
    have hsub : (H.neighborFinset w \ T).map f ⊆ G.neighborFinset (f w) \ U := by
      rintro z hz
      obtain ⟨b, hb, rfl⟩ := mem_map.mp hz
      obtain ⟨hadj, hout⟩ := mem_sdiff.mp hb
      exact mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr (hedge ((H.mem_neighborFinset _ _).mp hadj)),
        fun h => hout (mem_filter.mpr ⟨mem_univ _, h⟩)⟩
    simpa using card_le_card hsub
  calc
    _ ≤ ∑ w ∈ T, (G.neighborFinset (f w) \ U).card := sum_le_sum fun w _ => hrow w
    _ = ∑ z ∈ T.map f, (G.neighborFinset z \ U).card := by simp
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => Nat.zero_le _)

private theorem outside_add_edge_le (G : SimpleGraph V) [DecidableRel G.Adj]
    (U : Finset V) {x y z : V} (hy : y ∉ U) (hz : z ∈ U) :
    ((G ⊔ edge x y).neighborFinset z \ U).card ≤
      (G.neighborFinset z \ U).card + if z = x then 1 else 0 := by
  have expand {t : V} (ht : t ∈ (G ⊔ edge x y).neighborFinset z \ U) :
      t ∈ G.neighborFinset z \ U ∨ z = x ∧ t = y := by
    obtain ⟨ha, hout⟩ := mem_sdiff.mp ht
    rcases ((G ⊔ edge x y).mem_neighborFinset z t).mp ha with hold | hnew
    · exact .inl (mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr hold, hout⟩)
    · rcases ((edge_adj x y z t).mp hnew).1 with h | ⟨h, _⟩
      · exact .inr h
      · exact (hy (h ▸ hz)).elim
  by_cases h : z = x
  · simp only [h, ↓reduceIte]
    subst z
    apply (card_le_card (t := insert y (G.neighborFinset x \ U)) ?_).trans (card_insert_le _ _)
    intro t ht
    exact (expand ht).elim (mem_insert_of_mem ·) (fun q => mem_insert.mpr (.inl q.2))
  · simp only [h, ↓reduceIte, Nat.add_zero]
    exact card_le_card fun _ ht => (expand ht).resolve_right (fun q => h q.1)

/-- Adding one crossing edge increases the cut by at most one. -/
theorem edgeCutSize_add_edge_le (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {x y : V} (hx : x ∈ U) (hy : y ∉ U) : edgeCutSize (G ⊔ edge x y) U ≤ edgeCutSize G U + 1 := by
  calc
    _ ≤ ∑ z ∈ U, ((G.neighborFinset z \ U).card + if z = x then 1 else 0) :=
      sum_le_sum fun _ hz => outside_add_edge_le G U hy hz
    _ = _ := by simp [sum_add_distrib, hx, edgeCutSize]

/-- After adding a crossing edge `xy`, a small-deficiency copy containing `x` contains
no other vertex on its side. Before the addition, all but at most one of the neighbors
of its copy of `x` were already available across the cut. -/
theorem blocked_cross_edge (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    (H : SimpleGraph W) [DecidableRel H.Adj] (f : W ↪ V) {x y : V} (hx : x ∈ U) (hy : y ∉ U)
    (hedge : ∀ ⦃w z⦄, H.Adj w z → (G ⊔ edge x y).Adj (f w) (f z))
    {D : ℕ} (hD : ∀ w, H.degree w ≤ D) (hdef : deficiency H D < D)
    (hsize : U.card + 2 ≤ D) (hcut : edgeCutSize G U + 3 ≤ D)
    (w : W) (hw : f w = x) :
    (∀ z, f z ∈ U → z = w) ∧ H.degree w ≤ (G.neighborFinset x \ U).card + 1 := by
  let T := univ.filter fun z => f z ∈ U
  have hmap : T.map f ⊆ U := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := mem_map.mp ha
    exact (mem_filter.mp hb).2
  have htSize : T.card ≤ U.card := by simpa using card_le_card hmap
  have hcross := edgeCutSize_copy_le H (G ⊔ edge x y) f hedge U
  change edgeCutSize H T ≤ _ at hcross
  have hadd := edgeCutSize_add_edge_le G U hx hy
  have hone := small_cut_shore_card_le_one H T hD hdef (by omega) (by omega)
  have unique (z : W) (hz : f z ∈ U) : z = w :=
    card_le_one.mp hone z (mem_filter.mpr ⟨mem_univ _, hz⟩) w
      (mem_filter.mpr ⟨mem_univ _, hw ▸ hx⟩)
  refine ⟨unique, ?_⟩
  have hsub : (H.neighborFinset w).map f ⊆ (G ⊔ edge x y).neighborFinset x \ U := by
    intro a ha
    obtain ⟨z, hz, rfl⟩ := mem_map.mp ha
    have hadj := (H.mem_neighborFinset w z).mp hz
    exact mem_sdiff.mpr ⟨((G ⊔ edge x y).mem_neighborFinset _ _).mpr (hw ▸ hedge hadj),
      fun h => hadj.ne (unique z h).symm⟩
  have hrow := outside_add_edge_le G U (x := x) hy hx
  have he := card_le_card hsub
  simpa [H.card_neighborFinset_eq_degree] using he.trans hrow

/-- A subgraph through a designated vertex whose deficiency is at most `D-r`,
with the degree bound `D` on all of its vertices. -/
def HasSmallDeficiencyCopyThrough (F : SimpleGraph V) (x : V) (D r : ℕ) : Prop := by
  classical
  exact ∃ (m : ℕ) (H : SimpleGraph (Fin m)) (f : Fin m ↪ V) (w : Fin m),
    f w = x ∧ (∀ ⦃a b⦄, H.Adj a b → F.Adj (f a) (f b)) ∧
      (∀ a, H.degree a ≤ D) ∧ deficiency H D + r ≤ D

/-- In the nonconformable branch of Step 2 two deficient vertices belong to the
large shore. If each eligible added edge produces a subgraph through its outer endpoint
of deficiency at most `D-3`, every outer vertex has two neighbors in the large shore.
At order `2D-1` this gives the manuscript's sharp order bound for the large shore. -/
theorem blocked_shore_order (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V)
    {u v : V} (hu : u ∉ U) (hv : v ∉ U) (huv : u ≠ v) {D : ℕ}
    (hdu : G.degree u < D) (hdv : G.degree v < D)
    (hsize : U.card + 2 ≤ D) (hcut : edgeCutSize G U + 3 ≤ D)
    (hblock : ∀ x ∈ U, ∀ y ∉ U, G.degree x < D → G.degree y < D → ¬ G.Adj x y →
      HasSmallDeficiencyCopyThrough (G ⊔ edge x y) x D 3) :
    (∀ x ∈ U, 2 ≤ (G.neighborFinset x \ U).card) ∧
      2 * U.card ≤ edgeCutSize G U ∧
      (Fintype.card V + 1 = 2 * D → 3 * D + 1 ≤ 2 * (Uᶜ).card) := by
  classical
  have hrow (x : V) (hx : x ∈ U) : 2 ≤ (G.neighborFinset x \ U).card := by
    by_contra! hsmall
    have hinside : (G.neighborFinset x ∩ U).card ≤ U.card := card_le_card inter_subset_right
    have hdeg := card_inter_add_card_sdiff (G.neighborFinset x) U
    rw [G.card_neighborFinset_eq_degree] at hdeg
    have hxdef : G.degree x < D := by omega
    have missing : ¬ G.Adj x u ∨ ¬ G.Adj x v := by
      by_contra! h
      have hsu : u ∈ G.neighborFinset x \ U := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h.1, hu⟩
      have hsv : v ∈ G.neighborFinset x \ U := mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr h.2, hv⟩
      have heq := card_le_one.mp (by omega : (G.neighborFinset x \ U).card ≤ 1) u hsu v hsv
      exact huv heq
    have chooseEnd : ∃ y, y ∉ U ∧ G.degree y < D ∧ ¬ G.Adj x y := by
      rcases missing with h | h
      · exact ⟨u, hu, hdu, h⟩
      · exact ⟨v, hv, hdv, h⟩
    obtain ⟨y, hy, hydef, hxy⟩ := chooseEnd
    obtain ⟨m, H, f, w, hw, he, hD, hdef⟩ := hblock x hx y hy hxdef hydef hxy
    have hsingle : D - H.degree w ≤ deficiency H D :=
      single_le_sum (f := fun z => D - H.degree z) (fun _ _ => Nat.zero_le _) (mem_univ w)
    have hold := (blocked_cross_edge G U H f hx hy he hD (by omega) hsize hcut w hw).2
    omega
  have total : 2 * U.card ≤ edgeCutSize G U := by
    simpa [edgeCutSize, Nat.mul_comm] using sum_le_sum hrow
  refine ⟨hrow, total, ?_⟩
  intro hn
  have hpartition := card_compl_add_card U
  omega

end Conformability
