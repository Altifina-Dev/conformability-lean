import Conformability.ExceptionalEdges
import Mathlib.Tactic.Ring

/-! The signed spectrum for actual edge subsets of the auxiliary graph. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

def ordinary (U : Finset V) : Finset (Sym2 V) :=
  J.edgeFinset.filter fun e => Disjoint e.toFinset U

def bucket (U : Finset V) (sign : V → ℤ) (a : ℤ) : Finset (Sym2 V) :=
  (ordinary J U).filter fun e => signedEdge sign e = a

/-- Every center has a free neutral edge when the auxiliary vertex `z` is joined to all centers. -/
theorem neutral_at_centers (U : Finset V) (sign : V → ℤ) (zeroU : ∀ u ∈ U, sign u = 0)
    {z : V} (out : z ∉ U) (zero : sign z = 0) (adj : ∀ u ∈ U, J.Adj u z) :
    ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0 := by
  intro u hu
  have edge : s(u,z) ∈ J.edgeFinset := J.mem_edgeFinset.mpr (adj u hu)
  have uz : u ∈ s(u,z) := Sym2.mem_iff.mpr (Or.inl rfl)
  have zz : z ∈ s(u,z) := Sym2.mem_iff.mpr (Or.inr rfl)
  refine ⟨s(u,z), mem_sdiff.mpr ⟨J.mem_incidenceFinset.mpr ⟨J.mem_edgeFinset.mp edge, uz⟩,
    fun h => out ((mem_filter.mp h).2 (Sym2.mem_toFinset.mpr zz))⟩, ?_⟩
  simp [signedEdge, zeroU _ hu, zero]

private theorem pick_bucket_pair (U : Finset V) (sign : V → ℤ) (a : ℤ) (positive : 0 < a)
    (t : ℤ) (low : -((bucket J U sign (-a)).card : ℤ) ≤ t)
    (high : t ≤ (bucket J U sign a).card) :
    ∃ T ⊆ ordinary J U,
      (∀ e ∈ T, signedEdge sign e = -a ∨ signedEdge sign e = a) ∧
      ∑ e ∈ T, signedEdge sign e = a*t := by
  obtain ⟨N, hn, P, hp, eq⟩ :=
    (SignedAllocation.freeUnit_iff (bucket J U sign (-a)) (bucket J U sign a) t).mpr ⟨low, high⟩
  have neg (e) (he : e ∈ N) : signedEdge sign e = -a := (mem_filter.mp (hn he)).2
  have pos (e) (he : e ∈ P) : signedEdge sign e = a := (mem_filter.mp (hp he)).2
  have sep : Disjoint N P := Finset.disjoint_left.mpr fun e he hf => by
    have := neg e he
    have := pos e hf
    omega
  refine ⟨N ∪ P, union_subset (hn.trans (filter_subset _ _)) (hp.trans (filter_subset _ _)), ?_, ?_⟩
  · intro e he
    exact (mem_union.mp he).elim (fun h => Or.inl (neg e h)) (fun h => Or.inr (pos e h))
  · rw [sum_union sep, sum_congr rfl neg, sum_congr rfl pos, eq]
    simp
    ring

private theorem add_ordinary_edges {U : Finset V} {S T P : Finset (Sym2 V)} {k : ℕ}
    (sub : T ⊆ J.edgeFinset) (fix : T ∩ inner J U = S)
    (degree : ∀ u ∈ U, (J.incidenceFinset u ∩ T).card = k)
    (touch : ∀ e ∈ T, ∃ u ∈ U, u ∈ e) (oo : P ⊆ ordinary J U) :
    (T ∪ P) ⊆ J.edgeFinset ∧ (T ∪ P) ∩ inner J U = S ∧
      (∀ u ∈ U, (J.incidenceFinset u ∩ (T ∪ P)).card = k) ∧ Disjoint T P := by
  have avoid {e} (he : e ∈ P) {u} (hu : u ∈ U) (inc : u ∈ e) : False :=
    Finset.disjoint_left.mp (mem_filter.mp (oo he)).2 (Sym2.mem_toFinset.mpr inc) hu
  have sep : Disjoint T P := by
    apply Finset.disjoint_left.mpr
    intro e ht hp
    obtain ⟨u, hu, he⟩ := touch e ht
    exact avoid hp hu he
  refine ⟨union_subset sub (oo.trans (filter_subset _ _)), ?_, ?_, sep⟩
  · rw [← fix]
    ext e
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨h | h, he⟩
      · exact ⟨h, he⟩
      · obtain ⟨⟨u, v⟩, rfl⟩ := Sym2.mk_surjective e
        have hu : u ∈ s(u,v) := Sym2.mem_iff.mpr (Or.inl rfl)
        exact (avoid h ((mem_filter.mp he).2 (Sym2.mem_toFinset.mpr hu)) hu).elim
    · exact fun h => ⟨Or.inl h.1, h.2⟩
  · intro u hu
    rw [← degree u hu]
    congr 1
    ext e
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨inc, ht | hp⟩
      · exact ⟨inc, ht⟩
      · exact (avoid hp hu (J.mem_incidenceFinset.mp inc).2).elim
    · exact fun h => ⟨h.1, Or.inl h.2⟩

/-- After fixing the exceptional-exceptional edges, every intermediate signed weight
of the indicated parity is achieved by an actual edge subset of `J` with degree `k`
at every exceptional vertex. The target range accounts for all four ordinary buckets. -/
theorem allocate_signed_edges (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0)
    (w : ℤ)
    (range : let star := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
             let L := (∑ u : U, (star u).lower) - (bucket J U sign (-1)).card
             let H := (∑ u : U, (star u).upper) + (bucket J U sign 1).card
             L - 2*(bucket J U sign (-2)).card ≤ w ∧ w ≤ H + 2*(bucket J U sign 2).card ∧
             (L < H ∨ (w-L)%2 = 0)) :
    ∃ F ⊆ J.edgeFinset, F ∩ inner J U = S ∧
      (∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k) ∧ ∑ e ∈ F, signedEdge sign e = w := by
  let star := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
  let l := ∑ u : U, (star u).lower
  let h := ∑ u : U, (star u).upper
  let L := l - (bucket J U sign (-1)).card
  let H := h + (bucket J U sign 1).card
  change L - 2*(bucket J U sign (-2)).card ≤ w ∧ w ≤ H + 2*(bucket J U sign 2).card ∧
    (L < H ∨ (w-L)%2 = 0) at range
  have order : l ≤ h := sum_le_sum fun u _ => (star u).lower_le_upper
  have overall : L ≤ H := by unfold L H; omega
  let t := max (-((bucket J U sign (-2)).card : ℤ)) ((w-H+1)/2)
  have ht : -((bucket J U sign (-2)).card : ℤ) ≤ t ∧ t ≤ (bucket J U sign 2).card ∧
      L ≤ w-2*t ∧ w-2*t ≤ H := by dsimp [t]; omega
  let x := max l (w-2*t-(bucket J U sign 1).card)
  have hx : l ≤ x ∧ x ≤ h ∧ -((bucket J U sign (-1)).card : ℤ) ≤ w-2*t-x ∧
      w-2*t-x ≤ (bucket J U sign 1).card := by
    dsimp [x]
    dsimp [L, H] at ht
    omega
  obtain ⟨T, sub, fixed, deg, touch, sumT⟩ :=
    allocate_exceptional J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral x ⟨hx.1, hx.2.1⟩
  obtain ⟨P₁, p₁, w₁, sum₁⟩ := pick_bucket_pair J U sign 1 (by decide) _ hx.2.2.1 hx.2.2.2
  obtain ⟨P₂, p₂, w₂, sum₂⟩ := pick_bucket_pair J U sign 2 (by decide) t ht.1 ht.2.1
  have sep : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun e a b => by
    have := w₁ e a
    have := w₂ e b
    omega
  obtain ⟨ss, ff, dd, separate⟩ := add_ordinary_edges J sub fixed deg touch (union_subset p₁ p₂)
  refine ⟨T ∪ (P₁ ∪ P₂), ss, ff, dd, ?_⟩
  rw [sum_union separate, sum_union sep, sumT, sum₁, sum₂]
  omega

end Conformability.ExceptionalEdges
