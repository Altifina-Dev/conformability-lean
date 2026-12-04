import Conformability.PhysicalAllocation
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Exceptional stars of the actual auxiliary graph in §6, Step 3. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph SignedAllocation

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

/-- Precisely the edges whose assignment was fixed before weight interpolation. -/
def inner (U : Finset V) : Finset (Sym2 V) :=
  J.edgeFinset.filter fun e => e.toFinset ⊆ U

/-- Each free edge touching the exceptional set has a unique exceptional endpoint. -/
def free (U : Finset V) (u : V) : Finset (Sym2 V) :=
  J.incidenceFinset u \ inner J U

def signedEdge (sign : V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun x y => sign x + sign y, fun x y => add_comm (sign x) (sign y)⟩

theorem free_disjoint {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∈ U) (hne : u ≠ v) :
    Disjoint (free J U u) (free J U v) := by
  apply Finset.disjoint_left.mpr
  intro e he hf
  obtain ⟨a, a'⟩ := mem_sdiff.mp he
  obtain ⟨b, _⟩ := mem_sdiff.mp hf
  have au := (J.mem_incidenceFinset.mp a).2
  have bv := (J.mem_incidenceFinset.mp b).2
  have eq := (Sym2.mem_and_mem_iff hne).mp ⟨au, bv⟩
  apply a' (mem_filter.mpr ⟨J.incidenceFinset_subset u a, ?_⟩)
  intro x hx
  have hh : x ∈ s(u,v) := eq ▸ (Sym2.mem_toFinset.mp hx)
  rcases Sym2.mem_iff.mp hh with rfl | rfl <;> assumption

theorem card_inner_incidence_le (U : Finset V) (u : V) :
    (J.incidenceFinset u ∩ inner J U).card ≤ U.card := by
  have h : J.incidenceFinset u ∩ inner J U ⊆ U.image (fun v => s(u,v)) := by
    intro e he
    obtain ⟨hi, hU⟩ := mem_inter.mp he
    obtain ⟨v, eq⟩ := Sym2.mem_iff_exists.mp (J.mem_incidenceFinset.mp hi).2
    apply mem_image.mpr
    refine ⟨v, (mem_filter.mp hU).2 ?_, eq.symm⟩
    rw [eq]
    exact Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl))
  exact (card_le_card h).trans card_image_le

/-- The private zero edge and signed ordinary endpoint classify every free edge at the center. -/
private theorem value_at_exceptional (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1)
    {u : V} (hu : sign u = 0) {U : Finset V} (e : Sym2 V) (he : e ∈ free J U u) :
    signedEdge sign e = -1 ∨ signedEdge sign e = 0 ∨ signedEdge sign e = 1 := by
  obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp (J.mem_incidenceFinset.mp (mem_sdiff.mp he).1).2
  simp only [signedEdge, Sym2.lift_mk, hu, zero_add]
  have := bounds v
  omega

private theorem filters_cover {E : Type*} [DecidableEq E] (T : Finset E) (w : E → ℤ)
    (vals : ∀ e ∈ T, w e = -1 ∨ w e = 0 ∨ w e = 1) :
    ((T.filter fun e => w e = -1) ∪ (T.filter fun e => w e = 0)) ∪
      (T.filter fun e => w e = 1) = T := by
  ext e
  simp only [mem_union, mem_filter]
  constructor
  · tauto
  · intro he
    rcases vals e he with h | h | h <;> tauto

private theorem filter_split {E : Type*} [DecidableEq E] (T : Finset E) (w : E → ℤ)
    {a b : ℤ} (hne : a ≠ b) : Disjoint (T.filter fun e => w e = a) (T.filter fun e => w e = b) :=
  disjoint_left.mpr fun _ l r => hne ((mem_filter.mp l).2.symm.trans (mem_filter.mp r).2)

/-- A vertex of degree `q` can accept its residual quota under any fixed assignment
inside `U`, since each color family is at least as large as `U`. -/
theorem quota_feasible {U : Finset V} {S : Finset (Sym2 V)} (chosen : S ⊆ inner J U)
    (u : V) {q k : ℕ} (deg : J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q) :
    let m := (J.incidenceFinset u ∩ S).card
    m ≤ k ∧ k - m ≤ (free J U u).card := by
  dsimp only
  have sub : J.incidenceFinset u ∩ S ⊆ J.incidenceFinset u ∩ inner J U :=
    fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).1, chosen (mem_inter.mp he).2⟩
  have h₁ := card_le_card sub
  have h₂ := card_inner_incidence_le J U u
  have h₃ := card_sdiff_add_card_inter (J.incidenceFinset u) (inner J U)
  rw [J.card_incidenceFinset_eq_degree, deg] at h₃
  unfold free
  omega

def exceptionalStar (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0) (u : U) :
    SignedAllocation.Star (Sym2 V) := by
  let T := free J U u.val
  let w := signedEdge sign
  have vals := value_at_exceptional J sign bounds (zeroU _ u.property) (U := U)
  have cover := filters_cover T w vals
  have nz := filter_split T w (a := -1) (b := 0) (by decide)
  have np := filter_split T w (a := -1) (b := 1) (by decide)
  have zp := filter_split T w (a := 0) (b := 1) (by decide)
  refine ⟨T.filter (fun e => w e = -1), T.filter (fun e => w e = 0), T.filter (fun e => w e = 1),
    nz, np, zp, k - (J.incidenceFinset u.val ∩ S).card, ?_, ?_⟩
  · have eq := congrArg Finset.card cover
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨np, zp⟩), card_union_of_disjoint nz] at eq
    rw [eq]
    exact (quota_feasible J chosen _ (degree _ u.property) cap₁ cap₂).2
  · obtain ⟨e, he, z⟩ := neutral u.val u.property
    exact card_pos.mpr ⟨e, mem_filter.mpr ⟨he, z⟩⟩

/-- Every chosen inner edge has signed weight zero. -/
theorem inner_weight {U : Finset V} (sign : V → ℤ) (zeroU : ∀ u ∈ U, sign u = 0)
    {e : Sym2 V} (he : e ∈ inner J U) : signedEdge sign e = 0 := by
  induction e using Sym2.inductionOn with
  | _ x y =>
    have h := (mem_filter.mp he).2
    have hx := zeroU x (h (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inl rfl))))
    have hy := zeroU y (h (Sym2.mem_toFinset.mpr (Sym2.mem_iff.mpr (Or.inr rfl))))
    simp [signedEdge, hx, hy]

/-- A single subset of the edges of `J` retains exactly the fixed exceptional edges,
meets every exceptional vertex exactly `k` times, and has the prescribed total weight.
Its remaining edges are confined to the exceptional stars. -/
theorem allocate_exceptional (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0)
    (w : ℤ)
    (range : let star := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
             (∑ u : U, (star u).lower) ≤ w ∧ w ≤ ∑ u : U, (star u).upper) :
    ∃ F ⊆ J.edgeFinset, F ∩ inner J U = S ∧
      (∀ u ∈ U, (J.incidenceFinset u ∩ F).card = k) ∧
      (∀ e ∈ F, ∃ u ∈ U, u ∈ e) ∧ ∑ e ∈ F, signedEdge sign e = w := by
  classical
  let star := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
  have edges (u : U) : (star u).edges = free J U u.val :=
    filters_cover _ _ (value_at_exceptional J sign bounds (zeroU _ u.property))
  obtain ⟨T, sub, cards, val⟩ := select_stars (univ : Finset U) star (signedEdge sign)
    (fun u _ v _ hne => by
      rw [edges, edges]
      exact free_disjoint J u.property v.property (fun h => hne (Subtype.ext h)))
    (fun _ _ _ he => (mem_filter.mp he).2)
    (fun _ _ _ he => (mem_filter.mp he).2)
    (fun _ _ _ he => (mem_filter.mp he).2) range.1 range.2
  have owner {e : Sym2 V} (he : e ∈ T) : ∃ u : U, e ∈ free J U u.val := by
    obtain ⟨u, _, hu⟩ := mem_biUnion.mp (sub he)
    exact ⟨u, edges u ▸ hu⟩
  have noInner {e : Sym2 V} (he : e ∈ T) : e ∉ inner J U := by
    obtain ⟨_, hu⟩ := owner he
    exact (mem_sdiff.mp hu).2
  have sep : Disjoint T S := Finset.disjoint_left.mpr fun _ he hs => noInner he (chosen hs)
  refine ⟨T ∪ S, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    rcases mem_union.mp he with ht | hs
    · obtain ⟨u, hu⟩ := owner ht
      exact J.incidenceFinset_subset u.val (mem_sdiff.mp hu).1
    · exact (mem_filter.mp (chosen hs)).1
  · ext e
    simp only [mem_inter, mem_union]
    constructor
    · rintro ⟨ht | hs, hI⟩
      · exact (noInner ht hI).elim
      · exact hs
    · exact fun hs => ⟨Or.inr hs, chosen hs⟩
  · intro u hu
    have eq : J.incidenceFinset u ∩ T = T ∩ (star ⟨u, hu⟩).edges := by
      rw [edges]
      ext e
      simp only [mem_inter, free, mem_sdiff]
      exact ⟨fun h => ⟨h.2, h.1, noInner h.2⟩, fun h => ⟨h.2.1, h.1⟩⟩
    have c := cards ⟨u, hu⟩ (mem_univ _)
    change (T ∩ (star ⟨u, hu⟩).edges).card = k - (J.incidenceFinset u ∩ S).card at c
    rw [inter_union_distrib_left, card_union_of_disjoint (sep.mono inter_subset_right inter_subset_right),
      eq, c]
    have := (quota_feasible J chosen u (degree u hu) cap₁ cap₂).1
    omega
  · intro e he
    rcases mem_union.mp he with ht | hs
    · obtain ⟨u, hu⟩ := owner ht
      exact ⟨u.val, u.property, (J.mem_incidenceFinset.mp (mem_sdiff.mp hu).1).2⟩
    · obtain ⟨⟨x, y⟩, rfl⟩ := Sym2.mk_surjective e
      have hx : x ∈ s(x, y) := Sym2.mem_iff.mpr (Or.inl rfl)
      exact ⟨x, (mem_filter.mp (chosen hs)).2 (Sym2.mem_toFinset.mpr hx), hx⟩
  · have z : ∑ e ∈ S, signedEdge sign e = 0 :=
      sum_eq_zero fun _ he => inner_weight J sign zeroU (chosen he)
    rw [sum_union sep, val, z, add_zero]

end Conformability.ExceptionalEdges
