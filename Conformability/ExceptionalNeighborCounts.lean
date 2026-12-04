import Conformability.AllocationMeanGraph
import Conformability.BipartiteDemand

/-! The lower allocation endpoint from the actual ordinary neighbors of each exceptional vertex. -/

namespace Conformability.ExceptionalEdges

open Finset SimpleGraph
open scoped Classical
open private filters_cover filter_split value_at_exceptional from Conformability.ExceptionalEdges

variable {V : Type*} [Fintype V] [DecidableEq V] (J : SimpleGraph V) [DecidableRel J.Adj]

private theorem signed_free_neighbors (U : Finset V) (sign : V → ℤ) (i : ℤ)
    (u : V) (hz : sign u = 0) :
    ((free J U u).filter fun e => signedEdge sign e = i).card ≤
      ((J.neighborFinset u).filter fun v => sign v = i).card := by
  let T := (J.neighborFinset u).filter (fun v => sign v = i)
  apply le_trans (card_le_card (t := T.image (fun v => s(u,v))) ?_) card_image_le
  intro e he
  obtain ⟨h,hw⟩ := mem_filter.mp he
  have inc := J.mem_incidenceFinset.mp (mem_sdiff.mp h).1
  obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp inc.2
  exact mem_image.mpr ⟨v,mem_filter.mpr ⟨(J.mem_neighborFinset u v).mpr inc.1,
    by simpa [signedEdge,hz] using hw⟩,rfl⟩

/-- All assignments of the exceptional-exceptional edges leave sufficiently
many places in each family if the numbers of ordinary neighbors of either sign
are at most `N` and the two scalar fraction inequalities hold. -/
theorem fraction_slots_of_neighbors (U : Finset V) (S : Finset (Sym2 V)) (chosen : S ⊆ inner J U)
    (sign : V → ℤ) (bounds : ∀ v, -1 ≤ sign v ∧ sign v ≤ 1) (zeroU : ∀ u ∈ U, sign u = 0)
    (q k : ℕ) (degree : ∀ u ∈ U, J.degree u = q) (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ q)
    (neutral : ∀ u ∈ U, ∃ e ∈ free J U u, signedEdge sign e = 0)
    (N : ℕ) (rows : ∀ u ∈ U, ∀ i : ℤ, i = -1 ∨ i = 1 →
      ((J.neighborFinset u).filter fun v => sign v = i).card ≤ N)
    (frac₁ : k*N ≤ q*(k-U.card)) (frac₂ : (q-k)*N ≤ q*(q-k-U.card)) :
    let s := exceptionalStar J U S chosen sign bounds zeroU q k degree cap₁ cap₂ neutral
    ∀ u : U, (k : ℤ)*(s u).neg.card ≤ q*(s u).quota ∧
      ((q : ℤ)-k)*(s u).pos.card ≤ q*(((s u).neg.card : ℤ)+(s u).zero.card+
          (s u).pos.card-(s u).quota) := by
  intro s u
  let T := free J U u.val
  let w := signedEdge sign
  let I := J.incidenceFinset u.val
  have fixedCap := card_inner_incidence_le J U u.val
  have fixedSub : I ∩ S ⊆ I ∩ inner J U :=
    fun _ he => mem_inter.mpr ⟨(mem_inter.mp he).1,chosen (mem_inter.mp he).2⟩
  have fixedCount := card_le_card fixedSub
  have all := card_sdiff_add_card_inter I (inner J U)
  rw [show I.card = q from (J.card_incidenceFinset_eq_degree u.val).trans (degree _ u.property)] at all
  have eq := congrArg Finset.card (filters_cover T w
    (value_at_exceptional J sign bounds (zeroU _ u.property) (U := U)))
  rw [card_union_of_disjoint (disjoint_union_left.mpr
    ⟨filter_split T w (a := -1) (b := 1) (by decide),filter_split T w (a := 0) (b := 1) (by decide)⟩),
    card_union_of_disjoint (filter_split T w (a := -1) (b := 0) (by decide))] at eq
  change (s u).neg.card+(s u).zero.card+(s u).pos.card=T.card at eq
  change T.card + (I ∩ inner J U).card = q at all
  change (I ∩ inner J U).card ≤ U.card at fixedCap
  have quota : (s u).quota = k-(I ∩ S).card := rfl
  have n := (signed_free_neighbors J U sign (-1) u.val (zeroU _ u.property)).trans
    (rows _ u.property (-1) (Or.inl rfl))
  have p := (signed_free_neighbors J U sign 1 u.val (zeroU _ u.property)).trans
    (rows _ u.property 1 (Or.inr rfl))
  change (s u).neg.card ≤ N at n
  change (s u).pos.card ≤ N at p
  have q₁ : k-U.card ≤ (s u).quota := by omega
  have q₂ : q-k-U.card ≤ ((s u).neg.card + (s u).zero.card + (s u).pos.card)-(s u).quota := by omega
  have left := ((Nat.mul_le_mul_left k n).trans frac₁).trans (Nat.mul_le_mul_left q q₁)
  have right := ((Nat.mul_le_mul_left (q-k) p).trans frac₂).trans (Nat.mul_le_mul_left q q₂)
  have valid : (s u).quota ≤ (s u).neg.card + (s u).zero.card + (s u).pos.card := (s u).room
  have hq : k ≤ q := by omega
  constructor
  · exact_mod_cast left
  · exact_mod_cast right

end Conformability.ExceptionalEdges

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every positive or negative neighbor of an exceptional center in the auxiliary
graph is an original ordinary neighbor on the corresponding shore. -/
theorem signed_neighbor_cap (A U : Finset V) (D N : ℕ)
    (rows : ∀ u ∈ U, ((G.neighborFinset u) ∩ A).card ≤ N ∧
      ((G.neighborFinset u) ∩ Aᶜ).card ≤ N)
    (u : Vertex G D) (hu : u ∈ exceptional G U D) (i : ℤ) (hi : i = -1 ∨ i = 1) :
    (((graph G A U D).neighborFinset u).filter fun v => sign G A U D v = i).card ≤ N := by
  obtain ⟨x,hx,rfl⟩ := mem_map.mp hu
  let B := if i = 1 then A else Aᶜ
  have bound : ((G.neighborFinset x) ∩ B).card ≤ N := by
    rcases hi with rfl | rfl <;> simp [B,(rows x hx).1,(rows x hx).2]
  apply le_trans (card_le_card (t := ((G.neighborFinset x ∩ B).map Function.Embedding.inl)) ?_)
    ((card_map _).le.trans bound)
  rintro (v | y) he
  · obtain ⟨edge,sgn⟩ := mem_filter.mp he
    have adj := ((graph G A U D).mem_neighborFinset _ _).mp edge
    change keep G A U x v at adj
    apply mem_map.mpr
    refine ⟨v,mem_inter.mpr ⟨(G.mem_neighborFinset x v).mpr adj.1,?_⟩,rfl⟩
    rcases hi with rfl | rfl <;> by_cases hu : v ∈ U <;> by_cases ha : v ∈ A <;>
      simp_all [sign,B]
  · have sgn := (mem_filter.mp he).2
    rcases hi with rfl | rfl <;> simp [sign] at sgn

/-- The lower endpoint for the physical auxiliary graph is at most the proportional
share of its total signed incidence, after *any* choices on exceptional-exceptional edges. -/
theorem physical_lower_share (A U : Finset V) (D k N : ℕ) (cap : ∀ v, G.degree v ≤ D)
    (cap₁ : U.card ≤ k) (cap₂ : k + U.card ≤ D+1)
    (rows : ∀ u ∈ U, ((G.neighborFinset u) ∩ A).card ≤ N ∧
      ((G.neighborFinset u) ∩ Aᶜ).card ≤ N)
    (frac₁ : k*N ≤ (D+1)*(k-U.card)) (frac₂ : (D+1-k)*N ≤ (D+1)*(D+1-k-U.card))
    (S : Finset (Sym2 (Vertex G D)))
    (chosen : S ⊆ ExceptionalEdges.inner (graph G A U D) (exceptional G U D)) :
    let J := graph G A U D
    let C := exceptional G U D
    let w := sign G A U D
    let s := ExceptionalEdges.exceptionalStar J C S chosen w (sign_bounds G A U D)
      (exceptional_sign G A U D) (D+1) k (exceptional_degree G A U D cap)
      (by simpa [C] using cap₁) (by simpa [C] using cap₂) (neutral_edges G A U D)
    ((D:ℤ)+1)*((∑ u : C, (s u).lower) - (ExceptionalEdges.bucket J C w (-1)).card -
      2*(ExceptionalEdges.bucket J C w (-2)).card) ≤
      k*(D*((A \ U).card : ℤ) - D*((Aᶜ \ U).card : ℤ)) := by
  intro J C w s
  have h₁ : C.card ≤ k := by simpa [C] using cap₁
  have h₂ : k+C.card ≤ D+1 := by simpa [C] using cap₂
  have slots := ExceptionalEdges.fraction_slots_of_neighbors J C S chosen w
    (sign_bounds G A U D) (exceptional_sign G A U D) (D+1) k (exceptional_degree G A U D cap)
    h₁ h₂ (neutral_edges G A U D) N (signed_neighbor_cap G A U D N rows)
    (by simpa [C] using frac₁) (by simpa [C] using frac₂)
  have low := ExceptionalEdges.lower_share_of_graph J C S chosen w (sign_bounds G A U D)
    (exceptional_sign G A U D) (D+1) k (exceptional_degree G A U D cap) h₁ h₂
    (neutral_edges G A U D) slots
  rw [total_edge_weight G A U D cap] at low
  simpa only [Nat.cast_add,Nat.cast_one,mul_sub] using low

end Conformability.BipartiteAuxiliary
