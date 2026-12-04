import Conformability.BlockedCut
import Conformability.BipartiteOrdinaryDegrees

/-! Local optimality and the total exceptional-vertex deficit at a maximum cut in §6. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

private theorem insert_cut (A : Finset V) (x : V) (hx : x ∉ A) :
    edgeCutSize G (insert x A) + (G.neighborFinset x ∩ A).card =
      edgeCutSize G A + (G.neighborFinset x \ A).card := by
  let row (v : V) := (G.neighborFinset v \ insert x A).card
  let tag (v : V) : ℕ := if G.Adj x v then 1 else 0
  have remove (v : V) : G.neighborFinset v \ insert x A = (G.neighborFinset v \ A).erase x := by
    ext z
    simp [and_assoc,and_comm]
  have drop (v : V) : row v + tag v = (G.neighborFinset v \ A).card := by
    dsimp [row,tag]
    rw [remove]
    by_cases h : G.Adj x v
    · have he : x ∈ G.neighborFinset v \ A := mem_sdiff.mpr ⟨(G.mem_neighborFinset v x).mpr h.symm,hx⟩
      simp [h,card_erase_add_one he]
    · have he : x ∉ G.neighborFinset v \ A := fun he => h ((G.mem_neighborFinset v x).mp (mem_sdiff.mp he).1).symm
      simp [h,erase_eq_of_notMem he]
  have count : (∑ v ∈ A, tag v) = (G.neighborFinset x ∩ A).card := by
    dsimp [tag]
    rw [← card_filter]
    congr 1
    ext v
    simp [and_comm]
  have self : row x = (G.neighborFinset x \ A).card := by
    simpa [tag] using drop x
  have total := sum_congr (s₁ := A) rfl (fun v _ => drop v)
  rw [sum_add_distrib,count] at total
  simp only [edgeCutSize,sum_insert hx]
  change row x + (∑ v ∈ A, row v) + _ = _ + _
  omega

/-- At each vertex of a maximum cut at least as many neighbors cross as stay
on its own shore. -/
theorem maximum_cut_local (A : Finset V) (best : ∀ S, edgeCutSize G S ≤ edgeCutSize G A)
    (u : V) : G.degree u ≤ 2*(crossNeighbors G A u).card := by
  have outside (S : Finset V) (opt : ∀ T, edgeCutSize G T ≤ edgeCutSize G S) (hu : u ∉ S) :
      G.degree u ≤ 2*(G.neighborFinset u ∩ S).card := by
    have swap := insert_cut G S u hu
    have := opt (insert u S)
    have count := card_inter_add_card_sdiff (G.neighborFinset u) S
    rw [G.card_neighborFinset_eq_degree] at count
    omega
  by_cases hu : u ∈ A
  · have eq : crossNeighbors G A u = G.neighborFinset u ∩ Aᶜ := by
      ext z
      simp [crossNeighbors,hu]
    rw [eq]
    apply outside Aᶜ (fun T => (edgeCutSize_compl G A).symm ▸ best T)
    simpa using hu
  · have eq : crossNeighbors G A u = G.neighborFinset u ∩ A := by
      ext z
      simp [crossNeighbors,hu]
    rw [eq]
    exact outside A best hu

/-- The sum of crossing deficits is the ambient degree total minus twice the
cut, including deficiency at the original vertices. -/
theorem total_cross_deficit (A : Finset V) (D : ℕ) (cap : ∀ u, G.degree u ≤ D) :
    (∑ u : V, (D-(crossNeighbors G A u).card)) + 2*edgeCutSize G A = Fintype.card V*D := by
  have side (S : Finset V) : (∑ u ∈ S, (crossNeighbors G S u).card) = edgeCutSize G S := by
    apply sum_congr rfl
    intro u hu
    congr 1
    ext z
    simp [crossNeighbors,hu]
  have compl (u : V) : crossNeighbors G Aᶜ u = crossNeighbors G A u := by
    ext z
    simp [crossNeighbors]
    tauto
  have total : ∑ u, (crossNeighbors G A u).card = 2*edgeCutSize G A := by
    rw [← sum_add_sum_compl A, side]
    have right := side Aᶜ
    simp_rw [compl] at right
    rw [right,edgeCutSize_compl]
    omega
  rw [← total,← sum_add_distrib]
  calc
    _ = ∑ _u : V, D := sum_congr rfl fun u _ => Nat.sub_add_cancel
      (((card_le_card (filter_subset _ _)).trans (G.card_neighborFinset_eq_degree u).le).trans (cap u))
    _ = _ := by simp

/-- A direct counting bound on the number of vertices with large crossing deficit. -/
theorem exceptional_count (A : Finset V) (D t : ℕ) (cap : ∀ u, G.degree u ≤ D) :
    let U := univ.filter (fun v => t < D-(crossNeighbors G A v).card)
    (t+1)*U.card + 2*edgeCutSize G A ≤ Fintype.card V*D := by
  intro U
  have h := sum_le_sum (s := U) (fun u hu => Nat.succ_le_of_lt (mem_filter.mp hu).2)
  change (∑ _u ∈ U, (t+1)) ≤ ∑ u ∈ U, (D-(crossNeighbors G A u).card) at h
  have sub := sum_le_sum_of_subset_of_nonneg (f := fun u => D-(crossNeighbors G A u).card)
    (subset_univ U) (fun _ _ _ => Nat.zero_le _)
  have mulBound : U.card*(t+1) ≤ ∑ u ∈ U, (D-(crossNeighbors G A u).card) := by simpa using h
  have eq := total_cross_deficit G A D cap
  rw [Nat.mul_comm (t+1)]
  exact (Nat.add_le_add_right (mulBound.trans sub) _).trans_eq eq

/-- Exceptional centers have at most `D-t` ordinary neighbors on either shore when
their crossing deficit exceeds `t` and the cut is maximum. -/
theorem maximum_cut_neighbor_cap (A : Finset V) (D t : ℕ) (cap : ∀ u, G.degree u ≤ D)
    (best : ∀ S, edgeCutSize G S ≤ edgeCutSize G A) (half : 2*t ≤ D)
    {u : V} (high : t < D-(crossNeighbors G A u).card) :
    (G.neighborFinset u ∩ A).card ≤ D-t ∧ (G.neighborFinset u ∩ Aᶜ).card ≤ D-t := by
  have localBound := maximum_cut_local G A best u
  have both : (G.neighborFinset u ∩ A).card + (G.neighborFinset u ∩ Aᶜ).card = G.degree u := by
    have eq : G.neighborFinset u ∩ Aᶜ = G.neighborFinset u \ A := by ext v; simp
    rw [eq,card_inter_add_card_sdiff,G.card_neighborFinset_eq_degree]
  have := cap u
  by_cases hu : u ∈ A
  · have eq : crossNeighbors G A u = G.neighborFinset u ∩ Aᶜ := by
      ext z
      simp [crossNeighbors,hu]
    rw [eq] at localBound high
    omega
  · have eq : crossNeighbors G A u = G.neighborFinset u ∩ A := by
      ext z
      simp [crossNeighbors,hu]
    rw [eq] at localBound high
    omega

end Conformability.BipartiteAuxiliary
