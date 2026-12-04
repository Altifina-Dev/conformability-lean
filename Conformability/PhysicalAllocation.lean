import Conformability.Allocation
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Selecting actual edges in independent stars with prescribed exact quotas. -/

namespace Conformability.SignedAllocation

open Finset

variable {E I : Type*} [DecidableEq E] [DecidableEq I]

def Star.edges (s : Star E) : Finset E := (s.neg ∪ s.zero) ∪ s.pos

/-- Convert the three choices in a signed star into a single set of selected edges. -/
theorem Star.select (s : Star E) (weight : E → ℤ)
    (hn : ∀ e ∈ s.neg, weight e = -1) (hz : ∀ e ∈ s.zero, weight e = 0)
    (hp : ∀ e ∈ s.pos, weight e = 1) {w : ℤ} (hr : s.realizes w) :
    ∃ T ⊆ s.edges, T.card = s.quota ∧ ∑ e ∈ T, weight e = w := by
  obtain ⟨N, hN, Z, hZ, P, hP, card, val⟩ := hr
  have nz := s.neg_zero.mono hN hZ
  have np := s.neg_pos.mono hN hP
  have zp := s.zero_pos.mono hZ hP
  have npz : Disjoint (N ∪ Z) P := disjoint_union_left.mpr ⟨np, zp⟩
  refine ⟨(N ∪ Z) ∪ P, union_subset_union (union_subset_union hN hZ) hP, ?_, ?_⟩
  · rwa [card_union_of_disjoint npz, card_union_of_disjoint nz]
  · rw [sum_union npz, sum_union nz]
    have n : ∑ e ∈ N, weight e = -(N.card : ℤ) := by
      calc
        _ = ∑ _e ∈ N, (-1 : ℤ) := sum_congr rfl fun e he => hn e (hN he)
        _ = _ := by simp
    have z : ∑ e ∈ Z, weight e = 0 := sum_eq_zero fun e he => hz e (hZ he)
    have p : ∑ e ∈ P, weight e = (P.card : ℤ) := by
      calc
        _ = ∑ _e ∈ P, (1 : ℤ) := sum_congr rfl fun e he => hp e (hP he)
        _ = _ := by simp
    omega

private theorem sums_of_intervals (centers : Finset I) (lo hi : I → ℤ)
    (ordered : ∀ i ∈ centers, lo i ≤ hi i) (w : ℤ)
    (low : ∑ i ∈ centers, lo i ≤ w) (high : w ≤ ∑ i ∈ centers, hi i) :
    ∃ f : I → ℤ, (∀ i ∈ centers, lo i ≤ f i ∧ f i ≤ hi i) ∧ ∑ i ∈ centers, f i = w := by
  classical
  induction centers using Finset.induction_on generalizing w with
  | empty => exact ⟨fun _ => 0, by simp, by simpa using (le_antisymm high low).symm⟩
  | @insert i t hi' ih =>
    rw [sum_insert hi'] at low high
    have oi := ordered i (mem_insert_self ..)
    have ot : ∀ j ∈ t, lo j ≤ hi j := fun j hj => ordered j (mem_insert_of_mem hj)
    have bounds := sum_le_sum ot
    let c := max (lo i) (w - ∑ j ∈ t, hi j)
    have hc : lo i ≤ c ∧ c ≤ hi i ∧ (∑ j ∈ t, lo j) ≤ w - c ∧ w - c ≤ ∑ j ∈ t, hi j := by
      dsimp [c]
      omega
    obtain ⟨f, hf, he⟩ := ih ot (w - c) hc.2.2.1 hc.2.2.2
    let f' (j : I) := if j = i then c else f j
    refine ⟨f', ?_, ?_⟩
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · simpa [f'] using And.intro hc.1 hc.2.1
      · simpa [f', ne_of_mem_of_not_mem hj hi'] using hf j hj
    · have eq : ∑ j ∈ t, f' j = ∑ j ∈ t, f j :=
        sum_congr rfl fun j hj => by simp [f', ne_of_mem_of_not_mem hj hi']
      rw [sum_insert hi', eq, he]
      simp [f']

/-- Between the sums of the star minima and maxima, one physical edge set
simultaneously satisfies all quotas. Each selected edge keeps its original identity. -/
theorem select_stars (centers : Finset I) (star : I → Star E) (weight : E → ℤ)
    (separate : ∀ i ∈ centers, ∀ j ∈ centers, i ≠ j → Disjoint (star i).edges (star j).edges)
    (hn : ∀ i ∈ centers, ∀ e ∈ (star i).neg, weight e = -1)
    (hz : ∀ i ∈ centers, ∀ e ∈ (star i).zero, weight e = 0)
    (hp : ∀ i ∈ centers, ∀ e ∈ (star i).pos, weight e = 1)
    {w : ℤ} (low : ∑ i ∈ centers, (star i).lower ≤ w)
    (high : w ≤ ∑ i ∈ centers, (star i).upper) :
    ∃ F ⊆ centers.biUnion (fun i => (star i).edges),
      (∀ i ∈ centers, (F ∩ (star i).edges).card = (star i).quota) ∧ ∑ e ∈ F, weight e = w := by
  classical
  obtain ⟨f, hf, total⟩ := sums_of_intervals centers (fun i => (star i).lower)
    (fun i => (star i).upper) (fun i _ => (star i).lower_le_upper) w low high
  have choices (i : I) (hi : i ∈ centers) : ∃ T ⊆ (star i).edges,
      T.card = (star i).quota ∧ ∑ e ∈ T, weight e = f i :=
    (star i).select weight (hn i hi) (hz i hi) (hp i hi)
      (((star i).realizes_iff _).mpr (hf i hi))
  choose! T sub card sum using choices
  refine ⟨centers.biUnion T, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨i, hi, he⟩ := mem_biUnion.mp he
    exact mem_biUnion.mpr ⟨i, hi, sub i hi he⟩
  · intro i hi
    have eq : centers.biUnion T ∩ (star i).edges = T i := by
      ext e
      constructor
      · intro he
        obtain ⟨hunion, hstar⟩ := mem_inter.mp he
        obtain ⟨j, hj, he⟩ := mem_biUnion.mp hunion
        by_contra habs
        have hne : i ≠ j := by rintro rfl; exact habs he
        exact disjoint_left.mp (separate i hi j hj hne) hstar (sub j hj he)
      · exact fun he => mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, he⟩, sub i hi he⟩
    rw [eq, card i hi]
  · rw [sum_biUnion]
    · exact (sum_congr rfl sum).trans total
    · intro i hi j hj hne
      exact (separate i hi j hj hne).mono (sub i hi) (sub j hj)

end Conformability.SignedAllocation
