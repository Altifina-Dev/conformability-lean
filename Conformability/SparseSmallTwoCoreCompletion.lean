import Conformability.OrdinarySmallTwoCoreCompletion
import Conformability.SmallSparsePreparation

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

/-- Case (2) of Section 4.1. The sparse auxiliary graph chooses the
initial palettes on the original exterior, and the two cores complete
that exact preparation. -/
theorem sparse_small_two_core_completion :
    ∃ k : ℕ, 10000≤k ∧ ∃ N : ℕ, ∀ {V X : Type*} [Fintype V] [Fintype X] (G : SimpleGraph (V⊕X))
      [DecidableRel G.Adj] {D : ℕ}, N≤D → (∀ v, G.degree v≤D) →
      Fintype.card V+Fintype.card X+1≤2*D → deficiency (shoreGraph G) D<D →
      boundaryParityTarget D (Fintype.card V)≤deficiency (shoreGraph G) D →
      (∀ v : V, 2*(D-(shoreGraph G).degree v)≤min D (deficiency (shoreGraph G) D+boundaryParityTarget D (Fintype.card V))) →
      (∀ x : X, 2*(crossingAtOuter G x).card≤min D (deficiency (shoreGraph G) D+boundaryParityTarget D (Fintype.card V))) →
      ∀ (A B U : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U → A∪B∪U=univ →
      100*a≤D/(k*k) → U.card≤a → D≤A.card+a → D≤B.card+a →
      (∀ v∈A, D≤((shoreGraph G).neighborFinset v∩A).card+a) →
      (∀ v∈B, D≤((shoreGraph G).neighborFinset v∩B).card+a) → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨k,large,N,finish⟩ := ordinary_small_two_core_completion
  refine ⟨k,large,max N (1000*k*k),?_⟩
  intro V X _ _ G dr D big cap order budget target leftLoad rightLoad A B U a ab au bu cover small us la lb left right
  classical
  have standard : dr=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dr
  let J := shoreGraph G
  have n := card_le_univ (A∪B)
  rw [card_union_of_disjoint ab] at n
  have kn : 0<k := by omega
  have q : 100*a≤(D/k)/k := by simpa only [Nat.div_div_eq_div_mul] using small
  have m := (Nat.le_div_iff_mul_le kn).mp q
  have t : 1000*k≤D/k := (Nat.le_div_iff_mul_le kn).mpr ((le_max_right ..).trans big)
  have fine : 400*a≤D/k := (by
    calc 400*a≤(100*a)*k := by have := Nat.mul_le_mul_right (100*a) (show 4≤k by omega);nlinarith
         _≤D/k := m)
  have dk := Nat.div_le_self D k
  have capJ (v : V) : J.degree v≤D := by have := splitDegree G v;have := cap (.inl v);change (shoreGraph G).degree v≤D;omega
  obtain ⟨Z,P,c,high,zs,avoid,rows,cols,miss,omit',glue⟩ := small_sparse_preparation G D k cap (by omega)
    (by omega) (by omega) (by omega) budget target leftLoad rightLoad
  have clean (W : Finset V) (internal : ∀ v∈W, D≤(J.neighborFinset v∩W).card+a) (v) (hv : v∈W) : v∉Z := by
    intro hz
    have exceeds := (high v).mp hz
    have limit : (J.neighborFinset v∩W).card≤J.degree v := (card_le_card inter_subset_left).trans (J.card_neighborFinset_eq_degree v).le
    have := internal v hv
    change D/k<D-J.degree v at exceeds
    omega
  have zu : Z⊆U := by
    intro v hv
    have all' := (cover ▸ mem_univ v : v∈A∪B∪U)
    exact (mem_union.mp all').resolve_left (fun o => (mem_union.mp o).elim
      (fun ha => clean A left v ha hv) (fun hb => clean B right v hb hv))
  have tq : D/(k*k)≤D/k := Nat.div_le_div_left (Nat.le_mul_of_pos_right k kn) kn
  obtain ⟨f⟩ := finish J ((le_max_left ..).trans big) capJ (by omega) budget A B U Z a ab au bu cover zu us zs small
    la lb left right (fun v vz => le_of_not_gt (fun h => vz ((high v).mpr h)))
    (fun v vz => by have h := (high v).mp vz;change D/k<D-J.degree v at h;omega)
    P c avoid rows cols miss (fun i => (omit' i).trans (by omega))
  exact glue f
end Conformability.CrossingSelection
