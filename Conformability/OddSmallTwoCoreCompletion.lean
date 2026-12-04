import Conformability.SmallResidualCoreCompletion
import Conformability.TwoCorePreparedGeometry
import Conformability.OddTwoCoreLists

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

/-- The odd small-boundary branch of Section 4.1 starting with the
admissible graph, the two cores and the original numerical conditions. -/
theorem odd_small_two_core_completion :
    ∃ α : ℝ, 0<α ∧ ∃ N : ℕ, ∀ {V X : Type*} [Fintype V] [Fintype X] (G : SimpleGraph (V⊕X))
      [DecidableRel G.Adj] {D : ℕ}, N≤D → Admissible G D → (∀ v, G.degree v≤D) →
      Fintype.card V+Fintype.card X+1≤2*D → Odd (Fintype.card V) → D+1+deficiency (shoreGraph G) D≤Fintype.card V →
      ∀ (A B U : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U → A∪B∪U=univ →
      (a:ℝ)≤α*D → U.card≤a → D≤A.card+a → A.card≤D+a → D≤B.card+a → B.card≤D+a →
      (∀ v∈A, D≤((shoreGraph G).neighborFinset v∩A).card+a) →
      (∀ v∈B, D≤((shoreGraph G).neighborFinset v∩B).card+a) → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨k,large,N₀,complete⟩ := small_residual_core_completion
  obtain ⟨η,ηpos,N₁,paths⟩ := prepared_original_marked_paths k large
  let α : ℝ := min η (1/(100*k*k))
  have kn : 0<k := by omega
  have kr : (0:ℝ)<k := by exact_mod_cast kn
  have dm : (0:ℝ)<100*k*k := by positivity
  refine ⟨α,lt_min ηpos (one_div_pos.mpr dm),max N₀ N₁,?_⟩
  intro V X _ _ G dec D big admissible cap order odd room A B U a ab au bu cover ascale us la ua lb ub left right
  classical
  have standard : dec=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dec
  let J := shoreGraph G
  have capJ (v : V) : J.degree v≤D := by have := splitDegree G v;have := cap (.inl v);change (shoreGraph G).degree v≤D;omega
  have small := ascale.trans (mul_le_mul_of_nonneg_right (min_le_right η _) (Nat.cast_nonneg D))
  have tol := ascale.trans (mul_le_mul_of_nonneg_right (min_le_left η _) (Nat.cast_nonneg D))
  have cut : 100*a≤D/(k*k) := by
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos kn kn)).mpr
    have hh : (a:ℝ)≤(D:ℝ)/(100*k*k) := by simpa [div_eq_mul_inv,mul_comm] using small
    have hh' := (le_div_iff₀ dm).mp hh
    exact_mod_cast (show (100*(a:ℝ))*((k:ℝ)*k)≤D by linarith)
  obtain ⟨prep,_,_,_⟩ := odd_core_preparation_of_admissible G D admissible cap odd room order
  obtain ⟨Z,A',B',T,O',p,zu,zs,low,aa,bb,tu,ab',az,bz,part,zt,loadA,loadB,legal,same,R,load⟩ :=
    paths prep.inner (coreOmissions prep.boundary) prep.extremal prep.omissions
      (fun _ hv => (mem_filter.mp hv).2) (.inr (fun _ hv => mem_filter.mpr ⟨mem_univ _,hv⟩))
      ((le_max_right ..).trans big) capJ (by omega) room A B U a ab au bu cover tol us la ua lb ub left right
  obtain ⟨c,avoid,rows,cols,miss,omitted,glue⟩ := odd_two_core_lists prep Z legal p same order odd capJ a (D/k) low
    (class_bound_from_dense_cores prep.inner A B U cover ua ub us left right)
  have size := card_le_univ (A'∪B')
  rw [card_union_of_disjoint ab'] at size
  have a' := card_le_card aa
  have b' := card_le_card bb
  obtain ⟨f⟩ := complete J ((le_max_left ..).trans big) A' B' Z T a cut ab' az bz zt part ((card_le_card tu).trans us)
    (by omega) (by omega) (by omega) (by omega) (fun v hv => by have := low v hv;change D≤(shoreGraph G).degree v+D/k;omega)
    loadA loadB p.free c avoid rows cols (fun v hv => (miss v hv).trans (by omega))
    (fun i => (omitted i).trans (by omega)) R load
  exact glue f
end Conformability.CrossingSelection
