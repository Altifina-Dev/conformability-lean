import Conformability.LoadedCoreGeometry
import Conformability.EvenAdmissibleRobustCore

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private fullDegree_of_deficiency_lt from Conformability.AdmissibleOddCore
open private splitDegree from Conformability.OddCorePreparation

/-- In the even, small-boundary case the actual admissible host supplies
the exterior coloring and the list restrictions. The original crossing
tree uses exactly those same lists. -/
theorem even_small_boundary_crossings (k : ℕ) (large : 10000≤k) :
    ∃ N : ℕ, ∀ {V X : Type*} [Fintype V] [Fintype X] (G : SimpleGraph (V⊕X)) [DecidableRel G.Adj]
      {D : ℕ}, N≤D → (∀ v, G.degree v≤D) → Admissible G D → Fintype.card V+Fintype.card X+1≤2*D →
      Even (Fintype.card V) → Fintype.card V+deficiency (shoreGraph G) D≤2*(D+1) →
      ∀ (A B U : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U →
      A∪B∪U=univ → U.card≤a → 100*a≤D/(k*k) → D≤A.card+a → D≤B.card+a →
      (∀ v∈A, D≤((shoreGraph G).neighborFinset v∩A).card+a) →
      (∀ v∈B, D≤((shoreGraph G).neighborFinset v∩B).card+a) →
      ∃ (prep : EvenCorePreparation G D) (_ : ListEdgeColoring (exteriorGraph G) prep.exteriorPalette)
        (A' B' T : Finset V), A⊆A' ∧ B⊆B' ∧ T⊆U ∧ Disjoint A' B' ∧ Disjoint A' T ∧
        Disjoint B' T ∧ A'∪B'∪T=univ ∧ (∀ v, (prep.palette v).card=(shoreGraph G).degree v) ∧
        (∀ l, Even ((univ.filter (fun v => l∈prep.palette v)).card)) ∧
        ∃ R : PhysicalCrossingTree (shoreGraph G) A' B' ∅ D prep.palette, R.LoadAtMost (a+D/(k*k)+1) := by
  obtain ⟨N,paths⟩ := loaded_original_ordinary_paths k large
  refine ⟨max N (100*k*k),?_⟩
  intro V X _ _ G dec D big cap admissible order even boundary A B U a ab au bu cover small cut lowerA lowerB left right
  classical
  have standard : dec=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dec
  let J := shoreGraph G
  have n : A.card+B.card≤Fintype.card V := by rw [←card_union_of_disjoint ab];exact card_le_univ _
  have smallD : 100*a≤D := cut.trans (Nat.div_le_self ..)
  have kpos : 0<k := by omega
  have k₂ : 0<k*k := Nat.mul_pos kpos kpos
  have largeD := (le_max_right ..).trans big
  have kD : 100*k≤D := by have := Nat.mul_le_mul_right (100*k) (show 1≤k by omega);nlinarith
  have capJ (v : V) : J.degree v≤D := by have := splitDegree G v;have := cap (.inl v);change (shoreGraph G).degree v≤D;omega
  have total := coreBoundary_total_card G cap
  have count : Fintype.card (CrossingAt G)≤Fintype.card (CoreBoundaryEdge G D) :=
    Fintype.card_le_of_injective Sum.inl Sum.inl_injective
  have conf := admissible.conformable_of_occurs (show Occurs J G from ⟨⟨Sum.inl,Sum.inl_injective⟩,fun {_ _} h => h⟩)
    (fullDegree_of_deficiency_lt J capJ (by change deficiency (shoreGraph G) D<Fintype.card V;omega))
  obtain ⟨prep⟩ := even_core_preparation G D cap order (by omega) even conf boundary (by omega) (by omega)
    (fun _ excess => by omega)
  obtain ⟨outside⟩ := prep.color_exterior_stars cap (by omega) univ (fun _ _ => mem_univ _) (by rw [card_univ];omega)
  have eq : touchingCenters (exteriorGraph G) univ=exteriorGraph G := by ext x y;simp [touchingCenters]
  rw [eq] at outside
  obtain ⟨sizes,cols⟩ := prep.palette_counts cap even
  have t := (Nat.le_div_iff_mul_le k₂).mp cut
  have h : deficiency (shoreGraph G) D≤D/k := by
    apply (Nat.le_div_iff_mul_le kpos).mpr
    have low : 100*a*k≤100*a*(k*k) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_right _ kpos)
    have d : deficiency (shoreGraph G) D≤2*a+2 := by omega
    have mul := Nat.mul_le_mul_right k d
    nlinarith
  have low (v : V) : D-J.degree v≤D/k := by
    have s : D-J.degree v≤deficiency J D := single_le_sum (f:=fun v => D-J.degree v) (fun _ _ => Nat.zero_le _) (mem_univ v)
    exact s.trans h
  obtain ⟨A',B',T,aa,bb,tu,dis,az,bz,part,tree⟩ := paths ((le_max_left ..).trans big) capJ (by omega)
    (by change deficiency (shoreGraph G) D<D;omega) A B U ∅ a ab au bu cover (empty_subset _) small
    (by simp) cut lowerA lowerB left right (fun v _ => low v) (by simp) prep.palette (fun v _ => by
      rw [card_compl,Fintype.card_fin];have := (sizes v).2;simpa using (by omega : D+1-(prep.palette v).card≤1+D/k))
    (fun i => by simpa using ((cols i).2.trans (by omega : 2≤10)))
  simp only [empty_union] at az bz part
  exact ⟨prep,outside,A',B',T,aa,bb,tu,dis,az,bz,part,fun v => (sizes v).1,fun i => (cols i).1,tree⟩
end Conformability.CrossingSelection
