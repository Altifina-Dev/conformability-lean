import Conformability.OrdinarySmallTwoCoreCompletion
import Conformability.EvenSmallBoundaryCrossings
import Conformability.EvenTotalCompletion

namespace Conformability.CrossingSelection
open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

set_option maxHeartbeats 950000 in
/-- Case (1) of Section 4.1. Complete both even-core shore palettes and
the boundary coloring of the original admissible graph. -/
theorem even_small_two_core_completion :
    ∃ k : ℕ, 10000≤k ∧ ∃ N : ℕ, ∀ {V X : Type*} [Fintype V] [Fintype X] (G : SimpleGraph (V⊕X))
      [DecidableRel G.Adj] {D : ℕ}, N≤D → (∀ v, G.degree v≤D) → Admissible G D →
      Fintype.card V+Fintype.card X+1≤2*D → Even (Fintype.card V) →
      Fintype.card V+deficiency (shoreGraph G) D≤2*(D+1) →
      ∀ (A B U : Finset V) (a : ℕ), Disjoint A B → Disjoint A U → Disjoint B U → A∪B∪U=univ →
      U.card≤a → 100*a≤D/(k*k) → D≤A.card+a → D≤B.card+a →
      (∀ v∈A, D≤((shoreGraph G).neighborFinset v∩A).card+a) →
      (∀ v∈B, D≤((shoreGraph G).neighborFinset v∩B).card+a) → Nonempty (TotalColoring G (D+1)) := by
  obtain ⟨k,large,N₀,complete⟩ := ordinary_small_two_core_completion
  obtain ⟨N₁,prepare⟩ := even_small_boundary_crossings k large
  refine ⟨k,large,max (max N₀ N₁) (100*k*k),?_⟩
  intro V X _ _ G dr D big cap admissible order even boundary A B U a ab au bu cover us cut la lb left right
  classical
  have standard : dr=Classical.decRel G.Adj := Subsingleton.elim _ _
  subst dr
  let J := shoreGraph G
  let Z : Finset V := ∅
  let e : V≃↥Zᶜ := ⟨fun v => ⟨v,by simp [Z]⟩,Subtype.val,fun _ => rfl,fun _ => rfl⟩
  let iso : J≃g afterStars J Z := ⟨e,Iff.rfl⟩
  have eqCard (p : V → Prop) [DecidablePred p] [DecidablePred (fun v : ↥Zᶜ => p v.val)] :
      (univ.filter (fun v : ↥Zᶜ => p v.val)).card=(univ.filter p).card := by
    apply card_bij (fun v _ => v.val)
    · intro v hv;exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩
    · intro _ _ _ _ eq;exact Subtype.ext eq
    · intro v hv;exact ⟨e v,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,rfl⟩
  obtain ⟨prep,outside,_,_,_,_,_,_,_,_,_,_,rows,cols,_⟩ :=
    prepare G ((le_max_right ..).trans ((le_max_left ..).trans big)) cap admissible order even boundary
      A B U a ab au bu cover us cut la lb left right
  have kn : 0<k := by omega
  have largeD : 100*k≤D/k := (Nat.le_div_iff_mul_le kn).mpr ((le_max_right ..).trans big)
  have fine : 100*a≤D/k := cut.trans (Nat.div_le_div_left (Nat.le_mul_of_pos_right k kn) kn)
  have n := card_le_univ (A∪B)
  rw [card_union_of_disjoint ab] at n
  have bud : deficiency J D≤D/k := by change deficiency (shoreGraph G) D≤D/k;omega
  have lk : D/k<D := by
    have d := Nat.div_mul_le_self D k
    have h := Nat.mul_le_mul_right (D/k) (show 2≤k by omega)
    nlinarith only [d,h,largeD,large]
  have low (v : V) : D-J.degree v≤D/k :=
    (single_le_sum (f:=fun v => D-J.degree v) (fun _ _ => Nat.zero_le _) (mem_univ v)).trans bud
  have capJ (v : V) : J.degree v≤D := by have := splitDegree G v;have := cap (.inl v);change (shoreGraph G).degree v≤D;omega
  let P (v : ↥Zᶜ) := prep.palette v.val
  let c : (afterStars J Z).Coloring (Fin (D+1)) := Coloring.mk (fun v => prep.inner v.val) (fun {_ _} h => prep.inner.valid h)
  have size (w : ↥Zᶜ) : (P w).card=(afterStars J Z).degree w :=
    (rows w.val).trans (iso.degree_eq w.val).symm
  obtain ⟨f⟩ := complete J ((le_max_left ..).trans ((le_max_left ..).trans big)) capJ (by omega) (bud.trans_lt lk)
    A B U Z a ab au bu cover (empty_subset _) us (by simp [Z]) cut la lb left right (fun v _ => low v) (by simp [Z])
    P c (fun v h => mem_compl.mp h (mem_insert_self ..)) size
    (fun i => (eqCard (fun v => i∈prep.palette v)) ▸ cols i) (fun w => by
      have h := low w.val;have := rows w.val;change D+1-(prep.palette w.val).card≤_;change D-(shoreGraph G).degree w.val≤D/k at h;omega)
    (fun i => by
      change (univ.filter (fun v : ↥Zᶜ => i∉prep.palette v.val)).card ≤ 10+Z.card
      rw [eqCard (fun v : V => i∉prep.palette v)]
      exact ((prep.palette_counts cap even).2 i).2.trans (by omega))
  apply prep.complete _ outside
  exact ⟨fun x y => f.label (e x) (e y),fun x y => f.symm _ _,
    fun x y z xy xz eq => e.injective (f.proper (e x) (e y) (e z) xy xz eq),fun x y xy => f.permitted (e x) (e y) xy⟩
end Conformability.CrossingSelection
