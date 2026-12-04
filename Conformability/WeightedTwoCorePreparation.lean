import Conformability.WeightedOmissionBound
import Conformability.SparsePreparationParameters

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private splitDegree from Conformability.OddCorePreparation

set_option maxHeartbeats 800000 in
/-- The weighted preparation of §4.2, stopping before the high-to-low
stars. Only orders, degrees and weights on the actual graph are inputs.
A solution of its remaining edge lists colors the original host. -/
theorem weighted_two_core_preparation {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D k : ℕ) (A : Finset S) (scale : 8 ≤ k) (cap : ∀ v, G.degree v ≤ D)
    (large : D+2 ≤ Fintype.card S) (order : Fintype.card S ≤ 2*D)
    (left : ∀ v, 2*(D-(shoreGraph G).degree v) ≤ D) (right : ∀ x, 2*(crossingAtOuter G x).card ≤ D)
    (base : D ≤ deficiency (shoreGraph G) D + boundaryParityTarget D (Fintype.card S))
    (edges : D/2 ≤ deficiency (shoreGraph G) D)
    (pmax : boundaryParityTarget D (Fintype.card S) ≤ deficiency (shoreGraph G) D)
    (budget : 100*deficiency (shoreGraph G) D ≤ (D/2)*D)
    (high : ∀ v ∈ A, D/k ≤ D-(shoreGraph G).degree v) (low : ∀ v ∉ A, D-(shoreGraph G).degree v ≤ D/k)
    (margin : 40*(2*(D+1)-Fintype.card S+Fintype.card X+A.card+(4+4*deficiency (shoreGraph G) D/D)+8) ≤ D/k)
    (w : S → ℝ) (b : ℝ) (bp : 0 ≤ b) (nonneg : ∀ v, 0 ≤ w v) (load : ∀ v, w v ≤ b) (zero : ∀ v∈A, w v=0) :
    let J := shoreGraph G
    let R := J.deleteEdges (insideCenters J A).edgeSet
    ∃ (P : S → Finset (Fin (D+1))) (vcol : R.Coloring (Fin (D+1))),
      (∀ v, vcol v ∉ P v) ∧ (∀ v, (P v).card=R.degree v) ∧
      (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)) ∧
      (∀ v ∉ A, D+1-(P v).card ≤ 1+(D-J.degree v)) ∧
      (∀ v, D+1-(P v).card ≤ 1+D/2+A.card) ∧
      (∀ i, (univ.filter (fun v => v∉A ∧ i∉P v)).card ≤ 2+(4+4*deficiency J D/D)) ∧
      (∀ i, ((D/2 : ℕ):ℝ)*(∑ v ∈ univ.filter (fun v => i∉P v),w v) ≤
        4*((D/2 : ℕ):ℝ)*b+2*(∑ v, ((D-J.degree v:ℕ):ℝ)*w v)) ∧
      (ListEdgeColoring R P → Nonempty (TotalColoring G (D+1))) := by
  classical
  let J := shoreGraph G
  let q := D+1
  let m := Fintype.card S - q
  let h := 4+4*deficiency J D/D
  have bounded (s : S) : (shoreGraph G).degree s ≤ D := by
    have := splitDegree G s
    have := cap (.inl s)
    omega
  obtain ⟨I,O,single,odd,par,compatible⟩ := physical_boundary_labels J D bounded (by omega) order
  have ratio : 8*(D/k) ≤ D := (Nat.mul_le_mul_right (D/k) scale).trans (Nat.mul_div_le D k)
  change 40*(2*q-Fintype.card S+Fintype.card X+A.card+h+8) ≤ D/k at margin
  have close : I.card = 2*q-Fintype.card S := by dsimp [q]; omega
  rw [← close] at margin
  have hnon := Nat.zero_le h
  have total : m + I.card = D+1 := by dsimp [m,q]; omega
  have tiny : 100*(A.card+(univ : Finset X).card+1) ≤ D := by
    rw [card_univ]
    omega
  have op : O.card ≤ D := by rw [odd,boundaryParityTarget]; split <;> omega
  obtain ⟨p,weighted⟩ := weighted_physical_boundary G D A univ O cap left right (by rwa [odd]) edges
    (by rwa [odd]) par op tiny budget w b bp nonneg load zero
  have inner (v : S) : D-J.degree v ≤ D/2 := by have hh := left v; change 2*(D-J.degree v) ≤ D at hh; omega
  have outer (x : X) : (crossingAtOuter G x).card ≤ D/2 := by have := right x; omega
  obtain ⟨c,ok,_,cls⟩ := p.color_small_exterior I m (D/2) (D/k) cap (by dsimp [m,q]; omega)
    single inner outer (fun v hv => (by omega : I.card+A.card ≤ D/k).trans (high v hv)) low
    (by change 2*h+2*A.card+Fintype.card X ≤ m; omega) (by omega)
    (by change (D/2+A.card+Fintype.card X)+2*(D/k)+(2*h+A.card+Fintype.card X)+I.card < D+1; omega)
  have parity (i) : ((univ.filter (fun v : S => c (.inl v)=i)).card + (requestClass p.boundary i).card)%2 =
      Fintype.card S%2 := by
    rw [cls]
    have h : (requestClass p.boundary i).card%2 = if i∈O then 1 else 0 := by
      by_cases ho : i∈O
      · rw [ite_eq_left ho]; exact (p.parity i).mpr ho
      · rw [ite_eq_right ho]; have := mt (p.parity i).mp ho; omega
    have compat := compatible i
    by_cases hI : i∈I <;> by_cases hO : i∈O <;> simp only [hI,hO,ite_true,ite_false] at h compat ⊢ <;> omega
  have classes (i) : (univ.filter (fun v : S => c (.inl v)=i)).card ≤ 2 := (cls i).trans_le (by split <;> decide)
  obtain ⟨P,vcol,okv,rows,cols,lowEq,missing,bad,glue⟩ := p.remove_high_pairs c ok cap parity classes
  refine ⟨P,vcol,fun v => (okv v).2,rows,cols,?_,fun v => (missing v).trans
    (Nat.add_le_add_right (Nat.add_le_add_left (inner v) 1) _),bad,?_,glue⟩
  · intro v hv
    rw [lowEq v hv]
    have used := (p.ban_inner v cap).2 hv
    have inc : boundaryIncidences coreBoundaryInner p.boundary v ⊆ p.ban (.inl v) := subset_union_left
    have size := card_le_card inc
    simp only [PhysicalBoundaryData.innerPalette,boundaryPalette,card_compl,Fintype.card_fin]
    rw [Subsingleton.elim (fun a b : Fin (D+1) => Classical.propDecidable (a=b)) (instDecidableEqFin (D+1))]
    have add := card_insert_le (c (.inl v)) (boundaryIncidences coreBoundaryInner p.boundary v)
    calc
      _ ≤ (insert (c (.inl v)) (boundaryIncidences coreBoundaryInner p.boundary v)).card :=
        (show ∀ n t : ℕ, n-(n-t) ≤ t by omega) (D+1) _
      _ ≤ (boundaryIncidences coreBoundaryInner p.boundary v).card+1 := add
      _ ≤ 1 + (D - (shoreGraph G).degree v) := by
        exact (Nat.add_le_add_right (size.trans used) 1).trans_eq (Nat.add_comm _ _)
  · intro i
    have vert := p.weighted_omission_bound c P lowEq w b bp nonneg load zero classes i
    have sum := weighted i
    have mul := mul_le_mul_of_nonneg_left vert (Nat.cast_nonneg (D/2) : (0:ℝ)≤(D/2:ℕ))
    linarith

end Conformability
