import Conformability.PhysicalBoundaryData
import Conformability.ReserveBoundaryColors
import LeanPool.Vizing.Main

/-! The boundary coloring with reserved even labels in Corollary 3.11(2). -/

namespace Conformability

open SimpleGraph Finset
open scoped Classical

private theorem size_instance {X : Type*} {f g : Fintype X} : @Fintype.card X f = @Fintype.card X g := by
  cases Subsingleton.elim f g
  rfl

private theorem bounded_request_classes {D e p w : ℕ} (big : 2 ≤ D) (dp : 2 ≤ e+p)
    (h : min (D/2) ((e+p)/2)*w ≤ e+min (D/2) ((e+p)/2)) : w ≤ 4+(4*e)/D := by
  let s := min (D/2) ((e+p)/2)
  have sPos : 0 < s := by dsimp [s]; omega
  change s*w ≤ e+s at h
  by_cases small : (e+p)/2 ≤ D/2
  · have eq : s=(e+p)/2 := min_eq_right small
    have bound : e ≤ 2*s+1 := by omega
    have slim : s*w ≤ s*4 := by omega
    have out := Nat.le_of_mul_le_mul_left slim sPos
    exact out.trans (Nat.le_add_right 4 _)
  · have eq : s=D/2 := min_eq_left (le_of_not_ge small)
    have d : D ≤ 3*s := by omega
    by_cases four : w ≤ 4
    · exact four.trans (Nat.le_add_right 4 _)
    · have h' : (w-4)*D ≤ 4*e := by
        have a := Nat.mul_le_mul_right w d
        have b := Nat.mul_sub_left_distrib D w 4
        nlinarith [Nat.sub_add_cancel (by omega : 4 ≤ w),Nat.mul_le_mul_left 3 h]
      have result := (Nat.le_div_iff_mul_le (by omega : 0 < D)).mpr h'
      omega

private theorem reserved_inside {V C : Type*} [Fintype V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (A : Finset V) (R : Finset C) (room : A.card < R.card) :
    ∃ c : (insideCenters H A).lineGraph.Coloring C, ∀ e, c e ∈ R := by
  classical
  let K := insideCenters H A
  have maxD := K.maxDegree_le_of_forall_degree_le A.card (fun x =>
    card_le_card (fun y hy => ((K.mem_neighborFinset x y).mp hy).2.2))
  obtain ⟨f⟩ := LeanPool.Vizing.lineGraph_colorable K
  let cast : Fin (K.maxDegree+1) ↪ Fin (Fintype.card ↥R) := Fin.castLEEmb (by rw [Fintype.card_coe]; omega)
  let cols := cast.trans (Fintype.equivFin R).symm.toEmbedding
  let c : K.lineGraph.Coloring C := ⟨fun e => (cols (f e)).val,fun {_ _} h eq => f.valid h (cols.injective (Subtype.ext eq))⟩
  exact ⟨c,fun e => (cols (f e)).property⟩

/-- In the large-exterior case there are linearly many even labels to
reserve. The output colors every real crossing edge, every private edge
and both of the internal high–high graphs. -/
theorem physical_reserved_boundary {S X : Type*} [Fintype S] [Fintype X] (G : SimpleGraph (S ⊕ X))
    [DecidableRel G.Adj] (D : ℕ) (A : Finset S) (B : Finset X) (O : Finset (Fin (D+1)))
    (cap : ∀ v, G.degree v ≤ D) (big : 2 ≤ D) (enough : 2 ≤ deficiency (shoreGraph G) D + O.card)
    (left : ∀ s, 2*(D-(shoreGraph G).degree s) ≤ min D (deficiency (shoreGraph G) D+O.card))
    (right : ∀ x, 2*(crossingAtOuter G x).card ≤ min D (deficiency (shoreGraph G) D+O.card))
    (pmax : O.card ≤ deficiency (shoreGraph G) D) (parity : O.card%2 = deficiency (shoreGraph G) D%2)
    (tiny : 4*(A.card+B.card+1) ≤ D+1) (evenRoom : O.card+2*(A.card+B.card+1) ≤ D+1) :
    Nonempty (PhysicalBoundaryData G D A B O (4+4*deficiency (shoreGraph G) D/D)) := by
  classical
  let E := CoreBoundaryEdge G D
  let e := deficiency (shoreGraph G) D
  let s := min (D/2) ((e+O.card)/2)
  let z := A.card+B.card+1
  obtain ⟨total,out,leaf⟩ := core_boundary_sizes G D cap
  have count : Fintype.card E=e := total
  have ep : 2 ≤ e+O.card := enough
  have pos : 0<s := by dsimp [s]; omega
  have reserve : z ≤ Oᶜ.card := by rw [card_compl,Fintype.card_fin]; dsimp [z]; omega
  obtain ⟨R,sub,size⟩ := exists_subset_card_eq reserve
  have dis : Disjoint O R := disjoint_left.mpr (fun x hx hr => (mem_compl.mp (sub hr)) hx)
  have upper {a : ℕ} (bd : 2*a ≤ min D (e+O.card)) : a ≤ s := by dsimp [s]; omega
  obtain ⟨f,_,matchQ,odd,small,safe,_⟩ := reserve_boundary_colors (U := PEmpty.{1}) (coreBoundaryInner (G := G) (D := D))
    coreBoundaryRight s pos O R dis (by rw [Fintype.card_pempty,size]; dsimp [z]; omega) (by
      intro a
      rw [Fintype.card_subtype,coreBoundary_fiber_card G cap]
      exact upper (left a)) (by
      rintro (x|p)
      · exact size_instance.trans_le ((out x).trans_le (upper (right x)))
      · exact size_instance.trans_le ((leaf p).trans_le pos))
    (by dsimp [s]; rw [count]; change O.card ≤ e at pmax; omega)
    (pmax.trans total.ge) (parity.trans (congrArg (·%2) total.symm)) (by rw [count]; dsimp [s]; omega)
    (by rw [Fintype.card_fin,size]; dsimp [s,z]; omega)
    (.inl (by rw [Fintype.card_fin,size]; dsimp [s,z]; omega))
  obtain ⟨inside,hin⟩ := reserved_inside (shoreGraph G) A R (by rw [size]; dsimp [z]; omega)
  obtain ⟨outside,hout⟩ := reserved_inside (exteriorGraph G) B R (by rw [size]; dsimp [z]; omega)
  refine ⟨⟨f,matchQ,odd,fun i => bounded_request_classes big enough ((small i).trans (Nat.add_le_add_right total.le _)),
    inside,outside,fun a b _ eq => safe b (eq ▸ hin a),fun a b _ _ _ eq => safe b (eq ▸ hout a)⟩⟩

end Conformability
