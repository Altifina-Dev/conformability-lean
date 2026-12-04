import Conformability.OddShoreEdgeLabels

namespace Conformability

open SimpleGraph Finset
open scoped Classical

variable {E L R T : Type*} [Fintype E] [Fintype L] [Fintype R] [Fintype T]

/-- At moderate size every even class has at most two edges. Among the
added edges only one can need an even label. If this happens, its ends
see every odd label, and its own label is unused on the boundary. -/
theorem moderate_odd_boundary_coloring (l : E → L) (r : E → R) (D : ℕ) (large : 20 ≤ D)
    (H : SimpleGraph T) (ends : T → Finset E) (k : ℕ) (O : Finset (Fin (D+1)))
    (overlap : ∀ i j, i ≠ j → ((ends i) ∩ (ends j)).card ≤ D/2)
    (degree : ∀ t, H.degree t ≤ k) (atMost : ∀ t, (ends t).card ≤ D)
    (room : Fintype.card E+D/2+2*k+4 ≤ 2*O.card) (_mid : 4*Fintype.card E ≤ 5*D)
    (lm : ∀ a, Fintype.card {b // l b=a} ≤ D/2) (rm : ∀ a, Fintype.card {b // r b=a} ≤ D/2)
    (edges : D/2 ≤ Fintype.card E) (bound : O.card ≤ Fintype.card E)
    (parity : O.card%2 = Fintype.card E%2) (base : D ≤ Fintype.card E+O.card) :
    ∃ (c : E → Fin (D+1)) (f : H.Coloring (Fin (D+1))), RequestMatching l r c ∧
      (∀ j, (requestClass c j).card%2=1 ↔ j∈O) ∧ (∀ j, (D/2)*(requestClass c j).card ≤ Fintype.card E+D/2) ∧
      (∀ j∉O, (requestClass c j).card ≤ 2) ∧ (O.card=D → ∀ j∉O, requestClass c j=∅) ∧
      (∀ t, f t∉(ends t).image c) ∧
      (∀ t, f t∉O → (∀ e, c e≠f t) ∧ O⊆(ends t).image c) ∧ ∀ t u, f t∉O → f u∉O → t=u := by
  classical
  have align := Subsingleton.elim (fun a b : Fin (D+1) => Classical.propDecidable (a=b)) (instDecidableEqFin (D+1))
  by_cases all : O=univ
  · subst O
    obtain ⟨c,proper,odd,sizes⟩ := prescribed_request_parity l r (D/2) (by omega)
      (univ : Finset (Fin (D+1))) lm rm edges bound parity (by omega)
      (by rw [Fintype.card_fin]; omega) (.inr (by rw [Fintype.card_fin]; omega))
    have impossible (t) (h : (univ : Finset (Fin (D+1))) ⊆ (ends t).image c) : False := by
      have hh := ((card_le_card h).trans card_image_le).trans (atMost t)
      simp at hh
    obtain ⟨f,no,_,_⟩ := color_shore_edges_mostly_odd H c ends univ 0
      (fun t h => (impossible t (by rwa [align] at h)).elim) (D/2) k overlap degree room
    rw [align] at no
    exact ⟨c,f,proper,odd,sizes,by simp,by simp,no,by simp,by simp⟩
  have strict := card_lt_card (ssubset_univ_iff.mpr all)
  rw [card_univ,Fintype.card_fin] at strict
  obtain ⟨j,hj⟩ := card_pos.mp (show 0<Oᶜ.card by rw [card_compl,Fintype.card_fin]; omega)
  obtain ⟨c,_,proper,odd,sizes,spare,_,_,_⟩ := reserve_boundary_colors (U := Empty) l r (D/2) (by omega) O {j}
    (disjoint_singleton_right.mpr (mem_compl.mp hj)) (by simp) lm rm edges bound parity (by omega)
    (by rw [card_singleton,Fintype.card_fin]; omega) (.inr (by rw [card_singleton,Fintype.card_fin]; omega))
  have empty (e) : c e ≠ j := fun eq => spare e (mem_singleton.mpr eq)
  have miss (t) : j∉(ends t).image c := fun hit => by
    obtain ⟨e,_,eq⟩ := mem_image.mp hit
    exact empty e eq
  obtain ⟨f,no,special,unique⟩ := color_shore_edges_mostly_odd H c ends O j (fun t _ => by rw [align]; exact miss t)
    (D/2) k overlap degree room
  rw [align] at no special
  refine ⟨c,f,proper,odd,sizes,?_,?_,no,fun t ht => ⟨?_,(special t ht).2⟩,unique⟩
  · intro i hi
    have ne := mt (odd i).mp hi
    by_contra! h
    have h4 : 4 ≤ (requestClass c i).card := by omega
    have upper := (Nat.mul_le_mul_left (D/2) h4).trans (sizes i)
    omega
  · intro eq i hi
    have one : Oᶜ.card ≤ 1 := by rw [card_compl,Fintype.card_fin,eq]; omega
    have same := card_le_one.mp one _ (mem_compl.mpr hi) _ hj
    subst i
    exact eq_empty_iff_forall_notMem.mpr (fun e he => empty e (mem_requestClass.mp he))
  · rw [(special t ht).1]
    exact empty

end Conformability
