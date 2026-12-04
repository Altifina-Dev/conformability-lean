import Conformability.CompletionStatements

/-! Relabeling finite subgraphs and the regular-component hypothesis of Theorem 2.6. -/

open SimpleGraph Finset
open scoped Classical

namespace Conformability

theorem conformable_of_iso {V W : Type*} [Fintype V] [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj] [DecidableRel H.Adj]
    (e : G ≃g H) {D : ℕ} (h : Conformable H D) : Conformable G D := by
  obtain ⟨c, hc⟩ := h
  let l := c.comap e.toHom
  have size (i : Fin (D+1)) : colorClassSize (fun v => l v) i = colorClassSize (fun w => c w) i := by
    unfold colorClassSize
    apply card_bij' (fun v _ => e v) (fun w _ => e.symm w)
    · simp [l]
    · simp [l]
    · simp
    · simp
  have parity : oppositeParityCount (fun v => l v) = oppositeParityCount (fun w => c w) := by
    unfold oppositeParityCount
    simp_rw [size, Fintype.card_congr e.toEquiv]
  have hd : deficiency G D = deficiency H D := by
    unfold deficiency
    exact Fintype.sum_equiv e.toEquiv _ _ fun v => by rw [← e.degree_eq v]; rfl
  exact ⟨l, parity.trans_le (hc.trans_eq hd.symm)⟩

/-- Every finite copy of maximum degree D is eligible, regardless of its vertex type. -/
theorem Admissible.conformable_of_occurs {V W : Type*} [Fintype W]
    {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel H.Adj] {D : ℕ}
    (a : Admissible G D) (copy : Occurs H G) (degree : H.maxDegree = D) : Conformable H D := by
  let e := Fintype.equivFin W
  let J := H.comap e.symm
  let h : H ≃g J := ⟨e, by simp [J]⟩
  have jcopy : Occurs J G := by
    obtain ⟨f, hf⟩ := copy
    exact ⟨e.symm.toEmbedding.trans f, fun {_ _} a => hf a⟩
  exact conformable_of_iso h (a.1 _ J jcopy (h.maxDegree_eq.symm.trans degree))

theorem Admissible.conformable_regular_component {V : Type*} [Fintype V]
    {G : SimpleGraph V} {D : ℕ} (a : Admissible G D) (C : G.ConnectedComponent)
    (h : C.toSimpleGraph.IsRegularOfDegree D) : Conformable C.toSimpleGraph D := by
  let _ : Nonempty C := C.connected_toSimpleGraph.nonempty
  exact a.conformable_of_occurs
    ⟨Function.Embedding.subtype (fun v => v ∈ C.supp), fun {_ _} h => h⟩ h.maxDegree_eq

end Conformability
