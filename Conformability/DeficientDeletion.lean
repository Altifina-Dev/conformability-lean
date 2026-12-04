import Conformability.Statements

/-! Deleting the sole deficient vertex of a core in Lemma 5.2. -/

namespace Conformability

open Finset SimpleGraph
open scoped Classical

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

abbrev Away (x : V) := {v : V // v ≠ x}

abbrev awayGraph (x : V) := G.comap (Subtype.val : Away x → V)

omit G in
theorem card_after_deleting_vertex (x : V) (p : V → Prop) [DecidablePred p] :
    (univ.filter p).card = (univ.filter (fun v : Away x => p v.val)).card + (if p x then 1 else 0) := by
  classical
  let e : Away x ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  have sets : (univ.filter (fun v : Away x => p v.val)).map e = (univ.filter p).erase x := by
    ext z
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := mem_map.mp h
      exact mem_erase.mpr ⟨v.property,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩⟩
    · intro h
      obtain ⟨zx,hz⟩ := mem_erase.mp h
      exact mem_map.mpr ⟨⟨z,zx⟩,mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩,rfl⟩
  have h := congrArg Finset.card sets
  rw [card_map] at h
  by_cases hx : p x
  · rw [card_erase_of_mem (mem_filter.mpr ⟨mem_univ _,hx⟩)] at h
    have pos := card_pos.mpr (show (univ.filter p).Nonempty from ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)
    simp [hx]; omega
  · rw [erase_eq_of_notMem (by simpa using hx)] at h
    simp [hx,h]

private theorem filter_adj (x : V) : (univ.filter (G.Adj x)).card = G.degree x := by
  apply congrArg Finset.card
  ext y
  simp

theorem away_degree (x : V) (v : Away x) :
    G.degree v.val = (awayGraph G x).degree v + if G.Adj v.val x then 1 else 0 := by
  have count := card_after_deleting_vertex x (G.Adj v.val)
  rw [filter_adj] at count
  have equal : (univ.filter (fun w : Away x => G.Adj v.val w.val)).card =
      (awayGraph G x).degree v := filter_adj (awayGraph G x) v
  rwa [equal] at count

theorem away_deficiency_of_sole {D : ℕ} (x : V) (full : ∀ v, v ≠ x → G.degree v = D) :
    deficiency (awayGraph G x) D = G.degree x := by
  classical
  have row (v : Away x) : D - (awayGraph G x).degree v = if G.Adj x v.val then 1 else 0 := by
    have h := away_degree G x v
    rw [full _ v.property] at h
    by_cases adj : G.Adj v.val x
    · simp [adj,adj.symm] at h ⊢
      omega
    · simp [adj,show ¬ G.Adj x v.val from fun a => adj a.symm] at h ⊢
      omega
  unfold deficiency
  simp_rw [row]
  rw [← card_filter]
  have count := card_after_deleting_vertex x (G.Adj x)
  simp at count
  exact count.symm.trans (filter_adj G x)

theorem deficiency_of_sole {D : ℕ} (x : V) (full : ∀ v, v ≠ x → G.degree v = D) :
    deficiency G D = D - G.degree x := by
  classical
  exact sum_eq_single x (fun y _ yx => by simp [full y yx]) (by simp)

/-- Every induced subgraph left after deleting the sole deficient vertex has a vertex
of relative degree below the degree bound. A closed full-degree shore and its complement
would each contain a full vertex and its whole neighborhood. -/
theorem away_degenerate_of_sole {D : ℕ} (x : V) (full : ∀ v, v ≠ x → G.degree v = D)
    (positive : 0 < G.degree x) (order : Fintype.card V ≤ 2*D+1) :
    ∀ A : Finset (Away x), A.Nonempty → ∃ v ∈ A, (A.filter ((awayGraph G x).Adj v)).card < D := by
  classical
  intro A ne
  by_contra! h
  let inc : Away x ↪ V := ⟨Subtype.val,Subtype.val_injective⟩
  let B := A.map inc
  have noX : x ∉ B := by
    intro hit
    obtain ⟨v,_,eq⟩ := mem_map.mp hit
    exact v.property eq
  have closed : ∀ v ∈ B, ∀ w, G.Adj v w → w ∈ B := by
    rintro _ hv w adj
    obtain ⟨v,hvA,rfl⟩ := mem_map.mp hv
    let M := (A.filter ((awayGraph G x).Adj v)).map inc
    have sub : M ⊆ G.neighborFinset v.val := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_map.mp hz
      exact (G.mem_neighborFinset _ _).mpr (mem_filter.mp ht).2
    have bd : (G.neighborFinset v.val).card ≤ M.card := by
      rw [card_neighborFinset_eq_degree,full _ v.property]
      simpa [M] using h v hvA
    have eq := eq_of_subset_of_card_le sub bd
    have mw : w ∈ M := eq ▸ (G.mem_neighborFinset _ _).mpr adj
    obtain ⟨t,ht,eq⟩ := mem_map.mp mw
    exact mem_map.mpr ⟨t,(mem_filter.mp ht).1,eq⟩
  have large (T : Finset V) (v : V) (hv : v ∈ T) (dv : G.degree v = D)
      (stays : ∀ w, G.Adj v w → w ∈ T) : D+1 ≤ T.card := by
    have sub : insert v (G.neighborFinset v) ⊆ T := insert_subset hv
      (fun w hw => stays w ((G.mem_neighborFinset _ _).mp hw))
    have := card_le_card sub
    rwa [card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,dv] at this
  obtain ⟨v,hv⟩ := ne
  have vB : v.val ∈ B := mem_map.mpr ⟨v,hv,rfl⟩
  have first := large B v.val vB (full _ v.property) (closed _ vB)
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (G.neighborFinset x).card from positive)
  have xy := (G.mem_neighborFinset x y).mp hy
  have outside : y ∉ B := fun hy => noX (closed _ hy x xy.symm)
  have second := large Bᶜ y (mem_compl.mpr outside) (full _ xy.ne.symm) (by
    intro w yw
    exact mem_compl.mpr fun hw => outside (closed _ hw y yw.symm))
  rw [card_compl] at second
  have := card_le_univ B
  omega

end Conformability
