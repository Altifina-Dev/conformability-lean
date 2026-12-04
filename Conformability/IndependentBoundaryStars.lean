import Conformability.ResidualStarPalettes

namespace Conformability

open SimpleGraph Finset ListEdgeColoring
open scoped Classical
open private previous_color_at_leaves from Conformability.MultiStarColoring

variable {V C : Type*} [Fintype V] [Fintype C]

omit [Fintype C] in
/-- At the leaves of a new star the only extra omissions come from
the stars already colored, one per old center and per label. -/
theorem boundary_leaf_omissions {K : SimpleGraph V} {P : V → Finset C} (p : ListEdgeColoring K P)
    (Z N : Finset V) (out : ∀ v ∈ N, v ∉ Z) (nbr : ∀ v ∈ N, K.neighborFinset v ⊆ Z)
    (c : C) : (univ.filter (fun v : N => c ∉ p.free v.val)).card ≤
      (univ.filter (fun v : V => v ∉ Z ∧ c ∉ P v)).card + Z.card := by
  classical
  let A := univ.filter (fun v : N => c ∉ P v.val)
  let B := univ.filter (fun v : N => c ∈ p.used v.val)
  have incl : (univ.filter (fun v : N => c ∉ p.free v.val)) ⊆ A ∪ B := by
    intro v hv
    by_cases h : c ∈ P v.val
    · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ _,?_⟩)
      by_contra unused
      exact (mem_filter.mp hv).2 (mem_sdiff.mpr ⟨h,unused⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,h⟩)
  have original : A.card ≤ (univ.filter (fun v : V => v ∉ Z ∧ c ∉ P v)).card := by
    apply card_le_card_of_injOn Subtype.val
    · intro v hv; exact mem_filter.mpr ⟨mem_univ _,out v.val v.property,(mem_filter.mp hv).2⟩
    · exact Subtype.val_injective.injOn
  exact (card_le_card incl).trans ((card_union_le A B).trans
    (Nat.add_le_add original (previous_color_at_leaves p Z N nbr c)))

/-- The final star step in the common boundary preparation. The graph
contains the remaining edges on one shore after edges between high vertices
have been colored. The palettes at those vertices are large enough for
Hall, and only the original omissions at low vertices enter the counts. -/
theorem independent_boundary_stars [Nonempty C] (G : SimpleGraph V) (P : V → Finset C)
    (Z : Finset V) (a b : ℕ) (indep : ∀ v ∈ Z, ∀ w ∈ Z, ¬G.Adj v w)
    (size : ∀ v ∈ Z, G.degree v ≤ (P v).card)
    (center : ∀ v ∈ Z, a+b+2*Z.card < (P v).card)
    (rowMiss : ∀ v ∉ Z, Fintype.card C-(P v).card ≤ a)
    (colMiss : ∀ c, (univ.filter (fun v => v ∉ Z ∧ c ∉ P v)).card ≤ b) :
    Nonempty (ListEdgeColoring (touchingCenters G Z) P) := by
  classical
  have build (A : Finset V) (az : A ⊆ Z) : Nonempty (ListEdgeColoring (touchingCenters G A) P) := by
    induction A using Finset.induction_on with
    | empty =>
      exact ⟨⟨fun _ _ => Classical.arbitrary C,fun _ _ => rfl,
        fun _ _ _ a => (by simpa using a.2 : False).elim,fun _ _ a => (by simpa using a.2 : False).elim⟩⟩
    | @insert v A va ih =>
      have vz := az (mem_insert_self v A)
      have az' : A ⊆ Z := fun _ h => az (mem_insert_of_mem h)
      obtain ⟨p⟩ := ih az'
      let K := touchingCenters G A
      let N := G.neighborFinset v
      have out (w) (h : w ∈ N) : w ∉ Z := fun hz => indep v vz w hz ((G.mem_neighborFinset _ _).mp h)
      have no (w) (h : w ∈ N) : ¬K.Adj v w := fun bad => (out w h) (az' (bad.2.resolve_left va))
      have nbr (w) (hw : w ∈ N) : K.neighborFinset w ⊆ Z := by
        intro u hu
        have edge := (K.mem_neighborFinset _ _).mp hu
        exact az' (edge.2.resolve_left (fun h => out w hw (az' h)))
      have empty : p.used v = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro c hc
        obtain ⟨w,hw,_⟩ := mem_image.mp hc
        have edge := (K.mem_neighborFinset _ _).mp hw
        exact no w ((G.mem_neighborFinset _ _).mpr edge.1) edge
      let B := P v
      let row (w : N) := restrictedRows B (p.free w.val)
      obtain ⟨f,ok⟩ := hall_of_bounded_omissions row (a+Z.card) (b+Z.card)
        (by simpa only [Fintype.card_coe,card_neighborFinset_eq_degree,N,B] using size v vz)
        (by
          intro w
          rw [Fintype.card_coe]
          apply (restricted_rows_missing B (p.free w.val)).trans
          rw [p.free_card]
          have deg : K.degree w.val ≤ Z.card := card_le_card (nbr _ w.property)
          have orig := rowMiss _ (out _ w.property)
          change Fintype.card C - ((P w.val).card-K.degree w.val) ≤ _
          omega)
        (by
          intro c
          have eq : univ.filter (fun w : N => c ∉ row w) = univ.filter (fun w : N => c.val ∉ p.free w.val) := by
            ext; simp [row,restrictedRows]
          rw [eq]
          exact (boundary_leaf_omissions p Z N out nbr _).trans (Nat.add_le_add_right (colMiss _) _))
        (by rw [Fintype.card_coe]; have := center v vz; change _ < (P v).card; omega)
      let label := f.trans (⟨Subtype.val,Subtype.val_injective⟩ : B ↪ C)
      obtain ⟨p',_,_⟩ := p.extend_star v N no label
        (fun w => by rw [free,empty,sdiff_empty]; exact (f w).property)
        (fun w => (mem_filter.mp (ok w)).2)
      have eqG : K ⊔ starOn v N = touchingCenters G (insert v A) := by
        ext x y
        change ((G.Adj x y ∧ (x ∈ A ∨ y ∈ A)) ∨
          (x ≠ y ∧ ((x=v ∧ y∈N) ∨ (y=v ∧ x∈N)))) ↔ _
        simp only [N,mem_neighborFinset,touchingCenters,mem_insert]
        constructor
        · rintro (old | ⟨_,⟨rfl,e⟩ | ⟨rfl,e⟩⟩)
          · exact ⟨old.1,old.2.imp Or.inr Or.inr⟩
          · exact ⟨e,.inl (.inl rfl)⟩
          · exact ⟨e.symm,.inr (.inl rfl)⟩
        · rintro ⟨e,(⟨rfl⟩ | a) | (⟨rfl⟩ | a)⟩
          · exact .inr ⟨e.ne,.inl ⟨rfl,e⟩⟩
          · exact .inl ⟨e,.inl a⟩
          · exact .inr ⟨e.ne,.inr ⟨rfl,e.symm⟩⟩
          · exact .inl ⟨e,.inr a⟩
      exact eqG ▸ ⟨p'⟩
  exact build Z (fun _ h => h)

end Conformability
