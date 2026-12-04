import Conformability.TerminalShoreAllocation

namespace Conformability
open SimpleGraph Finset
open scoped Classical

/-- Extend every marked nonedge to a triple and allocate the crossing pairs.
Among protected vertices, only marked vertices occur in the returned blocks,
and any such vertex belongs to a triple. -/
theorem extend_marked_nonedges {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A B F : Finset V) (dis : Disjoint A B) (anti : ∀ a ∈ A, ∀ b ∈ B, ¬G.Adj a b)
    (p d : ℕ) (e : Fin p × Bool ↪ V) (side : Fin p → Bool)
    (same : ∀ j b, e (j,b) ∈ cond (side j) B A)
    (non : ∀ j, ¬G.Adj (e (j,false)) (e (j,true)))
    (left : p+(univ.filter (fun j => side j=false)).card+d+F.card≤A.card)
    (right : p+(univ.filter (fun j => side j=true)).card+d+F.card≤B.card) :
    ∃ P : (Fin p ⊕ Fin d) → Finset V,
      (∀ j k, j≠k → Disjoint (P j) (P k)) ∧
      (∀ j, ∀ x ∈ P j, ∀ y ∈ P j, ¬G.Adj x y) ∧ (∀ j, P j ⊆ A ∪ B) ∧
      (∀ j, (P (Sum.inl j)).card=3) ∧ (∀ j, (P (Sum.inr j)).card=2) ∧
      (∀ j, Disjoint F (P (Sum.inr j))) ∧
      ∀ v ∈ F, v ∉ univ.map e → ∀ j, v ∉ P j := by
  classical
  obtain ⟨z,fills,cross,safe⟩ := fill_marked_pairs A B F dis p d e side same left right
  let J := Fin p ⊕ Fin d
  let P (j : J) : Finset V := match j with
    | .inl t => {e (t,false),e (t,true),z (.inl t)}
    | .inr t => {z (.inr (t,false)),z (.inr (t,true))}
  have ends (i : Fin p) (b : Bool) : e (i,b) ∈ univ.map e := mem_map.mpr ⟨_,mem_univ _,rfl⟩
  have ez (i : Fin p) (b : Bool) (u : Fin p ⊕ (Fin d × Bool)) : e (i,b) ≠ z u :=
    fun ident => (safe u).1 (ident ▸ ends i b)
  have old (j : Fin p) : e (j,false) ≠ e (j,true) :=
    fun ident => Bool.false_ne_true (congrArg Prod.snd (e.injective ident))
  have new' (j : Fin d) : z (.inr (j,false)) ≠ z (.inr (j,true)) :=
    fun ident => Bool.false_ne_true (congrArg Prod.snd (Sum.inr.inj (z.injective ident)))
  let owner (u : Fin p ⊕ (Fin d × Bool)) : J := Sum.elim Sum.inl (fun t => Sum.inr t.1) u
  have entries (j : J) (v : V) (hv : v ∈ P j) :
      (∃ i b, j=Sum.inl i ∧ v=e (i,b)) ∨ ∃ u, j=owner u ∧ v=z u := by
    rcases j with j|j
    · simp only [P,mem_insert,mem_singleton] at hv
      rcases hv with a|b|w
      · exact Or.inl ⟨j,false,rfl,a⟩
      · exact Or.inl ⟨j,true,rfl,b⟩
      · exact Or.inr ⟨.inl j,rfl,w⟩
    · simp only [P,mem_insert,mem_singleton] at hv
      rcases hv with a|b
      · exact Or.inr ⟨.inr (j,false),rfl,a⟩
      · exact Or.inr ⟨.inr (j,true),rfl,b⟩
  have none (i : Fin p) (b : Bool) : ¬G.Adj (e (i,b)) (z (.inl i)) := by
    have h := same i b
    have t := fills i
    cases ex : side i <;> simp only [ex,Bool.cond_false,Bool.cond_true] at h t
    · exact anti _ h _ t
    · exact fun edge => anti _ t _ h edge.symm
  have inU (v : V) (t : Bool) (hv : v ∈ cond t B A) : v ∈ A ∪ B := by
    cases t
    · exact mem_union_left _ hv
    · exact mem_union_right _ hv
  refine ⟨P,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j k jk
    apply Finset.disjoint_left.mpr
    intro v vj vk
    rcases entries j v vj with ⟨i,b,jl,a⟩|⟨u,ju,a⟩ <;>
      rcases entries k v vk with ⟨i',b',kl,bx⟩|⟨u',ku,bx⟩
    · exact jk (jl.trans ((congrArg Sum.inl (congrArg Prod.fst (e.injective (a.symm.trans bx)))).trans kl.symm))
    · exact ez i b u' (a.symm.trans bx)
    · exact ez i' b' u (bx.symm.trans a)
    · exact jk (ju.trans ((congrArg owner (z.injective (a.symm.trans bx))).trans ku.symm))
  · intro j x hx y hy edge
    rcases j with j|j
    · simp only [P,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
        first | exact edge.ne rfl | exact non _ edge | exact non _ edge.symm |
          exact none _ _ edge | exact none _ _ edge.symm
    · simp only [P,mem_insert,mem_singleton] at hx hy
      have n := anti _ (cross j false) _ (cross j true)
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
        first | exact edge.ne rfl | exact n edge | exact n edge.symm
  · intro j v hv
    rcases entries j v hv with ⟨i,b,_,rfl⟩|⟨u,_,rfl⟩
    · exact inU _ _ (same i b)
    · rcases u with i|⟨i,b⟩
      · cases h : side i <;> simpa [h] using
          inU _ (!(side i)) (by cases hh : side i <;> simpa [hh] using fills i)
      · exact inU _ b (cross i b)
  · intro j;simp [P,old,ez]
  · intro j;simp [P,new']
  · intro j
    apply Finset.disjoint_left.mpr
    intro v vf vp
    rcases (show v=z (.inr (j,false)) ∨ v=z (.inr (j,true)) by simpa [P] using vp) with rfl|rfl
    all_goals exact (safe _).2 vf
  · intro v vf vn j vj
    rcases entries j v vj with ⟨i,b,_,rfl⟩|⟨u,_,rfl⟩
    · exact vn (ends i b)
    · exact (safe u).2 vf
end Conformability
