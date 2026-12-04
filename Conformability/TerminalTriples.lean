import Conformability.TerminalPacking

namespace Conformability
open SimpleGraph Finset
open scoped Classical

/-- Select simultaneous independent triples across three anticomplete sets,
then pairs across the first two, avoiding the prescribed vertices. -/
theorem independent_triples_and_pairs {V : Type*} [Fintype V] (G : SimpleGraph V)
    (A B C F : Finset V) (q d : ℕ)
    (ab : Disjoint A B) (ac : Disjoint A C) (bc : Disjoint B C)
    (abEdge : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b)
    (acEdge : ∀ a ∈ A, ∀ z ∈ C, ¬ G.Adj a z)
    (bcEdge : ∀ b ∈ B, ∀ z ∈ C, ¬ G.Adj b z)
    (left : q+d+F.card ≤ A.card) (right : q+d+F.card ≤ B.card) (third : q+F.card ≤ C.card) :
    ∃ P : (Fin q ⊕ Fin d) → Finset V,
      (∀ j k, j≠k → Disjoint (P j) (P k)) ∧
      (∀ j, ∀ x ∈ P j, ∀ y ∈ P j, ¬G.Adj x y) ∧
      (∀ j, P j ⊆ (A ∪ B ∪ C) \ F) ∧
      (∀ j, (P (Sum.inl j)).card=3) ∧ ∀ j, (P (Sum.inr j)).card=2 := by
  classical
  let J := Fin q ⊕ Fin d
  have pick (T : Finset V) (m : ℕ) (h : m+F.card ≤ T.card) : m ≤ (T \ F).card := by
    have := card_le_card_sdiff_add_card (s := T) (t := F)
    omega
  have hA : Fintype.card J ≤ Fintype.card (A \ F : Finset V) := by
    simpa only [J,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] using pick A (q+d) left
  have hB : Fintype.card J ≤ Fintype.card (B \ F : Finset V) := by
    simpa only [J,Fintype.card_sum,Fintype.card_coe,Fintype.card_fin] using pick B (q+d) right
  have hC : Fintype.card (Fin q) ≤ Fintype.card (C \ F : Finset V) := by
    simpa only [Fintype.card_fin,Fintype.card_coe] using pick C q third
  obtain ⟨ea⟩ := Function.Embedding.nonempty_of_card_le hA
  obtain ⟨eb⟩ := Function.Embedding.nonempty_of_card_le hB
  obtain ⟨ec⟩ := Function.Embedding.nonempty_of_card_le hC
  let a (j : J) : V := (ea j).val
  let b (j : J) : V := (eb j).val
  let z (j : Fin q) : V := (ec j).val
  have ha (j : J) : a j ∈ A ∧ a j ∉ F := mem_sdiff.mp (ea j).property
  have hb (j : J) : b j ∈ B ∧ b j ∉ F := mem_sdiff.mp (eb j).property
  have hz (j : Fin q) : z j ∈ C ∧ z j ∉ F := mem_sdiff.mp (ec j).property
  have aB (i j : J) : a i ≠ b j := fun e => Finset.disjoint_left.mp ab (ha i).1 (e ▸ (hb j).1)
  have aZ (i : J) (j : Fin q) : a i ≠ z j := fun e => Finset.disjoint_left.mp ac (ha i).1 (e ▸ (hz j).1)
  have bZ (i : J) (j : Fin q) : b i ≠ z j := fun e => Finset.disjoint_left.mp bc (hb i).1 (e ▸ (hz j).1)
  have na (j : J) := abEdge (a j) (ha j).1 (b j) (hb j).1
  have nz (j : Fin q) := acEdge (a (.inl j)) (ha _).1 (z j) (hz j).1
  have nb (j : Fin q) := bcEdge (b (.inl j)) (hb _).1 (z j) (hz j).1
  let P (j : J) : Finset V := match j with
    | .inl k => {a (.inl k),b (.inl k),z k}
    | .inr k => {a (.inr k),b (.inr k)}
  have mem (j : J) (v : V) : v ∈ P j ↔ v=a j ∨ v=b j ∨ ∃ k, j=Sum.inl k ∧ v=z k := by
    cases j <;> simp [P]
    grind
  have aInj : Function.Injective a := fun _ _ e => ea.injective (Subtype.ext e)
  have bInj : Function.Injective b := fun _ _ e => eb.injective (Subtype.ext e)
  have zInj : Function.Injective z := fun _ _ e => ec.injective (Subtype.ext e)
  refine ⟨P,?_,?_,?_,?_,?_⟩
  · intro j k jk
    apply Finset.disjoint_left.mpr
    intro v vj vk
    rcases (mem j v).mp vj with e|e|⟨t,tj,e⟩ <;>
      rcases (mem k v).mp vk with f|f|⟨u,uk,f⟩ <;>
      first | exact jk (aInj (e.symm.trans f)) | exact jk (bInj (e.symm.trans f)) |
        exact aB _ _ (e.symm.trans f) | exact aB _ _ (f.symm.trans e) |
        exact aZ _ _ (e.symm.trans f) | exact aZ _ _ (f.symm.trans e) |
        exact bZ _ _ (e.symm.trans f) | exact bZ _ _ (f.symm.trans e) |
        exact jk (tj.trans ((congrArg Sum.inl (zInj (e.symm.trans f))).trans uk.symm))
  · intro j x hx y hy edge
    rcases j with j|j
    · simp only [P,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl <;>
        first | exact edge.ne rfl | exact na _ edge | exact na _ edge.symm |
          exact nz _ edge | exact nz _ edge.symm | exact nb _ edge | exact nb _ edge.symm
    · simp only [P,mem_insert,mem_singleton] at hx hy
      rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
        first | exact edge.ne rfl | exact na _ edge | exact na _ edge.symm
  · intro j v hv
    rcases (mem j v).mp hv with rfl|rfl|⟨k,_,rfl⟩
    · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_left _ (ha j).1),(ha j).2⟩
    · exact mem_sdiff.mpr ⟨mem_union_left _ (mem_union_right _ (hb j).1),(hb j).2⟩
    · exact mem_sdiff.mpr ⟨mem_union_right _ (hz k).1,(hz k).2⟩
  · intro j
    simp [P,aB,aZ,bZ]
  · intro j
    simp [P,aB]

end Conformability
