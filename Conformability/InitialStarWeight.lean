import Conformability.PhysicalUpperTransfer

/-! Initial and transferred original-end weights on the individual stars. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical
open private free_weights from Conformability.PhysicalCenterRows

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- At the center of the initial assignment, internal and private positive-weight
edges belong to the first family exactly on its own first shore. Its dummy edge
belongs to the opposite family, and all crossing edges have weight zero. -/
theorem base_star (A U : Finset V) (D : ℕ) (x : V) (hx : x ∈ U) :
    let T := free (graph G A U D) (exceptional G U D) (.inl x)
    upperBase G A U D ∩ T =
      if x ∈ A then privateRow G A U D x ∪ internalRow G A U D x else {zEdge G D x} := by
  intro T
  have dum := dummy_free G A U D x hx
  have image (e) (inc : x ∈ U) (hf : e ∈ T) :
      e ∈ (U \ A).image (zEdge G D) ↔ x ∉ A ∧ e=zEdge G D x := by
    constructor
    · intro he
      obtain ⟨y,hy,rfl⟩ := mem_image.mp he
      have atX := ((graph G A U D).mem_incidenceFinset.mp (mem_sdiff.mp hf).1).2
      have eq : x=y := by simpa [zEdge,Sym2.mem_iff] using atX
      subst y
      exact ⟨(mem_sdiff.mp hy).2,rfl⟩
    · rintro ⟨out,rfl⟩
      exact mem_image.mpr ⟨x,mem_sdiff.mpr ⟨inc,out⟩,rfl⟩
  ext e
  by_cases free : e ∈ T
  · have inz := image e hx free
    have old : e ∈ ownEdges G A D ↔ 0 < signedEdge (sign G A ∅ D) e ∧ e ≠ zEdge G D x := by
      obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp ((graph G A U D).mem_incidenceFinset.mp (mem_sdiff.mp free).1).2
      have adj := ((graph G A U D).mem_incidenceFinset.mp (mem_sdiff.mp free).1).1
      rw [ownEdges,mem_filter,mem_edgeFinset]
      rcases y with v|z|p
      · change keep G A U x v at adj
        change ((keep G A ∅ x v ∧ _) ↔ _)
        by_cases a : x ∈ A <;> by_cases b : v ∈ A <;>
          simp [keep,signedEdge,sign,zEdge,a,b,adj.1]
      · cases z
        change (x ∈ (∅ : Finset V) ∧ _) ↔ _ ∧ _
        simp [zEdge]
      · change (p.1=x ∧ _) ↔ _
        change p.1=x at adj
        simp [adj,zEdge]
    by_cases inA : x ∈ A
    · have eq : centerWeight G A D x e = signedEdge (sign G A ∅ D) e := by simp [centerWeight,ownSign,inA]
      have range := free_weights G A U D x e free
      rw [ite_eq_left inA,mem_inter,upperBase,mem_union,old,inz,mem_union]
      simp only [inA,not_true_eq_false,false_and,or_false,free,and_true]
      simp only [privateRow,internalRow,mem_filter,mem_erase]
      change _ ↔ ((e ≠ zEdge G D x ∧ e ∈ T) ∧ centerWeight G A D x e = 1) ∨
        (e ∈ T ∧ centerWeight G A D x e = 2)
      simp only [free,and_true,true_and]
      by_cases ez : e = zEdge G D x
      · subst e
        simp [dum.2]
      · simp [ez]
        omega
    · have range := free_weights G A U D x e free
      have eq : centerWeight G A D x e = -signedEdge (sign G A ∅ D) e := by simp [centerWeight,ownSign,inA]
      rw [ite_eq_right inA,mem_inter,upperBase,mem_union,old,inz,mem_singleton]
      simp only [inA,not_false_eq_true,true_and,free,and_true]
      have no : ¬0 < signedEdge (sign G A ∅ D) e := by omega
      simp [no]
  · have p : e ∉ privateRow G A U D x := fun h => free (mem_erase.mp (mem_filter.mp h).1).2
    have m : e ∉ internalRow G A U D x := fun h => free (mem_filter.mp h).1
    have zz : e ≠ zEdge G D x := fun h => free (h ▸ dum.1)
    by_cases h : x ∈ A <;> simp [h,free,p,m,zz]

end Conformability.BipartiteAuxiliary
