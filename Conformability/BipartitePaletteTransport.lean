import Conformability.BipartitePaletteLabels
import Conformability.Transport

/-! The bipartite palette theorem on the subtype of ordinary vertices of a cut. -/

namespace Conformability

open Finset SimpleGraph Overfull
open scoped Classical

/-- Both the vertex and color types may be arbitrary finite types in the
bipartite branch of the prescribed-palette theorem. -/
theorem bipartite_palette_on_finite_types (b : ℝ) (hb : 0 < b) (ℓ : ℕ) (odd : Odd ℓ) (len : 3 ≤ ℓ) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ {V C : Type} [Fintype V] [DecidableEq V] [Fintype C] [DecidableEq C]
      (H : SimpleGraph V) [DecidableRel H.Adj] (A B : Finset V) (P : V → Finset C),
      Disjoint A B → A ∪ B = univ →
      (∀ u v, H.Adj u v → (u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) →
      0 < Fintype.card C → N ≤ max A.card B.card → (∀ v, (P v).card = H.degree v) →
      (∀ v, (Fintype.card C - (P v).card : ℕ) ≤ η*(max A.card B.card : ℕ)) →
      (∀ i, (A.filter fun v => i ∈ P v).card = (B.filter fun v => i ∈ P v).card ∧
        (A.card-(A.filter fun v => i ∈ P v).card : ℕ) ≤ η*(max A.card B.card : ℕ) ∧
        (B.card-(B.filter fun v => i ∈ P v).card : ℕ) ≤ η*(max A.card B.card : ℕ)) →
      (∀ u ∈ A, ∀ v ∈ B, b*((max A.card B.card : ℕ):ℝ)^(ℓ-1) ≤ ((H.finsetWalkLength ℓ u v).card:ℝ)) →
      ∃ f : H.lineGraph.Coloring C, Realizes H (fun v => (P v : Set C)) f := by
  obtain ⟨η,hη,N,finish⟩ := bipartite_palette_on_labels b hb ℓ odd len
  refine ⟨η,hη,N,?_⟩
  intro V C _ _ _ _ H _ A B P dis cover cross pos large rows rowMiss cols walks
  let e := Fintype.equivFin V
  let K := H.comap e.symm
  let f : H ≃g K := ⟨e,by simp [K]⟩
  let T (S : Finset V) := S.map e.toEmbedding
  let Q (z) := P (e.symm z)
  have mem (S : Finset V) (x : V) : e x ∈ T S ↔ x ∈ S := by simp [T]
  have count (S : Finset V) (i : C) :
      ((T S).filter (fun z => i ∈ Q z)).card = (S.filter (fun x => i ∈ P x)).card := by
    have eq : (T S).filter (fun z => i ∈ Q z) = T (S.filter (fun x => i ∈ P x)) := by
      ext z
      obtain ⟨x,rfl⟩ := e.surjective z
      simp [T,Q]
    rw [eq,card_map]
  have size (S : Finset V) : (T S).card=S.card := card_map _
  have both : max (T A).card (T B).card = max A.card B.card := by rw [size,size]
  have part : T A ∪ T B = univ := by
    ext z
    obtain ⟨x,rfl⟩ := e.surjective z
    have := show x ∈ A ∪ B by rw [cover]; exact mem_univ _
    simpa [mem_union,mem] using this
  have sep : Disjoint (T A) (T B) := by
    apply Finset.disjoint_left.mpr
    intro z l r
    obtain ⟨x,rfl⟩ := e.surjective z
    exact Finset.disjoint_left.mp dis ((mem A x).mp l) ((mem B x).mp r)
  obtain ⟨c,real⟩ := finish K (T A) (T B) Q sep part (by
    intro u v uv
    obtain ⟨x,rfl⟩ := e.surjective u
    obtain ⟨y,rfl⟩ := e.surjective v
    exact (by simpa only [mem] using cross x y (f.map_rel_iff.mp uv)))
    pos (both ▸ large) (fun z => by
      obtain ⟨x,rfl⟩ := e.surjective z
      change (P (e.symm (e x))).card = K.degree (f x)
      rw [e.symm_apply_apply,f.degree_eq,rows])
    (fun z => by simpa only [both] using rowMiss (e.symm z))
    (fun i => by simpa only [both,size,count] using cols i)
    (fun u hu v hv => by
      obtain ⟨x,rfl⟩ := e.surjective u
      obtain ⟨y,rfl⟩ := e.surjective v
      rw [both]
      exact (walks x ((mem A x).mp hu) y ((mem B y).mp hv)).trans
        (by exact_mod_cast walk_count_copy_le f.toCopy ℓ x y))
  let g := c.comap f.lineGraph.toHom
  have atEdge (v : V) (x : H.edgeSet) : e v ∈ (f.lineGraph x).val ↔ v ∈ x.val := by
    change e v ∈ x.val.map f ↔ _
    rw [Sym2.mem_map]
    exact ⟨fun ⟨u,hu,eq⟩ => f.injective eq ▸ hu,fun hv => ⟨v,hv,rfl⟩⟩
  refine ⟨g,?_⟩
  intro v i
  have atV := real (e v) i
  change i ∈ P (e.symm (e v)) ↔ _ at atV
  rw [e.symm_apply_apply] at atV
  constructor
  · intro pi
    obtain ⟨y,vy,cy⟩ := atV.mp pi
    obtain ⟨x,rfl⟩ := f.lineGraph.surjective y
    exact ⟨x,(atEdge v x).mp vy,cy⟩
  · rintro ⟨x,vx,gx⟩
    exact atV.mpr ⟨f.lineGraph x,(atEdge v x).mpr vx,gx⟩

end Conformability
