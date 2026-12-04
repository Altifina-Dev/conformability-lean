import Conformability.BipartiteBoundaryParity
import Conformability.OddCorePreparation
import Conformability.SparseEdgeLists

namespace Conformability

open SimpleGraph Finset
open scoped Classical
open private same_filtered_card from Conformability.SparseEdgeLists

variable {V E C : Type*} [Fintype V] [Fintype E] [Fintype C]

noncomputable def boundaryIncidences (atV : E → V) (col : E → C) (v : V) :=
  (univ.filter (fun e => atV e = v)).image col

noncomputable def boundaryPalette (atV : E → V) (col : E → C) (vertex : V → C) (v : V) :=
  (insert (vertex v) (boundaryIncidences atV col v))ᶜ

/-- Count a boundary color on vertices and on edges before coloring any
edges inside the shore. Local properness makes the two sets disjoint and
identifies the incident vertices of an edge color with its boundary edges. -/
theorem boundary_palette_counts (atV : E → V) (col : E → C) (vertex : V → C)
    (proper : ∀ e f, atV e = atV f → col e = col f → e=f)
    (avoids : ∀ e, vertex (atV e) ≠ col e) :
    (∀ v, (boundaryPalette atV col vertex v).card + 1 + (univ.filter (fun e => atV e = v)).card =
      Fintype.card C) ∧ ∀ i,
      (univ.filter (fun v => i ∈ boundaryPalette atV col vertex v)).card +
      (univ.filter (fun v => vertex v = i)).card + (requestClass col i).card = Fintype.card V := by
  classical
  have mem v i : i ∈ boundaryIncidences atV col v ↔ ∃ e, atV e = v ∧ col e = i := by
    simp [boundaryIncidences]
  have no v : vertex v ∉ boundaryIncidences atV col v := by
    rintro h
    obtain ⟨e,he,hc⟩ := (mem v _).mp h
    exact avoids e (he ▸ hc.symm)
  constructor
  · intro v
    have same : (boundaryIncidences atV col v).card = (univ.filter (fun e => atV e = v)).card :=
      card_image_of_injOn (fun e he f hf eq => proper e f ((mem_filter.mp he).2.trans (mem_filter.mp hf).2.symm) eq)
    have cap := (insert (vertex v) (boundaryIncidences atV col v)).card_le_univ
    rw [card_insert_of_notMem (no v),same] at cap
    rw [boundaryPalette,card_compl,card_insert_of_notMem (no v),same]
    omega
  · intro i
    let A := univ.filter (fun v => vertex v = i)
    let B := (requestClass col i).image atV
    have hm (v) : v ∈ B ↔ i ∈ boundaryIncidences atV col v := by
      simp only [B,mem_image,mem_requestClass,mem]
      exact exists_congr fun e => and_comm
    have disj : Disjoint A B := Finset.disjoint_left.mpr (fun v hv h =>
      no v ((mem_filter.mp hv).2 ▸ (hm v).mp h))
    have bc : B.card = (requestClass col i).card := card_image_of_injOn
      (fun e he f hf eq => proper e f eq ((mem_requestClass.mp he).trans (mem_requestClass.mp hf).symm))
    have requests : univ.filter (fun v => i ∈ boundaryPalette atV col vertex v) = (A ∪ B)ᶜ := by
      ext v; simp [boundaryPalette,A,hm,eq_comm]
    have count := card_add_card_compl (A ∪ B)
    rw [card_union_of_disjoint disj,bc] at count
    rw [requests]
    change (A ∪ B)ᶜ.card + A.card + (requestClass col i).card = _
    omega

/-- Parity and both omission bounds for the same initial palettes. The
number of occurrences of a label in the boundary is counted on one shore. -/
theorem core_boundary_palette_estimates {R : Type*} (G : SimpleGraph V) [DecidableRel G.Adj]
    (D : ℕ) (atV : E → V) (atR : E → R) (col : E → Fin (D+1)) (vertex : V → Fin (D+1))
    (proper : RequestMatching atV atR col) (avoid : ∀ e, vertex (atV e) ≠ col e)
    (cap : ∀ v, G.degree v ≤ D) (degree : ∀ v, (univ.filter (fun e => atV e = v)).card = D-G.degree v)
    (parity : ∀ i, ((univ.filter (fun v => vertex v = i)).card + (requestClass col i).card)%2 = Fintype.card V%2)
    (k : ℕ) (classes : ∀ i, (univ.filter (fun v => vertex v = i)).card ≤ 2)
    (uses : ∀ i, (requestClass col i).card ≤ k) :
    let P := boundaryPalette atV col vertex
    (∀ v, (P v).card = G.degree v) ∧
    (∀ i, Even ((univ.filter (fun v => i ∈ P v)).card)) ∧
    (∀ v, Fintype.card (Fin (D+1))-(P v).card = 1+(D-G.degree v)) ∧
    ∀ i, (univ.filter (fun v => i ∉ P v)).card ≤ 2+k := by
  classical
  let P := boundaryPalette atV col vertex
  obtain ⟨row,count⟩ := boundary_palette_counts atV col vertex
    (fun e f eq he => proper e f he (.inl eq)) avoid
  have exactRow (v) : (P v).card = G.degree v := by
    have h := row v
    rw [Fintype.card_fin,degree] at h
    have := cap v
    change (P v).card + 1 + (D-G.degree v) = D+1 at h
    omega
  have align (i : Fin (D+1)) :
      (univ.filter (fun v => i ∈ P v)).card + (univ.filter (fun v => vertex v = i)).card +
        (requestClass col i).card = Fintype.card V := by
    refine Eq.trans ?_ (count i)
    apply congrArg (· + (requestClass col i).card)
    exact congrArg₂ (· + ·) (same_filtered_card _ _ _) (same_filtered_card _ _ _)
  refine ⟨exactRow,fun i => ?_,fun v => ?_,fun i => ?_⟩
  · have evenSum {x y z n : ℕ} (size : x+y+z=n) (par : (y+z)%2=n%2) : Even x := by
      rw [Nat.even_iff]; omega
    apply (congrArg Even (same_filtered_card _ _ _)).mpr
    apply evenSum (align i)
    refine Eq.trans ?_ (parity i)
    exact congrArg (fun x => (x+(requestClass col i).card)%2) (same_filtered_card _ _ _)
  · rw [exactRow,Fintype.card_fin]; have := cap v; omega
  · have eq : univ.filter (fun v => i ∉ P v) = (univ.filter (fun v => i ∈ P v))ᶜ := by ext; simp
    rw [eq,card_compl]
    have h := align i
    have := classes i
    have := uses i
    omega

end Conformability
