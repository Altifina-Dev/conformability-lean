import Conformability.UpperCenterConstruction
import Conformability.UpperBaseEdges

/-! The three actual classes of edges available for an exceptional vertex's upper transfer. -/

namespace Conformability.BipartiteAuxiliary

open Finset SimpleGraph ExceptionalEdges
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

def ownSign (A : Finset V) (x : V) : ℤ := if x ∈ A then 1 else -1

def centerWeight (A : Finset V) (D : ℕ) (x : V) (e : Sym2 (Vertex G D)) : ℤ :=
  ownSign A x * signedEdge (sign G A ∅ D) e

noncomputable def privateRow (A U : Finset V) (D : ℕ) (x : V) : Finset (Sym2 (Vertex G D)) :=
  ((free (graph G A U D) (exceptional G U D) (.inl x)).erase (zEdge G D x)).filter
    (fun e => centerWeight G A D x e = 1)

noncomputable def internalRow (A U : Finset V) (D : ℕ) (x : V) : Finset (Sym2 (Vertex G D)) :=
  (free (graph G A U D) (exceptional G U D) (.inl x)).filter (fun e => centerWeight G A D x e = 2)

noncomputable def crossingRow (A U : Finset V) (D : ℕ) (x : V) : Finset (Sym2 (Vertex G D)) :=
  (free (graph G A U D) (exceptional G U D) (.inl x)).filter (fun e => centerWeight G A D x e = 0)

private theorem free_weights (A U : Finset V) (D : ℕ) (x : V) (e : Sym2 (Vertex G D))
    (hf : e ∈ free (graph G A U D) (exceptional G U D) (.inl x)) :
    centerWeight G A D x e = 0 ∨ centerWeight G A D x e = 1 ∨ centerWeight G A D x e = 2 := by
  obtain ⟨y,rfl⟩ := Sym2.mem_iff_exists.mp ((graph G A U D).mem_incidenceFinset.mp (mem_sdiff.mp hf).1).2
  rcases y with v|y
  · by_cases a : x ∈ A <;> by_cases b : v ∈ A <;> simp [centerWeight,ownSign,signedEdge,sign,a,b]
  · by_cases a : x ∈ A <;> simp [centerWeight,ownSign,signedEdge,sign,a]

theorem dummy_free (A U : Finset V) (D : ℕ) (x : V) (hx : x ∈ U) :
    zEdge G D x ∈ free (graph G A U D) (exceptional G U D) (.inl x) ∧
      centerWeight G A D x (zEdge G D x) = 1 := by
  have adj : (graph G A U D).Adj (.inl x) (.inr (.inl ())) := hx
  refine ⟨mem_sdiff.mpr ⟨(graph G A U D).mem_incidenceFinset.mpr
    ⟨adj,Sym2.mem_iff.mpr (Or.inl rfl)⟩,?_⟩,?_⟩
  · intro h
    have present := (mem_filter.mp h).2 (Sym2.mem_toFinset.mpr
      (Sym2.mem_iff.mpr (Or.inr rfl) : (Sum.inr (Sum.inl ()):Vertex G D) ∈ zEdge G D x))
    simp [exceptional] at present
  · by_cases h : x ∈ A <;> simp [zEdge,centerWeight,ownSign,sign,signedEdge,h]

/-- Every assigned-at-center choice splits into original private edges, ordinary
internal edges, ordinary crossing edges, or the one distinguished dummy edge.
Exceptional-exceptional edges were removed before forming the row. -/
theorem center_row_partition (A U : Finset V) (D : ℕ) (x : V) (hx : x ∈ U) :
    let T := free (graph G A U D) (exceptional G U D) (.inl x)
    let P := privateRow G A U D x
    let M := internalRow G A U D x
    let X := crossingRow G A U D x
    P ∪ M ∪ X = T.erase (zEdge G D x) ∧
    Disjoint P M ∧ Disjoint P X ∧ Disjoint M X ∧ P.card+M.card+X.card+1=T.card := by
  intro T P M X
  have dummy := dummy_free G A U D x hx
  have pInfo {e} (h : e ∈ P) := mem_filter.mp h
  have mInfo {e} (h : e ∈ M) := mem_filter.mp h
  have xInfo {e} (h : e ∈ X) := mem_filter.mp h
  have pm : Disjoint P M := Finset.disjoint_left.mpr fun _ hp hm => by
    have t := (pInfo hp).2
    have u := (mInfo hm).2
    omega
  have px : Disjoint P X := Finset.disjoint_left.mpr fun _ hp hx' => by
    have t := (pInfo hp).2
    have u := (xInfo hx').2
    omega
  have mx : Disjoint M X := Finset.disjoint_left.mpr fun _ hm hx' => by
    have t := (mInfo hm).2
    have u := (xInfo hx').2
    omega
  have parts : P ∪ M ∪ X = T.erase (zEdge G D x) := by
    ext e
    simp only [mem_union]
    constructor
    · rintro ((hp|hm)|hX)
      · exact (pInfo hp).1
      · exact mem_erase.mpr ⟨fun eq => by rw [eq] at hm; have := (mInfo hm).2; omega,(mInfo hm).1⟩
      · exact mem_erase.mpr ⟨fun eq => by rw [eq] at hX; have := (xInfo hX).2; omega,(xInfo hX).1⟩
    · intro he
      rcases free_weights G A U D x e (mem_erase.mp he).2 with h|h|h
      · exact Or.inr (mem_filter.mpr ⟨(mem_erase.mp he).2,h⟩)
      · exact Or.inl (Or.inl (mem_filter.mpr ⟨he,h⟩))
      · exact Or.inl (Or.inr (mem_filter.mpr ⟨(mem_erase.mp he).2,h⟩))
  refine ⟨parts,pm,px,mx,?_⟩
  have count := congrArg Finset.card parts
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨px,mx⟩),card_union_of_disjoint pm] at count
  rw [count]
  exact card_erase_add_one dummy.1

end Conformability.BipartiteAuxiliary
